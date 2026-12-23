-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Defs

/-! Identities between the letters of a stacking word and its layer types. -/

@[expose] public section
noncomputable section
namespace Crystal.Regular

/-- The type of a layer is `0` or `1`. -/
theorem fw_eq_zero_or_one (a : ℤ → ℤ) (j : ℤ) : fw a j = 0 ∨ fw a j = 1 := by
  unfold fw; split_ifs <;> simp

theorem fw_mul_self (a : ℤ → ℤ) (j : ℤ) : fw a j * fw a j = fw a j := by
  rcases fw_eq_zero_or_one a j with h | h <;> simp [h]

theorem fw_nonneg (a : ℤ → ℤ) (j : ℤ) : 0 ≤ fw a j := by
  rcases fw_eq_zero_or_one a j with h | h <;> simp [h]

theorem fw_le_one (a : ℤ → ℤ) (j : ℤ) : fw a j ≤ 1 := by
  rcases fw_eq_zero_or_one a j with h | h <;> simp [h]

/-- The type of the layer between two layers given by index. -/
theorem fw_of_eq (a : ℤ → ℤ) {i j k : ℤ} (hi : i = j + 1) (hk : k = j - 1) :
    fw a j = if (3:ℤ) ∣ a i - a k then 0 else 1 := by subst hi hk; rfl

/-- The second-order type is half the number of cubic neighbours of a cubic layer. -/
theorem hw_eq (a : ℤ → ℤ) (j : ℤ) : hw a j = fw a j * (fw a (j-1) + fw a (j+1)) / 2 := by
  unfold hw Lw
  linear_combination -(fw_mul_self a j)

theorem hw_nonneg (a : ℤ → ℤ) (j : ℤ) : 0 ≤ hw a j := by
  rw [hw_eq]
  have h1 := fw_nonneg a j
  have h2 := fw_nonneg a (j-1)
  have h3 := fw_nonneg a (j+1)
  positivity

theorem hw_le_one (a : ℤ → ℤ) (j : ℤ) : hw a j ≤ 1 := by
  rw [hw_eq]
  have h1 := fw_nonneg a (j-1)
  have h2 := fw_nonneg a (j+1)
  have h3 := fw_le_one a (j-1)
  have h4 := fw_le_one a (j+1)
  rcases fw_eq_zero_or_one a j with h | h <;> rw [h] <;> linarith

/-- The letters two layers apart, expressed by the layer types. -/
theorem second_layer (a : ℤ → ℤ) (j : ℤ) :
    ((if (3:ℤ) ∣ a (j+2) - a j then (0:ℝ) else 1)
      + if (3:ℤ) ∣ a (j-2) - a j then 0 else 1)/2 = fw a j + Lw (fw a) j/6 := by
  have h1 : fw a (j+1) = if (3:ℤ) ∣ a (j+2) - a j then 0 else 1 :=
    fw_of_eq a (by ring) (by ring)
  have h2 : fw a (j-1) = if (3:ℤ) ∣ a (j-2) - a j then 0 else 1 := by
    rw [fw_of_eq a (i := j) (k := j-2) (by ring) (by ring)]
    simp only [dvd_sub_comm]
  rw [← h1, ← h2]
  unfold Lw
  ring

/-- Three steps up lead to the same letter exactly when both layers between are cubic. -/
theorem third_up {a : ℤ → ℤ} (ha : IsWord a) (j : ℤ) :
    (if (3:ℤ) ∣ a (j+3) - a j then (1:ℝ) else 0) = fw a (j+1) * fw a (j+2) := by
  have h0 := ha j
  have h1 := ha (j+1)
  have h2 := ha (j+2)
  rw [show j+1+1 = j+2 by ring] at h1
  rw [show j+2+1 = j+3 by ring] at h2
  rw [fw_of_eq a (i := j+2) (k := j) (by ring) (by ring),
    fw_of_eq a (i := j+3) (k := j+1) (by ring) (by ring)]
  split_ifs with h3 h4 h5 h4 h5 <;> first | (exfalso; omega) | norm_num

/-- Three steps down lead to the same letter exactly when both layers between are cubic. -/
theorem third_down {a : ℤ → ℤ} (ha : IsWord a) (j : ℤ) :
    (if (3:ℤ) ∣ a (j-3) - a j then (1:ℝ) else 0) = fw a (j-1) * fw a (j-2) := by
  have h0 := ha (j-1)
  have h1 := ha (j-2)
  have h2 := ha (j-3)
  rw [show j-1+1 = j by ring] at h0
  rw [show j-2+1 = j-1 by ring] at h1
  rw [show j-3+1 = j-2 by ring] at h2
  rw [fw_of_eq a (i := j) (k := j-2) (by ring) (by ring),
    fw_of_eq a (i := j-1) (k := j-3) (by ring) (by ring)]
  split_ifs with h3 h4 h5 h4 h5 <;> first | (exfalso; omega) | norm_num

/-- The letters three layers apart, expressed by products of layer types. -/
theorem third_layer_products {a : ℤ → ℤ} (ha : IsWord a) (j : ℤ) :
    ((if (3:ℤ) ∣ a (j+3) - a j then (1:ℝ) else 0)
      + if (3:ℤ) ∣ a (j-3) - a j then 1 else 0)/2
      = (fw a (j+1) * fw a (j+2) + fw a (j-1) * fw a (j-2))/2 := by
  rw [third_up ha, third_down ha]

/-- The letters three layers apart, expressed by the second-order types. -/
theorem third_layer {a : ℤ → ℤ} (ha : IsWord a) (j : ℤ) :
    ((if (3:ℤ) ∣ a (j+3) - a j then (1:ℝ) else 0)
      + if (3:ℤ) ∣ a (j-3) - a j then 1 else 0)/2 = hw a j + Lw (hw a) j/3 := by
  rw [third_layer_products ha]
  unfold Lw
  rw [hw_eq, hw_eq, hw_eq, show j+1-1 = j by ring, show j+1+1 = j+2 by ring,
    show j-1-1 = j-2 by ring, show j-1+1 = j by ring]
  ring

end Crystal.Regular
