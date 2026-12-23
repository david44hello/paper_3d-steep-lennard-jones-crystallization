-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! One-variable convexity estimates with explicit constants. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Branch

/-- The function `e^(-h) - 1 + h` is at least a quarter of `min (h²) |h|`. -/
theorem psi_lower (h : ℝ) : min (h ^ 2) |h| / 4 ≤ exp (-h) - 1 + h := by
  rcases le_total h 2 with h2 | h2
  · have h3 : 1 - h / 2 ≤ exp (-(h / 2)) := by linarith [add_one_le_exp (-(h / 2))]
    have h4 : exp (-h) = exp (-(h / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h5 : (1 - h / 2) ^ 2 ≤ exp (-(h / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h6 := min_le_left (h ^ 2) |h|
    rw [h4]
    nlinarith
  · have h3 := min_le_right (h ^ 2) |h|
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ h)] at h3 ⊢
    linarith [exp_pos (-h)]

/-- The function `1 - e^t + t e^t` is at least a fifth of `min (t²) 1`. -/
theorem one_sub_exp_add_mul_exp_lower (t : ℝ) :
    min (t ^ 2) 1 / 5 ≤ 1 - exp t + t * exp t := by
  rcases le_total 0 t with ht | ht
  · have h1 := psi_lower t
    have h2 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have h3 : min (t ^ 2) 1 ≤ min (t ^ 2) |t| := by
      rw [abs_of_nonneg ht]
      rcases le_total t 1 with h | h
      · rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
      · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
        exact h
    have h4 : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
    have h5 : 1 ≤ exp t := one_le_exp ht
    have h6 : 1 - exp t + t * exp t = exp t * (exp (-t) - 1 + t) := by linear_combination -h2
    rw [h6]
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (by linarith : 0 ≤ exp (-t) - 1 + t)]
  · obtain ⟨g, rfl⟩ : ∃ g, t = -g := ⟨-t, by ring⟩
    have hg : 0 ≤ g := by linarith
    have h1 := quadratic_le_exp_of_nonneg hg
    have h2 : exp (-g) * exp g = 1 := by rw [← exp_add]; simp
    have h3 : exp (-g) * (1 + g + g ^ 2 / 2) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq h2
    have hP : 0 < 1 + g + g ^ 2 / 2 := by positivity
    have h4 : min ((-g) ^ 2) 1 / 5 * (1 + g + g ^ 2 / 2) ≤ g ^ 2 / 2 := by
      rw [neg_sq]
      rcases le_total g 1 with h | h
      · rw [min_eq_left (by nlinarith)]
        nlinarith [mul_nonneg (sq_nonneg g) (by nlinarith : 0 ≤ 3 / 2 - g - g ^ 2 / 2)]
      · rw [min_eq_right (by nlinarith)]
        nlinarith
    have h5 : (1 + g) * exp (-g) * (1 + g + g ^ 2 / 2) ≤ 1 + g := by nlinarith
    have h6 : min ((-g) ^ 2) 1 / 5 * (1 + g + g ^ 2 / 2)
        ≤ (1 - exp (-g) + -g * exp (-g)) * (1 + g + g ^ 2 / 2) := by linarith
    exact le_of_mul_le_mul_right h6 hP

/-- The function `y^b - 1 - b (y - 1)` is at least `(b - 1)/5` times `min ((log y)²) 1`. -/
theorem phi_lower {b y : ℝ} (hb : 1 < b) (hy : 0 < y) :
    (b - 1) / 5 * min (log y ^ 2) 1 ≤ y ^ b - 1 - b * (y - 1) := by
  have h1 := one_sub_exp_add_mul_exp_lower (log y)
  rw [exp_log hy] at h1
  have h2 : y ^ b = y * exp ((b - 1) * log y) := by
    rw [rpow_def_of_pos hy]
    nth_rewrite 2 [← exp_log hy]
    rw [← exp_add]
    congr 1
    ring
  have h3 : y * ((b - 1) * log y + 1) ≤ y ^ b := by
    rw [h2]; exact mul_le_mul_of_nonneg_left (add_one_le_exp _) hy.le
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_pos.2 hb).le]

/-- The power `(1 + x)^(-s)` lies above the exponential `e^(-s x)`. -/
theorem exp_neg_mul_le_rpow {s x : ℝ} (hs : 0 ≤ s) (hx : -1 < x) :
    exp (-(s * x)) ≤ (1 + x) ^ (-s) := by
  have h1 : 0 < 1 + x := by linarith
  rw [rpow_def_of_pos h1]
  apply exp_le_exp.2
  nlinarith [log_le_sub_one_of_pos h1]

/-- For `|x| ≤ 1/2` the logarithm of `1 + x` has absolute value at least `|x|/2`. -/
theorem half_abs_le_abs_log {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| / 2 ≤ |log (1 + x)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h3 : 0 < 1 + x := by linarith
  rcases le_total 0 x with h | h
  · have h4 := one_sub_inv_le_log_of_pos h3
    have h5 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have h6 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
      rw [h6]
      exact div_le_div_of_nonneg_left h h3 (by linarith)
    rw [abs_of_nonneg h]
    exact (h5.trans h4).trans (le_abs_self _)
  · have h4 := log_le_sub_one_of_pos h3
    rw [abs_of_nonpos h]
    linarith [neg_abs_le (log (1 + x))]

/-- Lower bounds for the three deviations of `y = (1 + x)^(-s)` from `1` that enter the energy of
a stretched bond. -/
theorem shell_lower {b s x : ℝ} (hb : 1 < b) (hs : 1 ≤ s) (hx : |x| ≤ 1 / 2) :
    let y := (1 + x) ^ (-s)
    (b - 1) / 20 * min ((s * x) ^ 2) 1 ≤ y ^ b - 1 - b * (y - 1) ∧
      min ((s * x) ^ 2) |s * x| / 4 ≤ y - 1 + s * x ∧ min |s * x| 1 / 2 ≤ |y - 1| := by
  intro y
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h3 : 0 < 1 + x := by linarith
  have hs0 : 0 < s := by linarith
  have hy : 0 < y := rpow_pos_of_pos h3 _
  have hexp : exp (-(s * x)) ≤ y := exp_neg_mul_le_rpow hs0.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h4 := phi_lower hb hy
    have h5 : log y = -s * log (1 + x) := log_rpow h3 _
    have h6 : (s * x) ^ 2 / 4 ≤ log y ^ 2 := by
      have h7 : |s * x / 2| ≤ |log y| := by
        rw [h5, abs_mul, abs_neg, abs_div, abs_mul, abs_two, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (half_abs_le_abs_log hx) (abs_nonneg s)
      have h8 := sq_le_sq.mpr h7
      linarith
    have h7 : min ((s * x) ^ 2) 1 / 4 ≤ min (log y ^ 2) 1 :=
      le_min (by linarith [min_le_left ((s * x) ^ 2) 1])
        (by linarith [min_le_right ((s * x) ^ 2) 1])
    nlinarith [mul_le_mul_of_nonneg_left h7 (sub_pos.2 hb).le]
  · linarith [psi_lower (s * x)]
  · rcases le_total 0 x with h | h
    · have h4 : 1 + s * x ≤ (1 + x) ^ s := one_add_mul_self_le_rpow_one_add (by linarith) hs
      have h5 : y * (1 + x) ^ s = 1 := by
        rw [← rpow_add h3]; simp
      have h6 : 0 ≤ s * x := by positivity
      have h7 : y * (1 + s * x) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left h4 hy.le).trans_eq h5
      rw [abs_of_nonneg h6]
      have h8 : min (s * x) 1 / 2 * (1 + s * x) ≤ s * x := by
        rcases le_total (s * x) 1 with h9 | h9
        · rw [min_eq_left h9]; nlinarith
        · rw [min_eq_right h9]; linarith
      have h9 : min (s * x) 1 / 2 * (1 + s * x) ≤ (1 - y) * (1 + s * x) := by linarith
      have h10 := le_of_mul_le_mul_right h9 (by linarith)
      linarith [neg_abs_le (y - 1)]
    · have h4 : s * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le h
      rw [abs_of_nonpos h4]
      have h5 := add_one_le_exp (-(s * x))
      linarith [le_abs_self (y - 1), min_le_left (-(s * x)) 1]

end Crystal.Branch
