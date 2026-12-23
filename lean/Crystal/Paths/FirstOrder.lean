-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Labelling
public import Crystal.Paths.Coefficients
public import Crystal.Geo.LengthError

/-! The length of a long pair in a labelled point set, to first order in the contact lengths. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS CI E K δ : ℝ} {X : Set E3} {g₀ : E3 ≃ᵢ E3} {m r N : ℕ}
  {i₀ y k l : Ix} {φ₀ Ψ : Ix → E3} {b : Ix → Ix → ℝ}

/-- The difference of the lengths of a pair in the point set and in the crystal. -/
def lengthChange (q : Cr) (z : ℝ × ℝ) (Ψ : Ix → E3) (k l : Ix) : ℝ :=
  dist (Ψ k) (Ψ l) - dist (pt q z k) (pt q z l)

/-- The displacement field of a labelling in the frame of an isometry. -/
def displacement (q : Cr) (z : ℝ × ℝ) (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3) (k : Ix) : E3 :=
  g₀.symm (Ψ k) - pt q z k

theorem norm_displacement (q : Cr) (z : ℝ × ℝ) (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3) (k : Ix) :
    ‖displacement q z Ψ g₀ k‖ = dist (Ψ k) (g₀ (pt q z k)) := by
  rw [displacement, ← dist_eq_norm, ← g₀.dist_eq, g₀.apply_symm_apply]

/-- The change of length of a pair differs from the first variation by a quadratic amount. -/
theorem lengthChange_second_order (hz : Adz q (1 / 1000) z) (hkl : k ≠ l)
    (hk : dist (Ψ k) (g₀ (pt q z k)) ≤ δ) (hl : dist (Ψ l) (g₀ (pt q z l)) ≤ δ) :
    |lengthChange q z Ψ k l - Lin q z (displacement q z Ψ g₀) k l| ≤ 2.1 * δ ^ 2 := by
  set u := displacement q z Ψ g₀ with hu
  have ha : pt q z l - pt q z k ≠ 0 := sub_ne_zero.mpr ((pt_injective hz).ne hkl.symm)
  have hlow : 995 / 1000 ≤ ‖pt q z l - pt q z k‖ := by
    rw [← dist_eq_norm]
    exact dist_lower hz hkl.symm
  obtain ⟨h1, h2⟩ := Geo.dist_second_order ha (u l - u k)
  have e1 : ‖pt q z l - pt q z k + (u l - u k)‖ = dist (Ψ k) (Ψ l) := by
    have : pt q z l - pt q z k + (u l - u k) = g₀.symm (Ψ l) - g₀.symm (Ψ k) := by
      simp only [hu, displacement]
      abel
    rw [this, ← dist_eq_norm, g₀.symm.dist_eq, dist_comm]
  have e2 : ‖pt q z l - pt q z k‖ = dist (pt q z k) (pt q z l) := by
    rw [← dist_eq_norm, dist_comm]
  have e3 : lengthChange q z Ψ k l - Lin q z u k l
      = ‖pt q z l - pt q z k + (u l - u k)‖ - ‖pt q z l - pt q z k‖
        - inner ℝ (pt q z l - pt q z k) (u l - u k) / ‖pt q z l - pt q z k‖ := by
    rw [e1, lengthChange, Lin, ← e2]
  have h3 : ‖u l - u k‖ ≤ 2 * δ := by
    have := norm_sub_le (u l) (u k)
    rw [hu, norm_displacement, norm_displacement] at this
    linarith
  rw [e3, abs_of_nonneg h1]
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h4 : ‖u l - u k‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg δ)]

/-- If all labels of a graph ball are displaced by at most `δ`, then the change of length of a long
pair is the combination of the changes of the contacts, up to an error of second order in `δ`. -/
theorem first_order (hz : Adz q (1 / 1000) z)
    (hd : ∀ k ∈ B q i₀ m, dist (Ψ k) (g₀ (pt q z k)) ≤ δ) (hb : Feas q z r K i₀ y b) (hr : r ≤ m)
    (hy : y ∈ B q i₀ m) (hne : y ≠ i₀) :
    |lengthChange q z Ψ y i₀ - ∑ e ∈ EP q i₀ r, b e.1 e.2 * lengthChange q z Ψ e.1 e.2|
      ≤ 2.1 * δ ^ 2 * (1 + K) := by
  set R : Ix → Ix → ℝ := fun k l =>
    lengthChange q z Ψ k l - Lin q z (displacement q z Ψ g₀) k l with hR
  have hsymm : lengthChange q z Ψ y i₀ = lengthChange q z Ψ i₀ y := by
    simp only [lengthChange, dist_comm]
  have hB : B q i₀ r ⊆ B q i₀ m := B_mono q i₀ hr
  have key : lengthChange q z Ψ y i₀ - ∑ e ∈ EP q i₀ r, b e.1 e.2 * lengthChange q z Ψ e.1 e.2
      = R i₀ y - ∑ e ∈ EP q i₀ r, b e.1 e.2 * R e.1 e.2 := by
    simp only [hR, mul_sub, Finset.sum_sub_distrib]
    rw [← hb.rep, hsymm]
    ring
  have h1 : |R i₀ y| ≤ 2.1 * δ ^ 2 :=
    lengthChange_second_order hz hne.symm (hd _ (self_mem_B q i₀ m)) (hd _ hy)
  have h2 : |∑ e ∈ EP q i₀ r, b e.1 e.2 * R e.1 e.2| ≤ K * (2.1 * δ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hb.l1 (by positivity)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨⟨he1, he2⟩, he3⟩ := mem_EP.mp he
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine lengthChange_second_order hz (fun h => ?_) (hd _ (hB he1)) (hd _ (hB he2))
    rw [h, dsq3_self] at he3
    norm_num at he3
  rw [key]
  linarith [abs_sub (R i₀ y) (∑ e ∈ EP q i₀ r, b e.1 e.2 * R e.1 e.2)]

/-- In a labelled graph ball of radius `m ≥ N + 2`, the length of the pair of `i₀` and a label at
graph distance at most `N` is given to first order by the lengths of the contacts. -/
theorem G1 (hz : Adz q (1 / 1000) z) (hL : Labelled q z X τ E CS i₀ m φ₀ Ψ g₀)
    (hβ : Feas q z (N + 2) (27 * CI * N ^ 2) i₀ y b) (hm : N + 2 ≤ m) (hy : y ∈ B q i₀ N)
    (hne : y ≠ i₀) :
    |dist (Ψ y) (Ψ i₀) - dist (pt q z y) (pt q z i₀) - ∑ e ∈ EP q i₀ (N + 2),
        b e.1 e.2 * (dist (Ψ e.1) (Ψ e.2) - dist (pt q z e.1) (pt q z e.2))|
      ≤ 2.1 * (72 * CS * m ^ 2 * E) ^ 2 * (1 + 27 * CI * N ^ 2) :=
  first_order hz (hL.close m (by omega)) hβ hm (B_mono q i₀ (by omega) hy) hne

end Crystal.Paths
