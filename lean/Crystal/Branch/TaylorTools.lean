-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.MonotoneMinimum

/-! Second-order Taylor bounds on convex sets. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set
namespace Crystal.Branch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A lower bound for the second derivative on a convex set makes the gradient monotone with the
same constant. The constant may be negative. -/
theorem monotone_gradient_of_second_derivative {Q : Set E} (hQ : Convex ℝ Q)
    {D : E → E →L[ℝ] ℝ} {D' : E → E →L[ℝ] E →L[ℝ] ℝ} {μ : ℝ}
    (h1 : ∀ w ∈ Q, HasFDerivWithinAt D (D' w) Q w) (h2 : ∀ w ∈ Q, ∀ e, μ * ‖e‖ ^ 2 ≤ D' w e e)
    {y z : E} (hy : y ∈ Q) (hz : z ∈ Q) :
    μ * ‖y - z‖ ^ 2 ≤ (D y - D z) (y - z) := by
  set e := y - z with he
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • e ∈ Q := fun t ht => hQ.add_smul_sub_mem hz hy ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => D (z + t • e) e) (D' (z + t • e) e e) (Icc 0 1) t := by
    intro t ht
    have hl : HasDerivWithinAt (fun t : ℝ => z + t • e) e (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add z).hasDerivWithinAt
    have h3 := (h1 _ (hseg t ht)).comp_hasDerivWithinAt t hl hseg
    simpa using h3.clm_apply (hasDerivWithinAt_const t (Icc 0 1) e)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => D (z + t • e) e)
    (fun t => D' (z + t • e) e e) zero_lt_one (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h4 := h2 _ (hseg t (Ioo_subset_Icc_self ht)) e
  have h5 : z + e = y := by rw [he]; abel
  simp only [one_smul, zero_smul, add_zero, h5, sub_zero, div_one] at hslope
  rw [sub_apply]
  linarith

section Smooth

variable {Q : Set E} {f : E → ℝ} {y z : E}

theorem hasFDerivAt_fderiv_of_contDiffAt_two {w : E} (hf : ContDiffAt ℝ 2 f w) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

theorem hasFDerivAt_of_contDiffAt_two {w : E} (hf : ContDiffAt ℝ 2 f w) :
    HasFDerivAt f (fderiv ℝ f w) w :=
  (hf.differentiableAt (by norm_num)).hasFDerivAt

/-- If the second derivative stays within `ε` of a fixed form `L` on a convex set, then the
increment of the gradient is `L` applied to the step, up to `ε` times its length. -/
theorem tt_a (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) (L : E →L[ℝ] E →L[ℝ] ℝ)
    {ε : ℝ} (h : ∀ w ∈ Q, ‖fderiv ℝ (fderiv ℝ f) w - L‖ ≤ ε) (hy : y ∈ Q) (hz : z ∈ Q) :
    ‖fderiv ℝ f y - fderiv ℝ f z - L (y - z)‖ ≤ ε * ‖y - z‖ :=
  hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => (hasFDerivAt_fderiv_of_contDiffAt_two (hf w hw)).hasFDerivWithinAt) h hz hy

/-- A lower bound for the second derivative on a convex set makes the gradient strongly
monotone. -/
theorem tt_c (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {μ : ℝ}
    (h : ∀ w ∈ Q, ∀ e, μ * ‖e‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) w e e) (hy : y ∈ Q) (hz : z ∈ Q) :
    μ * ‖y - z‖ ^ 2 ≤ (fderiv ℝ f y - fderiv ℝ f z) (y - z) :=
  monotone_gradient_of_second_derivative hQ
    (fun w hw => (hasFDerivAt_fderiv_of_contDiffAt_two (hf w hw)).hasFDerivWithinAt) h hy hz

/-- A lower bound for the second derivative on a convex set gives a quadratic lower bound around
every tangent. -/
theorem taylor_lower (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {μ : ℝ}
    (h : ∀ w ∈ Q, ∀ e, μ * ‖e‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) w e e) (hy : y ∈ Q) (hz : z ∈ Q) :
    f z + fderiv ℝ f z (y - z) + μ / 2 * ‖y - z‖ ^ 2 ≤ f y :=
  growth_of_monotone_gradient hQ
    (fun w hw => (hasFDerivAt_of_contDiffAt_two (hf w hw)).hasFDerivWithinAt)
    (fun _ hv _ hw => tt_c hQ hf h hv hw) hy hz

/-- An upper bound for the second derivative on a convex set gives a quadratic upper bound around
every tangent. -/
theorem taylor_upper (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {M : ℝ}
    (h : ∀ w ∈ Q, ∀ e, fderiv ℝ (fderiv ℝ f) w e e ≤ M * ‖e‖ ^ 2) (hy : y ∈ Q) (hz : z ∈ Q) :
    f y ≤ f z + fderiv ℝ f z (y - z) + M / 2 * ‖y - z‖ ^ 2 := by
  have h1 : ∀ w, fderiv ℝ (fun x => -f x) w = -fderiv ℝ f w := fun w => fderiv_fun_neg
  have h2 : fderiv ℝ (fun x => -f x) = fun w => -fderiv ℝ f w := funext h1
  have h3 := taylor_lower (f := fun x => -f x) (μ := -M) hQ (fun w hw => (hf w hw).neg)
    (fun w hw e => by
      rw [h2, fderiv_fun_neg, neg_apply, neg_apply]
      linarith [h w hw e]) hy hz
  rw [h1, neg_apply] at h3
  linarith

/-- The first-order Taylor remainder is at most half the bound of the second derivative times the
squared distance. -/
theorem tt_b_half (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {M : ℝ}
    (h : ∀ w ∈ Q, ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M) (hy : y ∈ Q) (hz : z ∈ Q) :
    |f y - f z - fderiv ℝ f z (y - z)| ≤ M / 2 * ‖y - z‖ ^ 2 := by
  have h1 : ∀ w ∈ Q, ∀ e, |fderiv ℝ (fderiv ℝ f) w e e| ≤ M * ‖e‖ ^ 2 := by
    intro w hw e
    calc |fderiv ℝ (fderiv ℝ f) w e e| ≤ ‖fderiv ℝ (fderiv ℝ f) w‖ * ‖e‖ * ‖e‖ :=
          (fderiv ℝ (fderiv ℝ f) w).le_opNorm₂ e e
      _ ≤ M * ‖e‖ * ‖e‖ := by gcongr; exact h w hw
      _ = M * ‖e‖ ^ 2 := by ring
  have h2 := taylor_lower (μ := -M) hQ hf
    (fun w hw e => by linarith [(abs_le.mp (h1 w hw e)).1]) hy hz
  have h3 := taylor_upper hQ hf (fun w hw e => (abs_le.mp (h1 w hw e)).2) hy hz
  rw [abs_le]
  constructor <;> linarith

/-- The first-order Taylor remainder is at most the bound of the second derivative times the
squared distance. -/
theorem tt_b (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {M : ℝ}
    (h : ∀ w ∈ Q, ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M) (hy : y ∈ Q) (hz : z ∈ Q) :
    |f y - f z - fderiv ℝ f z (y - z)| ≤ M * ‖y - z‖ ^ 2 := by
  have h1 := tt_b_half hQ hf h hy hz
  have h2 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) z)) (h z hz)
  have h3 : 0 ≤ M * ‖y - z‖ ^ 2 := by positivity
  linarith

/-- At a critical point, a lower bound for the second derivative on a convex set gives quadratic
growth. -/
theorem tt_d (hQ : Convex ℝ Q) (hf : ∀ w ∈ Q, ContDiffAt ℝ 2 f w) {μ : ℝ}
    (h : ∀ w ∈ Q, ∀ e, μ * ‖e‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) w e e) (hy : y ∈ Q) (hz : z ∈ Q)
    (h0 : fderiv ℝ f z = 0) : f z + μ / 2 * ‖y - z‖ ^ 2 ≤ f y := by
  have h1 := taylor_lower hQ hf h hy hz
  rw [h0, zero_apply] at h1
  linarith

end Smooth

end Crystal.Branch
