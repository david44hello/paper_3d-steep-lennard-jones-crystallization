-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.BoxMinimizers
public import Crystal.Pure.VolumeDecreasing
public import Crystal.Pure.Bridge

/-!
# Functions of two spacings with known partial derivatives

The second derivative of a function of two variables, written with its partial derivatives, and
its restriction to the diagonal.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric
open Crystal.Branch (lin)
set_option maxSynthPendingDepth 3

section Partials

variable {U : Set (ℝ × ℝ)} {f g₁ g₂ g₁₁ g₁₂ g₂₂ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

/-- The first and the second derivative in terms of the partial derivatives. -/
theorem partials_fderiv (hU : IsOpen U)
    (h0 : ∀ z ∈ U, HasFDerivAt f (lin (g₁ z) (g₂ z)) z)
    (h1 : ∀ z ∈ U, HasFDerivAt g₁ (lin (g₁₁ z) (g₁₂ z)) z)
    (h2 : ∀ z ∈ U, HasFDerivAt g₂ (lin (g₁₂ z) (g₂₂ z)) z) (hz : z ∈ U) :
    fderiv ℝ f z = lin (g₁ z) (g₂ z) ∧ fderiv ℝ (fderiv ℝ f) z =
      (lin (g₁₁ z) (g₁₂ z)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (lin (g₁₂ z) (g₂₂ z)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have e : fderiv ℝ f =ᶠ[𝓝 z] fun w => lin (g₁ w) (g₂ w) := by
    filter_upwards [hU.mem_nhds hz] with w hw using (h0 w hw).fderiv
  refine ⟨e.self_of_nhds, ?_⟩
  rw [e.fderiv_eq]
  exact (((h1 z hz).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    ((h2 z hz).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv

/-- A function with continuous second partial derivatives is twice continuously
differentiable. -/
theorem partials_contDiffAt (hU : IsOpen U)
    (h0 : ∀ z ∈ U, HasFDerivAt f (lin (g₁ z) (g₂ z)) z)
    (h1 : ∀ z ∈ U, HasFDerivAt g₁ (lin (g₁₁ z) (g₁₂ z)) z)
    (h2 : ∀ z ∈ U, HasFDerivAt g₂ (lin (g₁₂ z) (g₂₂ z)) z)
    (c1 : ContinuousOn g₁₁ U) (c2 : ContinuousOn g₁₂ U) (c3 : ContinuousOn g₂₂ U)
    (hz : z ∈ U) : ContDiffAt ℝ 2 f z := by
  have one : ∀ {g p r : ℝ × ℝ → ℝ}, (∀ z ∈ U, HasFDerivAt g (lin (p z) (r z)) z) →
      ContinuousOn p U → ContinuousOn r U → ContDiffOn ℝ 1 g U := by
    intro g p r hg hp hr
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun w hw => (hg w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (f := fun w => lin (p w) (r w)) ?_ fun w hw => (hg w hw).fderiv
    exact (hp.smul continuousOn_const).add (hr.smul continuousOn_const)
  have two : ContDiffOn ℝ 2 f U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun w hw => (h0 w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun w => lin (g₁ w) (g₂ w)) ?_ fun w hw => (h0 w hw).fderiv
    exact ((one h1 c1 c2).smul contDiffOn_const).add ((one h2 c2 c3).smul contDiffOn_const)
  exact two.contDiffAt (hU.mem_nhds hz)

end Partials

theorem norm_smulRight_fst (l : ℝ × ℝ →L[ℝ] ℝ) :
    ‖l.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ ‖l‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)

theorem norm_smulRight_snd (l : ℝ × ℝ →L[ℝ] ℝ) :
    ‖l.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ ‖l‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)

/-- The norm of a second derivative is at most the sum of the four partial derivatives. -/
theorem norm_second_le (x y w : ℝ) :
    ‖(lin x y).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (lin y w).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ |x| + 2*|y| + |w| := by
  have h1 := norm_smulRight_fst (lin x y)
  have h2 := norm_smulRight_snd (lin y w)
  have h3 := Branch.norm_lin_le x y
  have h4 := Branch.norm_lin_le y w
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The diagonal of the plane of the two spacings. -/
def diag : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

theorem diag_apply (x : ℝ) : diag x = (x, x) := rfl

theorem norm_diag_le (x : ℝ) : ‖diag x‖ ≤ ‖x‖ := by
  rw [diag_apply, Prod.norm_def, max_self]

/-- The second derivative of the restriction to the diagonal. -/
theorem fderiv_diag {f : ℝ × ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f (x, x)) (v w : ℝ) :
    fderiv ℝ (fderiv ℝ fun x => f (x, x)) x v w =
      fderiv ℝ (fderiv ℝ f) (x, x) (v, v) (w, w) := by
  have e : fderiv ℝ (fun x => f (x, x)) =ᶠ[𝓝 x] fun w => (fderiv ℝ f (diag w)).comp diag := by
    filter_upwards [diag.continuous.continuousAt.eventually (Pure.differentiable_near h)]
      with w h1
    exact (h1.hasFDerivAt.comp w diag.hasFDerivAt).fderiv
  have h1 : HasFDerivAt (fun w => fderiv ℝ f (diag w))
      ((fderiv ℝ (fderiv ℝ f) (diag x)).comp diag) x :=
    HasFDerivAt.comp x (Pure.differentiable_fderiv h).hasFDerivAt diag.hasFDerivAt
  have h2 := h1.clm_comp (hasFDerivAt_const diag x)
  rw [e.fderiv_eq, h2.fderiv]
  simp [diag_apply]

end Crystal.Main
