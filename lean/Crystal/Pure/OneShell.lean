-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Common

/-! Derivatives of one power of a squared length, and their size near the unit crystal. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

/-- Half the derivative of the squared length `ell α β` at `y`. -/
def ellD (α β : ℝ) (y : R2) : R2 →L[ℝ] ℝ :=
  (α*y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (β*y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Half the second derivative of the squared length `ell α β`. -/
def ellQ (α β : ℝ) : R2 →L[ℝ] R2 →L[ℝ] ℝ :=
  α • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    β • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem ellD_apply (α β : ℝ) (y e : R2) : ellD α β y e = α*y.1*e.1 + β*y.2*e.2 := by
  simp [ellD]

theorem ellQ_apply (α β : ℝ) (e e' : R2) : ellQ α β e e' = α*e.1*e'.1 + β*e.2*e'.2 := by
  simp [ellQ]; ring

theorem ellQ_eq (α β : ℝ) (y : R2) : ellQ α β y = ellD α β y := by
  ext <;> simp [ellQ_apply, ellD_apply]

theorem hasFDerivAt_ell (α β : ℝ) (y : R2) :
    HasFDerivAt (ell α β) ((2:ℝ) • ellD α β y) y := by
  have h1 : HasFDerivAt (fun y : R2 => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : R2 => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have h := ((h1.pow 2).const_mul α).add ((h2.pow 2).const_mul β)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [ell])
  ext <;> simp [ellD_apply] <;> ring

theorem contDiff_ell (α β : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (ell α β) := by
  unfold ell; fun_prop

theorem isOpen_ell_pos (α β : ℝ) : IsOpen {y : R2 | 0 < ell α β y} :=
  isOpen_lt continuous_const (contDiff_ell α β (n := 0)).continuous

theorem contDiffAt_shell {α β σ : ℝ} {y : R2} (hy : 0 < ell α β y) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y => (ell α β y)^(-σ/2)) y :=
  (contDiff_ell α β).contDiffAt.rpow_const_of_ne hy.ne'

theorem hasFDerivAt_shell {α β σ : ℝ} {y : R2} (hy : 0 < ell α β y) :
    HasFDerivAt (fun y => (ell α β y)^(-σ/2)) ((-σ*(ell α β y)^(-σ/2-1)) • ellD α β y) y := by
  refine ((hasFDerivAt_ell α β y).rpow_const (p := -σ/2) (Or.inl hy.ne')).congr_fderiv ?_
  rw [smul_smul]; congr 1; ring

theorem hasFDerivAt_fderiv_shell {α β σ : ℝ} {y : R2} (hy : 0 < ell α β y) :
    HasFDerivAt (fderiv ℝ (fun y => (ell α β y)^(-σ/2)))
      ((-σ*(ell α β y)^(-σ/2-1)) • ellQ α β +
        ((σ*(σ+2)*(ell α β y)^(-σ/2-2)) • ellD α β y).smulRight (ellD α β y)) y := by
  have h1 : HasFDerivAt (fun y => -σ*(ell α β y)^(-σ/2-1))
      ((σ*(σ+2)*(ell α β y)^(-σ/2-2)) • ellD α β y) y := by
    refine (((hasFDerivAt_ell α β y).rpow_const (p := -σ/2-1)
      (Or.inl hy.ne')).const_mul (-σ)).congr_fderiv ?_
    rw [smul_smul, smul_smul, show -σ/2-1-1 = -σ/2-2 by ring]; congr 1; ring
  have h2 : HasFDerivAt (fun y => ellD α β y) (ellQ α β) y := by
    have h := (ellQ α β).hasFDerivAt (x := y)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => (ellQ_eq α β z).symm)
  refine (h1.fun_smul h2).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ell_pos α β).mem_nhds hy] with z hz
  exact (hasFDerivAt_shell hz).fderiv

/-- First and second derivative of one shell. -/
theorem shell_derivs {α β σ : ℝ} {y : R2} (hy : 0 < ell α β y) (e e' : R2) :
    fderiv ℝ (fun y => (ell α β y)^(-σ/2)) y e =
      -σ*(ell α β y)^(-σ/2-1)*(α*y.1*e.1 + β*y.2*e.2) ∧
    fderiv ℝ (fderiv ℝ (fun y => (ell α β y)^(-σ/2))) y e e' =
      σ*(σ+2)*(ell α β y)^(-σ/2-2)*(α*y.1*e.1 + β*y.2*e.2)*(α*y.1*e'.1 + β*y.2*e'.2)
        - σ*(ell α β y)^(-σ/2-1)*(α*e.1*e'.1 + β*e.2*e'.2) := by
  constructor
  · rw [(hasFDerivAt_shell hy).fderiv]
    simp [ellD_apply]
  · rw [(hasFDerivAt_fderiv_shell hy).fderiv]
    simp [ellD_apply, ellQ_apply]
    ring

theorem abs_fst_le (e : R2) : |e.1| ≤ ‖e‖ := norm_fst_le e
theorem abs_snd_le (e : R2) : |e.2| ≤ ‖e‖ := norm_snd_le e

theorem norm_ellD_le {α β : ℝ} (hα : |α| ≤ 4) (hβ : |β| ≤ 4) {y : R2} (hy : ‖y-1‖ ≤ 1/40) :
    ‖ellD α β y‖ ≤ 12 := by
  have h1 : |y.1| ≤ 3/2 := by
    have := abs_le.mp ((abs_fst_le (y-1)).trans hy)
    simp only [Prod.fst_sub, Prod.fst_one] at this
    rw [abs_le]; constructor <;> linarith
  have h2 : |y.2| ≤ 3/2 := by
    have := abs_le.mp ((abs_snd_le (y-1)).trans hy)
    simp only [Prod.snd_sub, Prod.snd_one] at this
    rw [abs_le]; constructor <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun e => ?_
  rw [ellD_apply, Real.norm_eq_abs]
  calc |α*y.1*e.1 + β*y.2*e.2| ≤ |α*y.1*e.1| + |β*y.2*e.2| := abs_add_le _ _
    _ = |α| * |y.1| * |e.1| + |β| * |y.2| * |e.2| := by simp [abs_mul]
    _ ≤ 4*(3/2)*‖e‖ + 4*(3/2)*‖e‖ := by
      gcongr
      · exact abs_fst_le e
      · exact abs_snd_le e
    _ = 12*‖e‖ := by ring

/-- A second derivative is bounded by its values on pairs of vectors. -/
theorem second_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ e e', |L e e'| ≤ K*‖e‖*‖e'‖) :
    ‖L‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e => ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e' => h e e'

theorem norm_ellQ_le {α β : ℝ} (hα : |α| ≤ 4) (hβ : |β| ≤ 4) : ‖ellQ α β‖ ≤ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun e => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e' => ?_
  rw [ellQ_apply, Real.norm_eq_abs]
  calc |α*e.1*e'.1 + β*e.2*e'.2| ≤ |α*e.1*e'.1| + |β*e.2*e'.2| := abs_add_le _ _
    _ = |α| * |e.1| * |e'.1| + |β| * |e.2| * |e'.2| := by simp [abs_mul]
    _ ≤ 4*‖e‖*‖e'‖ + 4*‖e‖*‖e'‖ := by
      gcongr
      · exact abs_fst_le e
      · exact abs_fst_le e'
      · exact abs_snd_le e
      · exact abs_snd_le e'
    _ = 8*‖e‖*‖e'‖ := by ring

/-- Near the unit crystal a squared length changes by a small relative amount. -/
theorem ell_lower {α β ρ : ℝ} (hα : |α| ≤ 4) (hβ : |β| ≤ 4) (h1 : 1 ≤ α+β) (hρ : ρ ≤ 1/40)
    {y : R2} (hy : ‖y-1‖ ≤ ρ) : (α+β)*(1-20*ρ) ≤ ell α β y := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  have key : ∀ t : ℝ, |t-1| ≤ ρ → |t^2-1| ≤ 5/2*ρ := by
    intro t ht
    have h := abs_le.mp ht
    rw [abs_le]; constructor <;> nlinarith
  have k1 := key y.1 (by simpa using (abs_fst_le (y-1)).trans hy)
  have k2 := key y.2 (by simpa using (abs_snd_le (y-1)).trans hy)
  have m1 : |α*(y.1^2-1)| ≤ 4*(5/2*ρ) := by rw [abs_mul]; gcongr
  have m2 : |β*(y.2^2-1)| ≤ 4*(5/2*ρ) := by rw [abs_mul]; gcongr
  have n1 := (abs_le.mp m1).1
  have n2 := (abs_le.mp m2).1
  unfold ell
  nlinarith

/-- Size of one shell and of its first two derivatives near the unit crystal. -/
theorem one_shell {α β σ ρ κ : ℝ} (hα : |α| ≤ 4) (hβ : |β| ≤ 4) (h1 : 1 ≤ α+β) (hσ : 1 ≤ σ)
    (hρ : ρ ≤ 1/40) (hκ : ρ*σ ≤ κ) (y : R2) (hy : ‖y-1‖ ≤ ρ) :
    let φ := fun y => (ell α β y)^(-σ/2)
    let M := 2000*Real.exp (20*κ)
    ContDiffAt ℝ 2 φ y ∧ |φ y| ≤ M*(α+β)^(-σ/2) ∧
    ‖fderiv ℝ φ y‖ ≤ M*σ*(α+β)^(-σ/2) ∧ ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M*σ^2*(α+β)^(-σ/2) ∧
    |φ y - (α+β)^(-σ/2)| ≤ M*σ*‖y-1‖*(α+β)^(-σ/2) := by
  intro φ M
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  set E := Real.exp (20*κ)*(α+β)^(-σ/2) with hE
  have hE0 : 0 < E := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  have half : ∀ w : R2, ‖w-1‖ ≤ ρ → 1/2 ≤ ell α β w := fun w hw => by
    have := ell_lower hα hβ h1 hρ hw
    nlinarith
  have size : ∀ w : R2, ‖w-1‖ ≤ ρ → (ell α β w)^(-σ/2) ≤ E := fun w hw => by
    have h2 := ell_lower hα hβ h1 hρ hw
    have h3 : Real.exp (-(40*ρ)) ≤ 1-20*ρ := by
      have h4 := Real.add_one_le_exp (40*ρ)
      have h5 : Real.exp (-(40*ρ))*Real.exp (40*ρ) = 1 := by rw [← Real.exp_add]; simp
      have h6 := Real.exp_pos (-(40*ρ))
      by_contra hc
      push Not at hc
      nlinarith
    have h7 : (α+β)*Real.exp (-(40*ρ)) ≤ ell α β w :=
      (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h2
    calc (ell α β w)^(-σ/2) ≤ ((α+β)*Real.exp (-(40*ρ)))^(-σ/2) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (Real.exp_pos _)) h7 (by linarith)
      _ = (α+β)^(-σ/2)*Real.exp (20*(ρ*σ)) := by
          rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring
      _ ≤ (α+β)^(-σ/2)*Real.exp (20*κ) := by
          gcongr
      _ = E := by rw [hE]; ring
  have down : ∀ w : R2, ‖w-1‖ ≤ ρ → (ell α β w)^(-σ/2-1) ≤ 2*E := fun w hw => by
    have h2 := half w hw
    rw [Real.rpow_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [size w hw]
  have down2 : ∀ w : R2, ‖w-1‖ ≤ ρ → (ell α β w)^(-σ/2-2) ≤ 4*E := fun w hw => by
    have h2 := half w hw
    rw [show -σ/2-2 = -σ/2-1-1 by ring, Real.rpow_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [down w hw]
  have pos : ∀ w : R2, ‖w-1‖ ≤ ρ → 0 < ell α β w := fun w hw => by linarith [half w hw]
  have first : ∀ w : R2, ‖w-1‖ ≤ ρ → ‖fderiv ℝ φ w‖ ≤ 2000*σ*E := fun w hw => by
    rw [(hasFDerivAt_shell (pos w hw)).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ σ), abs_of_nonneg (Real.rpow_nonneg (pos w hw).le _)]
    calc σ*(ell α β w)^(-σ/2-1)*‖ellD α β w‖ ≤ σ*(2*E)*12 := by
          gcongr
          · exact down w hw
          · exact norm_ellD_le hα hβ (hw.trans hρ)
      _ ≤ 2000*σ*E := by nlinarith [mul_pos (by linarith : 0 < σ) hE0]
  refine ⟨contDiffAt_shell (pos y hy), ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.rpow_nonneg (pos y hy).le _)]
    calc φ y ≤ E := size y hy
      _ ≤ 2000*E := by linarith
      _ = _ := by simp only [M, hE]; ring
  · exact (first y hy).trans (le_of_eq (by simp only [M, hE]; ring))
  · rw [(hasFDerivAt_fderiv_shell (pos y hy)).fderiv]
    have hc1 : |-σ*(ell α β y)^(-σ/2-1)| ≤ σ*(2*E) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ σ),
        abs_of_nonneg (Real.rpow_nonneg (pos y hy).le _)]
      gcongr
      exact down y hy
    have hc2 : |σ*(σ+2)*(ell α β y)^(-σ/2-2)| ≤ σ*(σ+2)*(4*E) := by
      rw [abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg (pos y hy).le _))]
      gcongr
      exact down2 y hy
    have hA : ∀ e : R2, |ellD α β y e| ≤ 12*‖e‖ := fun e =>
      (ellD α β y).le_of_opNorm_le (norm_ellD_le hα hβ (hy.trans hρ)) e
    have hB : ∀ e e' : R2, |ellQ α β e e'| ≤ 8*‖e‖*‖e'‖ := fun e e' =>
      (ellQ α β).le_of_opNorm₂_le_of_le (norm_ellQ_le hα hβ) le_rfl le_rfl
    have hK : σ*(2*E)*8 + σ*(σ+2)*(4*E)*12*12 ≤ M*σ^2*(α+β)^(-σ/2) := by
      have h3 : 0 ≤ (σ-1)*(σ*E) := mul_nonneg (by linarith) (by positivity)
      calc _ ≤ 2000*σ^2*E := by nlinarith
        _ = _ := by simp only [M, hE]; ring
    refine second_norm_le (by positivity) fun e e' => ?_
    calc |((-σ*(ell α β y)^(-σ/2-1)) • ellQ α β +
          ((σ*(σ+2)*(ell α β y)^(-σ/2-2)) • ellD α β y).smulRight (ellD α β y)) e e'|
        = |(-σ*(ell α β y)^(-σ/2-1))*ellQ α β e e' +
          (σ*(σ+2)*(ell α β y)^(-σ/2-2))*ellD α β y e*ellD α β y e'| := by simp
      _ ≤ |-σ*(ell α β y)^(-σ/2-1)| * |ellQ α β e e'| +
          |σ*(σ+2)*(ell α β y)^(-σ/2-2)| * |ellD α β y e| * |ellD α β y e'| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ σ*(2*E)*(8*‖e‖*‖e'‖) + σ*(σ+2)*(4*E)*(12*‖e‖)*(12*‖e'‖) := by
          gcongr
          · exact hB e e'
          · exact hA e
          · exact hA e'
      _ = (σ*(2*E)*8 + σ*(σ+2)*(4*E)*12*12)*‖e‖*‖e'‖ := by ring
      _ ≤ M*σ^2*(α+β)^(-σ/2)*‖e‖*‖e'‖ := by gcongr
  · have hc : Convex ℝ (closedBall (1:R2) ρ) := convex_closedBall _ _
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := φ)
      (f' := fun w => fderiv ℝ φ w) (C := 2000*σ*E)
      (fun w hw => ((contDiffAt_shell (n := 1) (pos w (mem_closedBall_iff_norm.1 hw))).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => first w (mem_closedBall_iff_norm.1 hw))
      (mem_closedBall_self hρ0) (mem_closedBall_iff_norm.2 hy)
    have h1' : φ 1 = (α+β)^(-σ/2) := by simp [φ, ell]
    rw [h1', Real.norm_eq_abs] at h
    exact h.trans (le_of_eq (by simp only [M, hE]; ring))

end Crystal.Pure
