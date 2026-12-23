-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Envelope
public import Crystal.Pure.Family

/-! The branches of box minimizers are critical, Lipschitz and smooth in `u`, and their derivative
solves the linearized equation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u u' M : ℝ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {one : E} {vol : E → ℝ}
  {S : ℝ → E → ℝ} {zq : ℝ → E}

/-- Normalized enthalpy built from a volume and a site sum. -/
def enth (vol : E → ℝ) (S : ℝ → E → ℝ) (b s u : ℝ) (z : E) : ℝ :=
  Pn b s u*vol z + S (b*s) z - u*S s z

/-- The derivative of the normalized enthalpy in `u`. -/
def enthU (vol : E → ℝ) (S : ℝ → E → ℝ) (s : ℝ) (z : E) : ℝ := dP s*vol z - S s z

theorem Pn_affine (b s u : ℝ) : Pn b s u = Pn b s 0 + u*dP s := by rw [Pn, Pn, dP]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The normalized enthalpy is affine in `u`. -/
theorem enth_affine (vol : E → ℝ) (S : ℝ → E → ℝ) (b s u : ℝ) :
    (fun y => enth vol S b s 0 y + u*enthU vol S s y) = enth vol S b s u := by
  funext y
  rw [enth, enth, enthU, Pn_affine b s u]; ring

theorem HF_affine (b s u z : ℝ) : HF b s u z = HF b s 0 z + u*KF s z :=
  (congrFun (enth_affine volF SF b s u) z).symm

theorem HH_affine (b s u : ℝ) (z : R2) : HH b s u z = HH b s 0 z + u*KH s z :=
  (congrFun (enth_affine volH SH b s u) z).symm

theorem Fam.box_sub (hf : Fam A one vol S) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) :
    closedBall one (c/s) ⊆ A :=
  (closedBall_subset_closedBall ((div_le_self hc.le (by linarith)).trans hc')).trans hf.box

theorem Fam.enth_smooth (hf : Fam A one vol S) (hb : 1 < b) (hs : 3 < s) (u : ℝ) :
    ContDiffOn ℝ ∞ (enth vol S b s u) A :=
  ((contDiffOn_const.mul hf.vol_smooth).add (hf.S_smooth _ (by nlinarith))).sub
    (contDiffOn_const.mul (hf.S_smooth _ hs))

theorem Fam.enthU_smooth (hf : Fam A one vol S) (hs : 3 < s) : ContDiffOn ℝ ∞ (enthU vol S s) A :=
  (contDiffOn_const.mul hf.vol_smooth).sub (hf.S_smooth _ hs)

theorem Fam.two (hf : Fam A one vol S) {f : E → ℝ} (h : ContDiffOn ℝ ∞ f A) {y : E} (hy : y ∈ A) :
    ContDiffAt ℝ 2 f y :=
  (h.contDiffAt (hf.isOpen.mem_nhds hy)).of_le (by norm_cast)

/-- A minimizer inside the box is a critical point. -/
theorem Good.critical {H : ℝ → E → ℝ} (hG : Good b c C₁ m s one H zq)
    (hu : u ∈ Icc 0 (umax b s)) : fderiv ℝ (H u) (zq u) = 0 := by
  have h : IsLocalMin (H u) (zq u) := (hG.min u hu).isLocalMin
    (mem_of_superset (isOpen_ball.mem_nhds (hG.mem u hu)) ball_subset_closedBall)
  exact h.fderiv_eq_zero

theorem Good.mem_box {H : ℝ → E → ℝ} (hG : Good b c C₁ m s one H zq)
    (hu : u ∈ Icc 0 (umax b s)) : zq u ∈ closedBall one (c/s) :=
  ball_subset_closedBall (hG.mem u hu)

/-- The step of a branch is controlled by the step of `u`, the size of the gradient of the
`u`-derivative and the curvature. -/
theorem Fam.step (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s)
    (hG : Good b c C₁ m s one (enth vol S b s) zq)
    (hK : ∀ y ∈ closedBall one (c/s), ‖fderiv ℝ (enthU vol S s) y‖ ≤ M)
    (hu : u ∈ Icc 0 (umax b s)) (hu' : u' ∈ Icc 0 (umax b s)) :
    m*s^2*‖zq u - zq u'‖ ≤ M*|u-u'| := by
  have hA := hf.box_sub hc hc' hs
  have hz := hG.mem_box hu
  have hz' := hG.mem_box hu'
  have h1 := Crystal.Branch.tt_c (convex_closedBall one (c/s))
    (fun w hw => hf.two (hf.enth_smooth hb hs u) (hA hw)) (hG.low u hu) hz hz'
  have d : ∀ v, fderiv ℝ (enth vol S b s v) (zq u') = fderiv ℝ (enth vol S b s 0) (zq u') +
      v • fderiv ℝ (enthU vol S s) (zq u') := fun v => by
    rw [← enth_affine vol S b s v]
    exact (fderiv_affine (hf.two (hf.enth_smooth hb hs 0) (hA hz'))
      (hf.two (hf.enthU_smooth hs) (hA hz')) v).1
  have d1 := d u
  have d2 := d u'
  rw [hG.critical hu'] at d2
  have d3 : fderiv ℝ (enth vol S b s u) (zq u') = (u-u') • fderiv ℝ (enthU vol S s) (zq u') := by
    rw [d1, sub_smul, eq_neg_of_add_eq_zero_left d2.symm]; abel
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK _ hz')
  have h2 : (fderiv ℝ (enth vol S b s u) (zq u) - fderiv ℝ (enth vol S b s u) (zq u'))
      (zq u - zq u') ≤ M*|u-u'| * ‖zq u - zq u'‖ := by
    rw [hG.critical hu, d3, zero_sub]
    refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm M]
    gcongr
    exact hK _ hz'
  rcases (norm_nonneg (zq u - zq u')).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc m*s^2*‖zq u - zq u'‖ * ‖zq u - zq u'‖ = m*s^2*‖zq u - zq u'‖^2 := by ring
      _ ≤ _ := h1.trans h2

variable [FiniteDimensional ℝ E]

theorem Fam.branch_continuous (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) :
    ContinuousOn zq (Icc 0 (umax b s)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨M, hM, hK⟩ := exists_Bd hf.isOpen (hf.enthU_smooth hs)
    (isCompact_closedBall one (c/s)) (hf.box_sub hc hc' hs)
  have hp : 0 < m*s^2 := by positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (M/(m*s^2)))
    fun u hu u' hu' => ?_).continuousOn
  have h := hf.step hb hc hc' hs hG (fun y hy => (hK y hy).2.1) hu hu'
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq, div_mul_eq_mul_div,
    le_div_iff₀ hp]
  linarith

/-- A branch is smooth in `u`, and its derivative is the only solution of the linearized
equation. -/
theorem Fam.branch_deriv (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq)
    (hu : u ∈ Icc 0 (umax b s)) :
    ∃ ζ : E, HasDerivWithinAt zq ζ (Icc 0 (umax b s)) u ∧
      fderiv ℝ (fderiv ℝ (enth vol S b s u)) (zq u) ζ = -fderiv ℝ (enthU vol S s) (zq u) ∧
      (∀ ζ', fderiv ℝ (fderiv ℝ (enth vol S b s u)) (zq u) ζ' =
        -fderiv ℝ (enthU vol S s) (zq u) → ζ' = ζ) ∧
      ∃ g : ℝ → E, ContDiffAt ℝ ∞ g u ∧ ∀ᶠ v in 𝓝[Icc 0 (umax b s)] u, zq v = g v := by
  have hA := hf.box_sub hc hc' hs
  have h := affine_branch (m := m*s^2) hf.isOpen (hf.enth_smooth hb hs 0) (hf.enthU_smooth hs)
    (z := zq) (I := Icc 0 (umax b s)) (fun v hv => hA (hG.mem_box hv))
    (fun v hv => by rw [enth_affine]; exact hG.critical hv) hu (by positivity)
    (hf.branch_continuous hb hc hc' hs hm hG u hu)
    (fun e => by rw [enth_affine]; exact hG.low u hu _ (hG.mem_box hu) e)
  rw [enth_affine] at h
  exact h

/-- The minimal value along a branch has the `u`-derivative of the enthalpy as derivative. -/
theorem Fam.value_deriv (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq)
    (hu : u ∈ Icc 0 (umax b s)) :
    HasDerivWithinAt (fun v => enth vol S b s v (zq v)) (enthU vol S s (zq u))
      (Icc 0 (umax b s)) u := by
  have hA := hf.box_sub hc hc' hs
  have h1 : ContinuousWithinAt (fun v => enthU vol S s (zq v)) (Icc 0 (umax b s)) u :=
    ContinuousAt.comp_continuousWithinAt
      (hf.two (hf.enthU_smooth hs) (hA (hG.mem_box hu))).continuousAt
      (hf.branch_continuous hb hc hc' hs hm hG u hu)
  have h2 := Crystal.Branch.envelope_min (H₀ := enth vol S b s 0) (K := enthU vol S s)
    (Q := closedBall one (c/s)) hu
    (fun v hv => ⟨hG.mem_box hv, by rw [enth_affine]; exact hG.min v hv⟩) h1
  exact h2.congr_of_eventuallyEq
    (Eventually.of_forall fun v => (congrFun (enth_affine vol S b s v) (zq v)).symm)
    (congrFun (enth_affine vol S b s u) (zq u)).symm

end Generic

variable {zF : ℝ → ℝ} {zH : ℝ → R2}

/-- Both branches are critical points, and Lipschitz in `u` with a constant of order `1/s`. -/
theorem branch_lipschitz (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (hin : IN2 b c) (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    (∀ zF, Good b c C₁ m s 1 (HF b s) zF → ∀ u ∈ Icc 0 (umax b s),
      fderiv ℝ (HF b s u) (zF u) = 0 ∧
        ∀ u' ∈ Icc 0 (umax b s), ‖zF u - zF u'‖ ≤ C*|u-u'|/s) ∧
    ∀ zH, Good b c C₁ m s 1 (HH b s) zH → ∀ u ∈ Icc 0 (umax b s),
      fderiv ℝ (HH b s u) (zH u) = 0 ∧
        ∀ u' ∈ Icc 0 (umax b s), ‖zH u - zH u'‖ ≤ C*|u-u'|/s := by
  obtain ⟨M, s₀, h⟩ := K_bounds hc hc' hin
  have conv : ∀ {s t d : ℝ}, 3 < s → m*s^2*t ≤ M*s*d → 0 ≤ d → t ≤ (|M|/m+1)*d/s := by
    intro s t d hs h hd
    have hs0 : 0 < s := by linarith
    have h1 : m*s*t ≤ |M| * d := by
      refine le_of_mul_le_mul_right ?_ hs0
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (le_abs_self M)) hs0.le) hd]
    rw [le_div_iff₀ hs0]
    calc t*s = m*s*t/m := by field_simp
      _ ≤ |M| * d/m := by gcongr
      _ ≤ (|M|/m+1)*d := by rw [add_mul, one_mul, div_mul_eq_mul_div]; linarith
  refine ⟨|M|/m+1, max s₀ 4, by positivity, fun s hs => ?_⟩
  have hs0 : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs3 : 3 < s := by linarith [(le_max_right s₀ 4).trans hs]
  obtain ⟨_, _, k3, k4⟩ := h s hs0
  exact ⟨fun zF hG u hu => ⟨hG.critical hu, fun u' hu' => conv hs3
      (fam_F.step hb hc hc' hs3 hG (fun y hy => (k4 y hy).2.1) hu hu') (abs_nonneg _)⟩,
    fun zH hG u hu => ⟨hG.critical hu, fun u' hu' => conv hs3
      (fam_H.step hb hc hc' hs3 hG (fun y hy => (k3 y hy).2.1) hu hu') (abs_nonneg _)⟩⟩

/-- The HCP branch is smooth in `u` up to the end points, and its derivative is the only solution
of the linearized equation. -/
theorem branch_deriv_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HH b s) zH) (hu : u ∈ Icc 0 (umax b s)) :
    ∃ ζ : R2, HasDerivWithinAt zH ζ (Icc 0 (umax b s)) u ∧
      fderiv ℝ (fderiv ℝ (HH b s u)) (zH u) ζ = -fderiv ℝ (KH s) (zH u) ∧
      (∀ ζ', fderiv ℝ (fderiv ℝ (HH b s u)) (zH u) ζ' = -fderiv ℝ (KH s) (zH u) → ζ' = ζ) ∧
      ∃ g : ℝ → R2, ContDiffAt ℝ ∞ g u ∧ ∀ᶠ v in 𝓝[Icc 0 (umax b s)] u, zH v = g v :=
  fam_H.branch_deriv hb hc hc' hs hm hG hu

/-- The FCC branch is smooth in `u` up to the end points, and its derivative is the only solution
of the linearized equation. -/
theorem branch_deriv_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HF b s) zF) (hu : u ∈ Icc 0 (umax b s)) :
    ∃ ζ : ℝ, HasDerivWithinAt zF ζ (Icc 0 (umax b s)) u ∧
      fderiv ℝ (fderiv ℝ (HF b s u)) (zF u) ζ = -fderiv ℝ (KF s) (zF u) ∧
      (∀ ζ', fderiv ℝ (fderiv ℝ (HF b s u)) (zF u) ζ' = -fderiv ℝ (KF s) (zF u) → ζ' = ζ) ∧
      ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g u ∧ ∀ᶠ v in 𝓝[Icc 0 (umax b s)] u, zF v = g v :=
  fam_F.branch_deriv hb hc hc' hs hm hG hu

theorem branch_continuous_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HH b s) zH) : ContinuousOn zH (Icc 0 (umax b s)) :=
  fam_H.branch_continuous hb hc hc' hs hm hG

theorem branch_continuous_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HF b s) zF) : ContinuousOn zF (Icc 0 (umax b s)) :=
  fam_F.branch_continuous hb hc hc' hs hm hG

end Crystal.Pure
