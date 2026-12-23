-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.SplitBalance
public import Crystal.Pure.Bridge
public import Crystal.Branch.BoxMinimizers

/-! Both pure crystals have a branch of minimizers near the unit crystal, with uniform bounds for
its distance, its saving and the curvature. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

open Crystal.Branch (RelaxedAt Wpow Ppow Apow T0 kap kap_pos Qf G1 G2 H11 H12 H22 lin box cb)

/-- The envelope at the extra length is the envelope of the interaction. -/
theorem BB_eq (b s u : ℝ) : BB b s u = Apow b s u T0 := rfl

theorem relaxedAt_congr {E : Type*} [NormedAddCommGroup E] {f g : E → ℝ} {x₀ z : E}
    {r k d e : ℝ} (h : RelaxedAt f x₀ r k d e z) (hr : 0 ≤ r)
    (hfg : ∀ x ∈ closedBall x₀ r, g x = f x) : RelaxedAt g x₀ r k d e z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hz := hfg z (ball_subset_closedBall h1)
  refine ⟨h1, h2, ?_, fun x hx => ?_⟩
  · rw [hz, hfg x₀ (mem_closedBall_self hr)]; exact h3
  · rw [hz, hfg x hx]; exact h4 x hx

section
variable {b s u N : ℝ}

/-- The second derivative of the HCP enthalpy in the box. -/
theorem HH_second (hb : 1 < b) (hs : 5 ≤ s) (hu : u ∈ Icc 0 (umax b s)) {z : R2}
    (hz : z ∈ box b s) (hzA : z ∈ Adm) (v w : R2) :
    fderiv ℝ (fderiv ℝ (HH b s u)) z v w =
      (H11 .H (Wpow b s u) (Ppow b s u) z*v.1 + H12 .H (Wpow b s u) (Ppow b s u) z*v.2)*w.1 +
      (H12 .H (Wpow b s u) (Ppow b s u) z*v.1 + H22 .H (Wpow b s u) (Ppow b s u) z*v.2)*w.2 := by
  have hA := Crystal.Branch.Adm.pow (b := b) (s := s) u hu.1 hu.2
  have hU : ∀ᶠ y in 𝓝 z, y ∈ box b s ∧ y ∈ Adm :=
    Filter.Eventually.and ((Crystal.Branch.isOpen_box b s).mem_nhds hz) (isOpen_Adm.mem_nhds hzA)
  have e0 : ∀ y ∈ Adm, HH b s u y = Crystal.Branch.H2 .H (Wpow b s u) (Ppow b s u) y :=
    fun y hy => HH_eq hb (by linarith) hy u
  have e1 : fderiv ℝ (HH b s u) =ᶠ[𝓝 z] fun y =>
      lin (G1 .H (Wpow b s u) (Ppow b s u) y) (G2 .H (Wpow b s u) (Ppow b s u) y) := by
    filter_upwards [hU] with y hy
    refine ((Crystal.Branch.H2_C2 hb hs hA hy.1 .H).1.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_Adm.mem_nhds hy.2] with x hx using e0 x hx
  obtain ⟨-, d1, d2⟩ := Crystal.Branch.H2_C2 hb hs hA hz .H
  have d3 := (d1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (d2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [(d3.congr_of_eventuallyEq e1).fderiv]
  simp

/-- The second derivative of the FCC enthalpy in the box. -/
theorem HF_second (hb : 1 < b) (hs : 5 ≤ s) (hu : u ∈ Icc 0 (umax b s)) {z : ℝ}
    (hz : ((z,z) : ℝ × ℝ) ∈ box b s) (hz0 : 0 < z) (v w : ℝ) :
    fderiv ℝ (fderiv ℝ (HF b s u)) z v w =
      Qf .F (Wpow b s u) (Ppow b s u) (z,z) (1,1)*v*w := by
  have hA := Crystal.Branch.Adm.pow (b := b) (s := s) u hu.1 hu.2
  have hbox : IsOpen {y : ℝ | ((y,y) : ℝ × ℝ) ∈ box b s} :=
    (Crystal.Branch.isOpen_box b s).preimage (continuous_id.prodMk continuous_id)
  have hU : ∀ᶠ y in 𝓝 z, ((y,y) : ℝ × ℝ) ∈ box b s ∧ 0 < y :=
    Filter.Eventually.and (hbox.mem_nhds hz) (lt_mem_nhds hz0)
  have e1 : fderiv ℝ (HF b s u) =ᶠ[𝓝 z] fun y =>
      (G1 .F (Wpow b s u) (Ppow b s u) (y,y) + G2 .F (Wpow b s u) (Ppow b s u) (y,y)) •
        ContinuousLinearMap.id ℝ ℝ := by
    filter_upwards [hU] with y hy
    refine (((Crystal.Branch.diag_deriv hb hs hA .F hy.1).1.hasFDerivAt.congr_of_eventuallyEq
      ?_).congr_fderiv ?_).fderiv
    · filter_upwards [lt_mem_nhds hy.2] with x hx using HF_eq hb (by linarith) hx u
    · ext; simp
  have d2 := (Crystal.Branch.diag_deriv hb hs hA .F hz).2.hasFDerivAt.smul_const
    (ContinuousLinearMap.id ℝ ℝ)
  rw [(d2.congr_of_eventuallyEq e1).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply,ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- A quadratic form in two variables between zero and `N` times the sum of squares has a bilinear
form bounded by `4N`. -/
theorem bilin_le {a d m : ℝ} (h : ∀ y : ℝ × ℝ, 0 ≤ a*y.1^2 + 2*m*y.1*y.2 + d*y.2^2 ∧
    a*y.1^2 + 2*m*y.1*y.2 + d*y.2^2 ≤ N*(y.1^2+y.2^2)) (v w : R2) :
    |(a*v.1 + m*v.2)*w.1 + (m*v.1 + d*v.2)*w.2| ≤ 4*N*‖v‖*‖w‖ := by
  have h1 := h (1,0)
  have h2 := h (0,1)
  have h3 := h (1,1)
  have h4 := h (1,-1)
  norm_num at h1 h2 h3 h4
  have ha : |a| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have hd : |d| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have hm : |m| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have hN : 0 ≤ N := (abs_nonneg _).trans ha
  have t : ∀ x p q : ℝ, |x| ≤ N → |p| ≤ ‖v‖ → |q| ≤ ‖w‖ → |x*p*q| ≤ N*‖v‖*‖w‖ :=
    fun x p q hx hp hq => by rw [abs_mul, abs_mul]; gcongr
  have t1 := abs_le.1 (t a v.1 w.1 ha (abs_fst_le v) (abs_fst_le w))
  have t2 := abs_le.1 (t m v.2 w.1 hm (abs_snd_le v) (abs_fst_le w))
  have t3 := abs_le.1 (t m v.1 w.2 hm (abs_fst_le v) (abs_snd_le w))
  have t4 := abs_le.1 (t d v.2 w.2 hd (abs_snd_le v) (abs_snd_le w))
  rw [abs_le]
  constructor <;> nlinarith

end

/-- A family of relaxed points with curvature bounds is a good branch. -/
theorem good_of_relaxed {b c C C' m s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {one : E} {H : ℝ → E → ℝ} {zq : ℝ → E} (hs : 0 < s) (hb : 1 < b) (hCC : C ≤ C')
    (h : ∀ u ∈ Icc 0 (umax b s), RelaxedAt (H u) one (c/s) (kap b*s^2) (C*Apow b s u T0/s)
      (C*Apow b s u T0^2) (zq u))
    (low : ∀ u ∈ Icc 0 (umax b s), ∀ y ∈ closedBall one (c/s), ∀ e,
      m*s^2*‖e‖^2 ≤ fderiv ℝ (fderiv ℝ (H u)) y e e)
    (up : ∀ u ∈ Icc 0 (umax b s), ∀ y ∈ closedBall one (c/s),
      ‖fderiv ℝ (fderiv ℝ (H u)) y‖ ≤ C'*s^2) : Good b c C' m s one H zq where
  mem u hu := (h u hu).1
  min u hu := (h u hu).isMinOn (by have := kap_pos hb; positivity)
  near u hu := by
    have hB := BB_pos (b := b) (s := s) hu.1
    refine (h u hu).2.1.trans ?_
    rw [← BB_eq]; gcongr
  gain u hu := by
    have h1 := (h u hu).2.2.1
    rw [← BB_eq] at h1
    have h2 : C*BB b s u^2 ≤ C'*BB b s u^2 := by gcongr
    linarith
  low := low
  up := up

/-- Both crystals have a branch of box minimizers with uniform bounds. -/
theorem in3 (b : ℝ) (hb : 1 < b) : IN3 b := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmain⟩ := Crystal.Branch.box_minimizer hb
  obtain ⟨s₁, h5, hess⟩ := Crystal.Branch.hess_bounds hb
  have hk := kap_pos hb
  have hcb : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb; positivity
  set c := min (min c₁ (cb b/2)) (1/100) with hc
  have hc0 : 0 < c := by positivity
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hccb : c ≤ cb b/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc100 : c ≤ 1/100 := min_le_right _ _
  obtain ⟨s₂, h5', hs₂⟩ := hmain c hc0 hcc₁
  set N := 3*(4*b^2+6)+kap b with hN
  have hN0 : 0 < N := by positivity
  refine ⟨c, C₁+4*N, 2*kap b, max s₁ s₂, hc0, hc100, by positivity, by positivity,
    by linarith [le_max_left s₁ s₂], fun s hs => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs2 : s₂ ≤ s := (le_max_right _ _).trans hs
  have hs5 : 5 ≤ s := h5.trans hs1
  have hs0 : 0 < s := by linarith
  have hr0 : 0 ≤ c/s := by positivity
  have hr : c/s ≤ 1/100 := (div_le_self hc0.le (by linarith)).trans hc100
  have hsub : closedBall (1:R2) (c/s) ⊆ box b s :=
    Crystal.Branch.closedBall_subset_box hb hs0 hccb
  have hAdm : ∀ y ∈ closedBall (1:R2) (c/s), y ∈ Adm := fun y hy =>
    box_sub_Adm ((mem_closedBall_iff_norm.1 hy).trans hr)
  have hpos : ∀ y ∈ closedBall (1:ℝ) (c/s), 0 < y := fun y hy =>
    box_sub_pos ((mem_closedBall_iff_norm.1 hy).trans hr)
  have hdiag : ∀ y ∈ closedBall (1:ℝ) (c/s), ((y,y) : ℝ × ℝ) ∈ box b s := fun y hy =>
    hsub (Crystal.Branch.diag_mem hy)
  have key : ∀ u : ℝ, ∃ zF : ℝ, ∃ zH : R2, u ∈ Icc 0 (umax b s) →
      RelaxedAt (HF b s u) 1 (c/s) (kap b*s^2) (C₁*Apow b s u T0/s) (C₁*Apow b s u T0^2) zF ∧
      RelaxedAt (HH b s u) 1 (c/s) (kap b*s^2) (C₁*Apow b s u T0/s) (C₁*Apow b s u T0^2) zH := by
    intro u
    by_cases hu : u ∈ Icc 0 (umax b s)
    · obtain ⟨⟨zH, h1, -⟩, zF, h2, -⟩ := hs₂ s hs2 _ _ _ (Crystal.Branch.Adm.pow u hu.1 hu.2)
      exact ⟨zF, zH, fun _ => ⟨relaxedAt_congr h2 hr0 fun x hx =>
        HF_eq hb (by linarith) (hpos x hx) u, relaxedAt_congr h1 hr0 fun x hx =>
        HH_eq hb (by linarith) (hAdm x hx) u⟩⟩
    · exact ⟨1, 1, fun h => absurd h hu⟩
  choose zF zH hz using key
  have hQ : ∀ u ∈ Icc 0 (umax b s), ∀ q, ∀ z ∈ box b s, ∀ y : ℝ × ℝ,
      2*kap b*s^2*(y.1^2+y.2^2) ≤ Qf q (Wpow b s u) (Ppow b s u) z y ∧
        Qf q (Wpow b s u) (Ppow b s u) z y ≤ N*s^2*(y.1^2+y.2^2) := fun u hu q z hz y =>
    hess s hs1 _ _ _ (Crystal.Branch.Adm.pow u hu.1 hu.2) q z hz y
  refine ⟨zF, zH, good_of_relaxed hs0 hb (by linarith) (fun u hu => (hz u hu).1) ?_ ?_,
    good_of_relaxed hs0 hb (by linarith) (fun u hu => (hz u hu).2) ?_ ?_⟩
  · intro u hu y hy e
    rw [HF_second hb hs5 hu (hdiag y hy) (hpos y hy)]
    have h1 := (hQ u hu .F (y,y) (hdiag y hy) (1,1)).1
    norm_num at h1
    have h2 : 2*kap b*s^2 ≤ Qf .F (Wpow b s u) (Ppow b s u) (y,y) (1,1) := by
      have : 0 ≤ 2*kap b*s^2 := by positivity
      linarith
    rw [Real.norm_eq_abs, sq_abs]
    calc 2*kap b*s^2*e^2 ≤ Qf .F (Wpow b s u) (Ppow b s u) (y,y) (1,1)*e^2 := by gcongr
      _ = _ := by ring
  · intro u hu y hy
    refine second_norm_le (by positivity) fun v w => ?_
    rw [HF_second hb hs5 hu (hdiag y hy) (hpos y hy)]
    obtain ⟨h1, h2⟩ := hQ u hu .F (y,y) (hdiag y hy) (1,1)
    norm_num at h1 h2
    have h0 : 0 ≤ 2*kap b*s^2 := by positivity
    have h3 : |Qf .F (Wpow b s u) (Ppow b s u) (y,y) (1,1)| ≤ (C₁+4*N)*s^2 := by
      have : 0 ≤ C₁*s^2 := by positivity
      have : 0 ≤ N*s^2 := by positivity
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul]
    simp only [Real.norm_eq_abs]
    gcongr
  · intro u hu y hy e
    rw [HH_second hb hs5 hu (hsub hy) (hAdm y hy)]
    have h1 := (hQ u hu .H y (hsub hy) e).1
    have h2 : 2*kap b*s^2*‖e‖^2 ≤ 2*kap b*s^2*(e.1^2+e.2^2) := by
      gcongr
      exact Crystal.Branch.sq_norm_le e
    refine (h2.trans h1).trans (le_of_eq ?_)
    rw [Qf]; ring
  · intro u hu y hy
    refine second_norm_le (by positivity) fun v w => ?_
    rw [HH_second hb hs5 hu (hsub hy) (hAdm y hy)]
    have h := bilin_le (N := N*s^2) (a := H11 .H (Wpow b s u) (Ppow b s u) y)
      (m := H12 .H (Wpow b s u) (Ppow b s u) y) (d := H22 .H (Wpow b s u) (Ppow b s u) y)
      (fun e => ⟨le_trans (by positivity) (hQ u hu .H y (hsub hy) e).1,
        (hQ u hu .H y (hsub hy) e).2⟩) v w
    refine h.trans ?_
    have h3 : 0 ≤ C₁*s^2*‖v‖*‖w‖ := by positivity
    nlinarith

end Crystal.Pure
