-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.BranchesCalculus

/-!
# The two branches of box minimizers

For every small box and every large exponent both crystals have a branch of minimizers in the box,
with uniform bounds for the distance to the unit crystal, for the saving and for the curvature.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric
open Crystal.Branch (lin H2 H11 H12 H22 Qf kap Wpow Apow Ppow cb)
set_option maxSynthPendingDepth 3

variable {b s c u P : ℝ} {W A : ℝ → ℝ} {q : Branch.Cr} {z : ℝ × ℝ}

/-- In the box the enthalpies are twice continuously differentiable, with the known second
derivative. -/
theorem enthalpy_second (hb : 1 < b) (hs : 5 ≤ s) (h : Branch.Adm b s W A P) (q : Branch.Cr)
    (hz : z ∈ Branch.box b s) : ContDiffAt ℝ 2 (H2 q W P) z ∧
      fderiv ℝ (fderiv ℝ (H2 q W P)) z =
        (lin (H11 q W P z) (H12 q W P z)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (lin (H12 q W P z) (H22 q W P z)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have d := fun z hz => Branch.H2_C2 (z := z) hb hs h hz q
  obtain ⟨c11, c12, c22⟩ := Branch.hess_continuousOn hb hs h q
  exact ⟨partials_contDiffAt (Branch.isOpen_box b s) (fun z hz => (d z hz).1)
      (fun z hz => (d z hz).2.1) (fun z hz => (d z hz).2.2) c11 c12 c22 hz,
    (partials_fderiv (Branch.isOpen_box b s) (fun z hz => (d z hz).1)
      (fun z hz => (d z hz).2.1) (fun z hz => (d z hz).2.2) hz).2⟩

/-- The upper curvature constant. -/
def curv (b : ℝ) : ℝ := 4*(3*(4*b^2+6)+kap b)

theorem curv_pos (hb : 1 < b) : 0 < curv b := by
  have := Branch.kap_pos hb
  unfold curv
  positivity

/-- Lower and upper bounds for the second derivative of both enthalpies in the box. -/
theorem second_bounds (hb : 1 < b) : ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Branch.Adm b s W A P →
    ∀ q, ∀ z ∈ Branch.box b s, ContDiffAt ℝ 2 (H2 q W P) z ∧
      (∀ e : ℝ × ℝ, 2*kap b*s^2*‖e‖^2 ≤ fderiv ℝ (fderiv ℝ (H2 q W P)) z e e) ∧
      ‖fderiv ℝ (fderiv ℝ (H2 q W P)) z‖ ≤ curv b*s^2 := by
  obtain ⟨s₀, h5, h⟩ := Branch.hess_bounds hb
  refine ⟨s₀, h5, fun s hs W A P ha q z hz => ?_⟩
  obtain ⟨k0, k1⟩ := enthalpy_second hb (h5.trans hs) ha q hz
  have hk := Branch.kap_pos hb
  have hQ := h s hs W A P ha q z hz
  refine ⟨k0, fun e => ?_, ?_⟩
  · have h1 := (hQ e).1
    have h2 : 2*kap b*s^2*‖e‖^2 ≤ 2*kap b*s^2*(e.1^2+e.2^2) := by
      gcongr
      exact Branch.sq_norm_le e
    refine (h2.trans h1).trans (le_of_eq ?_)
    rw [k1]
    simp [Qf]
    ring
  · rw [k1]
    refine (norm_second_le _ _ _).trans ?_
    obtain ⟨l1, u1⟩ := hQ (1, 0)
    obtain ⟨l2, u2⟩ := hQ (0, 1)
    obtain ⟨l3, u3⟩ := hQ (1, 1)
    obtain ⟨l4, u4⟩ := hQ (1, -1)
    simp only [Qf] at l1 u1 l2 u2 l3 u3 l4 u4
    norm_num at l1 u1 l2 u2 l3 u3 l4 u4
    have h0 : 0 ≤ kap b*s^2 := by positivity
    have p1 : 0 ≤ H11 q W P z := by linarith
    have p2 : 0 ≤ H22 q W P z := by linarith
    have p3 : |H12 q W P z| ≤ (3*(4*b^2+6)+kap b)*s^2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_of_nonneg p1, abs_of_nonneg p2, curv]
    linarith

theorem env_eq (b s u : ℝ) : Apow b s u Branch.T0 = Pure.BB b s u := rfl

theorem adm_pow (hu : u ∈ Icc 0 (Pure.umax b s)) :
    Branch.Adm b s (Wpow b s u) (Apow b s u) (Ppow b s u) := .pow u hu.1 hu.2

/-- The bounds of a relaxed point are the bounds of a branch at one value of `u`. -/
theorem good_of_relaxed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {one : E}
    {H : ℝ → E → ℝ} {f : ℝ → E → ℝ} {zq : ℝ → E} {C : ℝ} (hb : 1 < b) (hs : 0 < s)
    (eq : ∀ u, EqOn (H u) (f u) (closedBall one (c/s)))
    (rel : ∀ u ∈ Icc 0 (Pure.umax b s), Branch.RelaxedAt (f u) one (c/s) (kap b*s^2)
      (C*Apow b s u Branch.T0/s) (C*Apow b s u Branch.T0^2) (zq u))
    (low : ∀ u ∈ Icc 0 (Pure.umax b s), ∀ y ∈ closedBall one (c/s), ∀ e,
      2*kap b*s^2*‖e‖^2 ≤ fderiv ℝ (fderiv ℝ (H u)) y e e)
    (up : ∀ u ∈ Icc 0 (Pure.umax b s), ∀ y ∈ closedBall one (c/s),
      ‖fderiv ℝ (fderiv ℝ (H u)) y‖ ≤ curv b*s^2) (hc : 0 < c) :
    Pure.Good b c (max C (curv b)) (2*kap b) s one H zq := by
  have hk := Branch.kap_pos hb
  have hk' : 0 < kap b*s^2 := by positivity
  have center : one ∈ closedBall one (c/s) := mem_closedBall_self (by positivity)
  have bb : ∀ u ∈ Icc 0 (Pure.umax b s), 0 ≤ Pure.BB b s u := fun u hu => (Pure.BB_pos hu.1).le
  refine ⟨fun u hu => (rel u hu).1, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, low,
    fun u hu y hy => (up u hu y hy).trans (by gcongr; exact le_max_right _ _)⟩
  · intro x hx
    change H u (zq u) ≤ H u x
    rw [eq u hx, eq u (ball_subset_closedBall (rel u hu).1)]
    exact (rel u hu).isMinOn hk'.le hx
  · have h1 := (rel u hu).2.1
    have h2 := bb u hu
    rw [env_eq] at h1
    refine h1.trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 := (rel u hu).2.2.1
    have h2 := bb u hu
    rw [env_eq] at h1
    rw [eq u center, eq u (ball_subset_closedBall (rel u hu).1)]
    have h3 : C*Pure.BB b s u^2 ≤ max C (curv b)*Pure.BB b s u^2 := by
      gcongr
      exact le_max_left _ _
    linarith

/-- For every small box both crystals have branches of box minimizers with uniform bounds. The
constants do not depend on the box. -/
theorem exists_good (hb : 1 < b) : ∃ c₁ > 0, c₁ ≤ 1/100 ∧ c₁ ≤ cb b/2 ∧ ∃ C m : ℝ, 0 < C ∧ 0 < m ∧
    ∀ c, 0 < c → c ≤ c₁ → ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∃ (zF : ℝ → ℝ) (zH : ℝ → Pure.R2),
      Pure.Good b c C m s 1 (Pure.HF b s) zF ∧ Pure.Good b c C m s 1 (Pure.HH b s) zH := by
  obtain ⟨c₁, hc₁, C, hC, hmain⟩ := Branch.box_minimizer hb
  obtain ⟨s₁, h5, hsec⟩ := second_bounds hb
  have hcb : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb
    positivity
  have hk := Branch.kap_pos hb
  refine ⟨min c₁ (min (1/100) (cb b/2)), by positivity,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    max C (curv b), 2*kap b, lt_max_of_lt_left hC, by positivity, fun c hc hc' => ?_⟩
  have c1 : c ≤ c₁ := hc'.trans (min_le_left _ _)
  have c2 : c ≤ 1/100 := hc'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c3 : c ≤ cb b/2 := hc'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s₂, -, hs₂⟩ := hmain c hc c1
  refine ⟨max s₁ s₂, h5.trans (le_max_left _ _), fun s hs => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs2 : s₂ ≤ s := (le_max_right _ _).trans hs
  have hs5 : 5 ≤ s := h5.trans hs1
  have hs0 : 0 < s := by linarith
  have hs3 : 3 < s := by linarith
  have small : c/s ≤ 1/100 := (div_le_self hc.le (by linarith)).trans c2
  have subH : closedBall (1:Pure.R2) (c/s) ⊆ Pure.Adm := fun y hy =>
    Pure.box_sub_Adm ((mem_closedBall_iff_norm.1 hy).trans small)
  have subF : closedBall (1:ℝ) (c/s) ⊆ Ioi 0 := fun y hy =>
    Pure.box_sub_pos ((mem_closedBall_iff_norm.1 hy).trans small)
  have inbox : closedBall ((1,1) : ℝ × ℝ) (c/s) ⊆ Branch.box b s :=
    Branch.closedBall_subset_box hb hs0 c3
  choose! zH hzH using fun (u : ℝ) (hu : u ∈ Icc 0 (Pure.umax b s)) =>
    (hs₂ s hs2 _ _ _ (adm_pow hu)).1
  choose! zF hzF using fun (u : ℝ) (hu : u ∈ Icc 0 (Pure.umax b s)) =>
    (hs₂ s hs2 _ _ _ (adm_pow hu)).2
  refine ⟨zF, zH, good_of_relaxed hb hs0 (f := fun u x => H2 .F (Wpow b s u) (Ppow b s u) (x, x))
    (fun u x hx => Pure.HF_eq hb hs3 (subF hx) u) (fun u hu => (hzF u hu).1) ?_ ?_ hc,
    good_of_relaxed hb hs0 (f := fun u => H2 .H (Wpow b s u) (Ppow b s u))
    (fun u x hx => Pure.HH_eq hb hs3 (subH hx) u) (fun u hu => (hzH u hu).1) ?_ ?_ hc⟩
  · intro u hu y hy e
    have e1 : Pure.HF b s u =ᶠ[𝓝 y] fun x => H2 .F (Wpow b s u) (Ppow b s u) (x, x) := by
      filter_upwards [isOpen_Ioi.mem_nhds (subF hy)] with x hx using Pure.HF_eq hb hs3 hx u
    obtain ⟨k0, k1, -⟩ := hsec s hs1 _ _ _ (adm_pow hu) .F _ (inbox (Branch.diag_mem hy))
    rw [e1.fderiv.fderiv_eq, fderiv_diag k0]
    refine le_trans (le_of_eq ?_) (k1 (e, e))
    rw [Prod.norm_def, max_self]
  · intro u hu y hy
    have e1 : Pure.HF b s u =ᶠ[𝓝 y] fun x => H2 .F (Wpow b s u) (Ppow b s u) (x, x) := by
      filter_upwards [isOpen_Ioi.mem_nhds (subF hy)] with x hx using Pure.HF_eq hb hs3 hx u
    obtain ⟨k0, -, k2⟩ := hsec s hs1 _ _ _ (adm_pow hu) .F _ (inbox (Branch.diag_mem hy))
    have hcu := curv_pos hb
    rw [e1.fderiv.fderiv_eq]
    refine Pure.second_norm_le (by positivity) fun v w => ?_
    rw [fderiv_diag k0]
    exact ContinuousLinearMap.le_of_opNorm₂_le_of_le _ k2 (norm_diag_le v) (norm_diag_le w)
  · intro u hu y hy e
    have e1 : Pure.HH b s u =ᶠ[𝓝 y] H2 .H (Wpow b s u) (Ppow b s u) := by
      filter_upwards [Pure.isOpen_Adm.mem_nhds (subH hy)] with x hx using Pure.HH_eq hb hs3 hx u
    rw [e1.fderiv.fderiv_eq]
    exact (hsec s hs1 _ _ _ (adm_pow hu) .H y (inbox hy)).2.1 e
  · intro u hu y hy
    have e1 : Pure.HH b s u =ᶠ[𝓝 y] H2 .H (Wpow b s u) (Ppow b s u) := by
      filter_upwards [Pure.isOpen_Adm.mem_nhds (subH hy)] with x hx using Pure.HH_eq hb hs3 hx u
    rw [e1.fderiv.fderiv_eq]
    exact (hsec s hs1 _ _ _ (adm_pow hu) .H y (inbox hy)).2.2

end Crystal.Main
