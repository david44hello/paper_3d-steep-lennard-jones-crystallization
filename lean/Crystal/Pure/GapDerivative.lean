-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Gap
public import Crystal.Pure.BranchSmooth

/-! The gap of the two branches increases in `u` with slope close to the power `TT^(-s)`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u M : ℝ}

/-- Along a branch the `u`-derivative of the enthalpy stays exponentially close to its value at
the unit crystal. -/
theorem Fam.enthU_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {one : E}
    {vol : E → ℝ} {S : ℝ → E → ℝ} {zq : ℝ → E} (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c)
    (hc' : c ≤ 1/100) (hs : 3 < s) (hM : 0 ≤ M)
    (h1 : ‖fderiv ℝ (enthU vol S s) one‖ ≤ M*s*TT^(-s))
    (h2 : ∀ y ∈ closedBall one (c/s), ‖fderiv ℝ (fderiv ℝ (enthU vol S s)) y‖ ≤ M*s^2)
    (hG : Good b c C₁ m s one (enth vol S b s) zq) (hu : u ∈ Icc 0 (umax b s)) :
    |enthU vol S s (zq u) - enthU vol S s one| ≤ M*(|C₁|+C₁^2)*(1+b)^2*3^(-s/2) := by
  have hs0 : 0 < s := by linarith
  have hA := hf.box_sub hc hc' hs
  have h3 := Crystal.Branch.tt_b (convex_closedBall one (c/s))
    (fun w hw => hf.two (hf.enthU_smooth hs) (hA hw)) h2 (hG.mem_box hu)
    (mem_closedBall_self (by positivity))
  set d := ‖zq u - one‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  set t := TT^(-s) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos TT_pos _
  have hB := BB_le hb hs0.le (hu.2.trans (umax_lt hb hs0).le)
  have hB0 := BB_pos (b := b) (s := s) hu.1
  have hsd : s*d ≤ |C₁| * ((1+b)*t) := by
    have h := hG.near u hu
    rw [le_div_iff₀ hs0] at h
    calc s*d = d*s := mul_comm _ _
      _ ≤ C₁*BB b s u := h
      _ ≤ |C₁| * BB b s u := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have h4 : |fderiv ℝ (enthU vol S s) one (zq u - one)| ≤ M*s*t*d :=
    ContinuousLinearMap.le_of_opNorm_le _ h1 _
  have h5 : M*s*t*d ≤ M*|C₁| * (1+b)*t^2 := by
    calc M*s*t*d = M*t*(s*d) := by ring
      _ ≤ M*t*(|C₁| * ((1+b)*t)) := by gcongr
      _ = _ := by ring
  have h6 : M*s^2*d^2 ≤ M*C₁^2*(1+b)^2*t^2 := by
    calc M*s^2*d^2 = M*(s*d)^2 := by ring
      _ ≤ M*(|C₁| * ((1+b)*t))^2 := by gcongr
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have h7 : t^2 ≤ 3^(-s/2) := by
    have h := TT_sq_le hs0.le
    rwa [show -(2*s) = -s + -s by ring, Real.rpow_add TT_pos, ← sq] at h
  have h8 : M*|C₁| * (1+b)*t^2 ≤ M*|C₁| * (1+b)^2*t^2 := by
    gcongr
    nlinarith
  have h9 : |enthU vol S s (zq u) - enthU vol S s one| ≤
      M*s^2*d^2 + |fderiv ℝ (enthU vol S s) one (zq u - one)| := by
    have := abs_add_le (enthU vol S s (zq u) - enthU vol S s one -
      fderiv ℝ (enthU vol S s) one (zq u - one)) (fderiv ℝ (enthU vol S s) one (zq u - one))
    rw [sub_add_cancel] at this
    linarith
  calc _ ≤ M*(|C₁|+C₁^2)*(1+b)^2*t^2 := by linarith
    _ ≤ _ := by gcongr

/-- At the unit crystals the `u`-derivatives differ by `TT^(-s)` and the tails. -/
theorem K_diff_one (hs : 3 < s) : KF s 1 - KH s 1 = TT^(-s) - tailF s 1 + tailH s 1 := by
  have h := S_diff_one hs
  rw [KF, KH, volF_one, volH_one]
  linear_combination -h

theorem sqrt3_half_eq (s : ℝ) : (3:ℝ)^(-s/2) = th^s*TT^(-s) := by rw [sqrt3_half, sqrt3_rpow]

/-- An exponentially small factor is below a given level once `s` is large. -/
theorem th_small {C ε : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (h : 17*C ≤ ε*s) : C*th^s ≤ ε := by
  have h1 := s_th hs.le
  refine le_of_mul_le_mul_right ?_ hs
  calc C*th^s*s = C*(s*th^s) := by ring
    _ ≤ C*17 := by gcongr
    _ ≤ ε*s := by linarith

/-- The gap of the two branches has derivative `K_F(z_F(u)) - K_H(z_H(u))`, which is `TT^(-s)` up
to an exponentially small relative error, and it increases at least half as fast. -/
theorem gap_derivative (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    (∀ u ∈ Icc 0 (umax b s), ∀ u' ∈ Icc 0 (umax b s),
      |KF s (zF u) - KH s (zH u') - TT^(-s)| ≤ C*3^(-s/2)) ∧
    (∀ u ∈ Icc 0 (umax b s),
      HasDerivWithinAt (fun v => HF b s v (zF v) - HH b s v (zH v))
        (KF s (zF u) - KH s (zH u)) (Icc 0 (umax b s)) u ∧
      |TT^s*(KF s (zF u) - KH s (zH u)) - 1| ≤ C*th^s) ∧
    ∀ u₁ ∈ Icc 0 (umax b s), ∀ u₂ ∈ Icc 0 (umax b s), u₁ ≤ u₂ →
      1/2*TT^(-s)*(u₂-u₁) ≤ (HF b s u₂ (zF u₂) - HH b s u₂ (zH u₂)) -
        (HF b s u₁ (zF u₁) - HH b s u₁ (zH u₁)) := by
  obtain ⟨M, s₁, hK⟩ := K_bounds hc hc' hin
  obtain ⟨_, C₂, s₂, hT⟩ := hin
  set D := |M| * (|C₁|+C₁^2)*(1+b)^2 with hD
  have hD0 : 0 ≤ D := by positivity
  set C := 2*|C₂| + 2*D + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, max (max s₁ s₂) (max 4 (34*C)), hC0, fun s hs zF zH hF hH => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs2 : s₂ ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hs4 : 4 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsC : 34*C ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hs3 : 3 < s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨k1, k2, k3, k4⟩ := hK s hs1
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have e3 : (3:ℝ)^(-s/2) ≤ TT^(-s) := by
    rw [sqrt3_half_eq]; exact mul_le_of_le_one_left pT.le (th_le_one hs0.le)
  have cF : ∀ u ∈ Icc 0 (umax b s), |KF s (zF u) - KF s 1| ≤ D*3^(-s/2) := fun u hu =>
    fam_F.enthU_close hb hc hc' hs3 (abs_nonneg M)
      (k1.trans (by gcongr; exact le_abs_self _))
      (fun y hy => ((k4 y hy).2.2).trans (by gcongr; exact le_abs_self _)) hF hu
  have cH : ∀ u ∈ Icc 0 (umax b s), |KH s (zH u) - KH s 1| ≤ D*3^(-s/2) := fun u hu =>
    fam_H.enthU_close hb hc hc' hs3 (abs_nonneg M)
      (k2.trans (by gcongr; exact le_abs_self _))
      (fun y hy => ((k3 y hy).2.2).trans (by gcongr; exact le_abs_self _)) hH hu
  have hcs : 0 ≤ c/s := by positivity
  have t1 : |tailF s 1| ≤ |C₂| * 3^(-s/2) :=
    (((hT s hs2 s (Or.inl rfl)).1 1 (mem_closedBall_self hcs)).2.1).trans
      (by gcongr; exact le_abs_self _)
  have t2 : |tailH s 1| ≤ |C₂| * 3^(-s/2) :=
    (((hT s hs2 s (Or.inl rfl)).2 1 (mem_closedBall_self hcs)).2.1).trans
      (by gcongr; exact le_abs_self _)
  have p3 : (0:ℝ) < 3^(-s/2) := by positivity
  have part1 : ∀ u ∈ Icc 0 (umax b s), ∀ u' ∈ Icc 0 (umax b s),
      |KF s (zF u) - KH s (zH u') - TT^(-s)| ≤ C*3^(-s/2) := fun u hu u' hu' => by
    have h1 := K_diff_one hs3
    have h2 := abs_le.1 (cF u hu)
    have h3 := abs_le.1 (cH u' hu')
    have h4 := abs_le.1 t1
    have h5 := abs_le.1 t2
    have h6 : C*3^(-s/2) = 2*(|C₂| * 3^(-s/2)) + 2*(D*3^(-s/2)) + 3^(-s/2) := by rw [hC]; ring
    rw [abs_le, h6]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  refine ⟨part1, fun u hu => ⟨?_, ?_⟩, fun u₁ h1 u₂ h2 h12 => ?_⟩
  · exact (fam_F.value_deriv hb hc hc' hs3 hm hF hu).sub (fam_H.value_deriv hb hc hc' hs3 hm hH hu)
  · have h1 := part1 u hu u hu
    have h2 : TT^s*TT^(-s) = 1 := by rw [← Real.rpow_add TT_pos]; simp
    have pT' : 0 < TT^s := Real.rpow_pos_of_pos TT_pos _
    have e : TT^s*(KF s (zF u) - KH s (zH u)) - 1 =
        TT^s*(KF s (zF u) - KH s (zH u) - TT^(-s)) := by linear_combination h2
    rw [e, abs_mul, abs_of_pos pT']
    calc _ ≤ TT^s*(C*3^(-s/2)) := by gcongr
      _ = C*th^s*(TT^s*TT^(-s)) := by rw [sqrt3_half_eq]; ring
      _ = _ := by rw [h2, mul_one]
  · have h3 := Crystal.Branch.envelope_gap (H₀ := HF b s 0) (K := KF s) (H₀' := HH b s 0)
      (K' := KH s) (Q := closedBall (1:ℝ) (c/s)) (Q' := closedBall (1:R2) (c/s))
      (z := zF) (z' := zH) (I := Icc 0 (umax b s))
      (fun v hv => ⟨hF.mem_box hv, by simpa only [← HF_affine] using hF.min v hv⟩)
      (fun v hv => ⟨hH.mem_box hv, by simpa only [← HH_affine] using hH.min v hv⟩) h1 h2
    simp only [← HF_affine, ← HH_affine] at h3
    have h4 := abs_le.1 (part1 u₂ h2 u₁ h1)
    have h5 : C*3^(-s/2) ≤ 1/2*TT^(-s) := by
      rw [sqrt3_half_eq, ← mul_assoc]
      gcongr
      exact th_small hC0.le hs0 (by linarith)
    refine le_trans ?_ h3
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [h4.1]) (sub_nonneg.2 h12)

end Crystal.Pure
