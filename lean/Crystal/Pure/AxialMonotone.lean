-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Shape
public import Crystal.Pure.PhysicalBranches

/-! The derivative of the HCP branch in `u` to leading order, and the monotonicity of its axial
ratio in the pressure. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u : ℝ}

/-- Along the HCP branch the gradient of the `u`-derivative of the enthalpy is a multiple of `axG`
of order `s TT^(-s)`, up to order `TT^(-s)`. -/
theorem mixed_gradient (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ m : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      ∀ u ∈ Icc 0 (umax b s),
        ‖fderiv ℝ (KH s) (zH u) -
          (s*(b^2*TT^(-s) - b*TT^(-(b*s)))/(b^2-u)) • axG‖ ≤ C*TT^(-s) := by
  obtain ⟨C, s₁, hC, h1⟩ := forces hb hc hin
  obtain ⟨C', s₂, hC', h2⟩ := hess_HH_KH hb hc hc' hin (|C₁| *(1+b))
  obtain ⟨C'', s₃, hC'', h3⟩ := shape_H hb hc hc' hin C₁ m
  refine ⟨C'*(|C₁| *(1+b)) + 17*C + 24*C''*(1+b), max (max s₁ s₂) (max s₃ 1), by positivity,
    fun s hs zH hG u hu => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hB := BB_pos (b := b) (s := s) hu.1
  have hB' := BB_le hb hs0.le (hu.2.trans (umax_lt hb hs0).le)
  have hn := hG.near u hu
  have hr : 0 ≤ C₁*BB b s u/s := (norm_nonneg _).trans hn
  have hgap := curvature_gap hb hs0 hu.2
  have hne : b^2-u ≠ 0 := by linarith [hgap.1, hgap.2]
  have hN : ∀ w ∈ closedBall (1:R2) (C₁*BB b s u/s),
      Nr (KH s) w ((-(3*s^2)) • ellQ 1 1) (C'*s) := fun w hw =>
    (h2 s hs2 w (zone_le hb hs0 hu (mem_closedBall_iff_norm.1 hw))).2
  have t1 := Crystal.Branch.tt_a (convex_closedBall _ _) (fun w hw => (hN w hw).1) _
    (fun w hw => (hN w hw).2) (mem_closedBall_iff_norm.2 hn) (mem_closedBall_self hr)
  have t2 := (h1 s hs1).2
  have t3 := h3 s hs3 zH hG u hu
  set k := YY b s u/(6*s*(b^2-u)) with hk
  set w := zH u - 1 - k • ((1,-3) : R2) with hw
  have hzw : zH u - 1 = w + k • ((1,-3) : R2) := by rw [hw]; abel
  have hsn : s*‖zH u - 1‖ ≤ |C₁| *((1+b)*TT^(-s)) := by
    rw [le_div_iff₀ hs0] at hn
    calc s*‖zH u - 1‖ = ‖zH u - 1‖*s := mul_comm _ _
      _ ≤ C₁*BB b s u := hn
      _ ≤ |C₁| *BB b s u := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have hQ : ‖(3*s^2) • ellQ 1 1 w‖ ≤ 24*C''*((1+b)*TT^(-s)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖ellQ 1 1 w‖ ≤ 8*(C''*BB b s u/s^2) :=
      (ContinuousLinearMap.le_of_opNorm_le _
        (norm_ellQ_le (by norm_num) (by norm_num)) w).trans (by gcongr)
    calc 3*s^2*‖ellQ 1 1 w‖ ≤ 3*s^2*(8*(C''*BB b s u/s^2)) := by gcongr
      _ = 24*C''*BB b s u := by field_simp; ring
      _ ≤ _ := by gcongr
  have e : fderiv ℝ (KH s) (zH u) - (s*(b^2*TT^(-s) - b*TT^(-(b*s)))/(b^2-u)) • axG =
      ((fderiv ℝ (KH s) (zH u) - fderiv ℝ (KH s) 1 - ((-(3*s^2)) • ellQ 1 1) (zH u - 1)) +
        (fderiv ℝ (KH s) 1 - (s*TT^(-s)) • axG)) - (3*s^2) • ellQ 1 1 w := by
    have e1 : ((-(3*s^2)) • ellQ 1 1) (zH u - 1) =
        -((3*s^2) • ellQ 1 1 w) + (s*YY b s u/(b^2-u)) • axG := by
      rw [smul_apply, hzw, map_add, ellQ_dir, smul_add, smul_smul, neg_smul]
      congr 2
      rw [hk]; field_simp; ring
    have e2 : s*(b^2*TT^(-s) - b*TT^(-(b*s)))/(b^2-u) = s*TT^(-s) + s*YY b s u/(b^2-u) := by
      rw [YY]; field_simp; ring
    rw [e1, e2, add_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) hQ).trans
    ?_)
  have h5 : s*(3:ℝ)^(-s/2) ≤ 17*TT^(-s) := by
    rw [sqrt3_half_eq]
    calc s*(th^s*TT^(-s)) = s*th^s*TT^(-s) := by ring
      _ ≤ _ := by gcongr; exact s_th hs0.le
  calc C'*s*‖zH u - 1‖ + C*(s*3^(-s/2)) + 24*C''*((1+b)*TT^(-s))
      = C'*(s*‖zH u - 1‖) + C*(s*3^(-s/2)) + 24*C''*((1+b)*TT^(-s)) := by ring
    _ ≤ C'*(|C₁| *((1+b)*TT^(-s))) + C*(17*TT^(-s)) + 24*C''*((1+b)*TT^(-s)) := by gcongr
    _ = _ := by ring

/-- The numerator of the leading derivative of the HCP branch is of order `TT^(-s)`. -/
theorem numer_bounds (hb : 1 < b) (hs : 0 ≤ s) :
    (b^2-b)*TT^(-s) ≤ b^2*TT^(-s) - b*TT^(-(b*s)) ∧
      b^2*TT^(-s) - b*TT^(-(b*s)) ≤ b^2*TT^(-s) := by
  have h1 : TT^(-(b*s)) ≤ TT^(-s) :=
    Real.rpow_le_rpow_of_exponent_le one_lt_TT.le (by nlinarith)
  have h2 : 0 < TT^(-(b*s)) := Real.rpow_pos_of_pos TT_pos _
  constructor <;> nlinarith

/-- The HCP branch moves in the direction `(1,-3)` as `u` grows: its first spacing increases and
its second one decreases. -/
theorem dzH (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      ∀ u ∈ Icc 0 (umax b s), ∃ z' : R2, HasDerivWithinAt zH z' (Icc 0 (umax b s)) u ∧
        0 < z'.1 ∧ z'.2 < 0 ∧
        ‖z' - ((b^2*TT^(-s) - b*TT^(-(b*s)))/(6*s*(b^2-u)^2)) • ((1,-3) : R2)‖ ≤
          C*TT^(-s)/s^2 := by
  obtain ⟨E, s₁, hE, h1⟩ := mixed_gradient hb hc hc' hin C₁ m
  obtain ⟨C', s₂, hC', h2⟩ := hess_HH_KH hb hc hc' hin (|C₁| *(1+b))
  have hb0 : 0 < b := by linarith
  have hbb : 0 < b^2-b := by nlinarith
  set E2 := E + 2*b^2/(b^2-b) with hE2
  have hE20 : 0 < E2 := by positivity
  set C := (C'*(E2/m) + E)/(3*(b^2-b)) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, max (max s₁ s₂) (max 4 (6*b^4*C/(b^2-b) + 1)), hC0, fun s hs zH hG u hu => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs4, hs5⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hgap := curvature_gap hb hs0 hu.2
  have hg0 : 0 < b^2-u := by linarith [hgap.1, hgap.2]
  have hg1 : b^2-u ≤ b^2 := by linarith [hu.1]
  have hg2 : b^2-b ≤ b^2-u := hgap.1
  obtain ⟨n1, n2⟩ := numer_bounds hb hs0.le
  set n := b^2*TT^(-s) - b*TT^(-(b*s)) with hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) n1
  have hK := h1 s hs1 zH hG u hu
  obtain ⟨z', hd, heq, _⟩ := branch_deriv_H hb hc hc' (by linarith : 3 < s) hm hG hu
  have hKn : ‖fderiv ℝ (KH s) (zH u)‖ ≤ E2*(s*TT^(-s)) := by
    have h3 : ‖(s*n/(b^2-u)) • axG‖ ≤ 2*b^2/(b^2-b)*(s*TT^(-s)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc s*n/(b^2-u)*‖axG‖ ≤ s*(b^2*TT^(-s))/(b^2-b)*2 := by
            gcongr
            exact norm_axG_le
        _ = _ := by ring
    have h4 := norm_add_le (fderiv ℝ (KH s) (zH u) - (s*n/(b^2-u)) • axG) ((s*n/(b^2-u)) • axG)
    rw [sub_add_cancel] at h4
    refine h4.trans ((add_le_add hK h3).trans ?_)
    rw [hE2, add_mul]
    gcongr
    exact le_mul_of_one_le_left pT.le (by linarith)
  have hz' : ‖z'‖ ≤ E2/m*(TT^(-s)/s) := by
    have h3 := hG.low u hu _ (hG.mem_box hu) z'
    rw [heq] at h3
    have h4 : (-fderiv ℝ (KH s) (zH u)) z' ≤ E2*(s*TT^(-s))*‖z'‖ :=
      (Real.le_norm_self _).trans (ContinuousLinearMap.le_of_opNorm_le _
        (by rw [norm_neg]; exact hKn) _)
    have h5 : m*s^2*‖z'‖ ≤ E2*(s*TT^(-s)) := by
      rcases (norm_nonneg z').eq_or_lt with h | h
      · rw [← h, mul_zero]; positivity
      · refine le_of_mul_le_mul_right ?_ h
        calc _ = m*s^2*‖z'‖^2 := by ring
          _ ≤ _ := h3.trans h4
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hs0
    linarith [show ‖z'‖*(m*s)*s = m*s^2*‖z'‖ by ring,
      show E2*TT^(-s)*s = E2*(s*TT^(-s)) by ring]
  have hH := ((h2 s hs2 (zH u) (zone_le hb hs0 hu (hG.near u hu))).1 u hu).2
  have hD : 0 < 3*s^2*(b^2-u) := by positivity
  have h6 : ‖(3*s^2*(b^2-u)) • ellQ 1 1 z' + (s*n/(b^2-u)) • axG‖ ≤
      (C'*(E2/m) + E)*TT^(-s) := by
    have e : (3*s^2*(b^2-u)) • ellQ 1 1 z' + (s*n/(b^2-u)) • axG =
        -((fderiv ℝ (fderiv ℝ (HH b s u)) (zH u) - (3*s^2*(b^2-u)) • ellQ 1 1) z') -
          (fderiv ℝ (KH s) (zH u) - (s*n/(b^2-u)) • axG) := by
      rw [sub_apply, smul_apply, heq]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ hH z') hK).trans ?_
    calc C'*s*‖z'‖ + E*TT^(-s) ≤ C'*s*(E2/m*(TT^(-s)/s)) + E*TT^(-s) := by gcongr
      _ = _ := by field_simp
  have h7 := solve_axG hD h6
  rw [show s*n/(b^2-u)/(2*(3*s^2*(b^2-u))) = n/(6*s*(b^2-u)^2) by field_simp; ring] at h7
  have h8 : ‖z' - (n/(6*s*(b^2-u)^2)) • ((1,-3) : R2)‖ ≤ C*TT^(-s)/s^2 := by
    refine h7.trans ?_
    calc (C'*(E2/m) + E)*TT^(-s)/(3*s^2*(b^2-u))
        ≤ (C'*(E2/m) + E)*TT^(-s)/(3*s^2*(b^2-b)) := by gcongr
      _ = _ := by rw [hC]; field_simp
  have key : C*TT^(-s)/s^2 < n/(6*s*(b^2-u)^2) := by
    have h9 : (b^2-b)*TT^(-s)/(6*s*b^4) ≤ n/(6*s*(b^2-u)^2) := by
      have h10 : (b^2-u)^2 ≤ b^4 := by
        calc (b^2-u)^2 ≤ (b^2)^2 := pow_le_pow_left₀ hg0.le hg1 2
          _ = b^4 := by ring
      gcongr
    refine lt_of_lt_of_le ?_ h9
    have h11 : 6*b^4*C < s*(b^2-b) := by
      have : 6*b^4*C/(b^2-b) < s := by linarith
      rwa [div_lt_iff₀ hbb] at this
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h12 := mul_lt_mul_of_pos_right h11 (by positivity : 0 < TT^(-s)*s)
    calc C*TT^(-s)*(6*s*b^4) = 6*b^4*C*(TT^(-s)*s) := by ring
      _ < s*(b^2-b)*(TT^(-s)*s) := h12
      _ = _ := by ring
  have h13 := abs_le.1 ((abs_fst_le _).trans h8)
  have h14 := abs_le.1 ((abs_snd_le _).trans h8)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    at h13 h14
  exact ⟨z', hd, by linarith [h13.1], by linarith [h14.2], h8⟩

/-- Along the HCP branch the quotient of the two spacings is strictly decreasing in `u`. -/
theorem ratio_anti (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      StrictAntiOn (fun u => (zH u).2/(zH u).1) (Icc 0 (umax b s)) := by
  obtain ⟨C, s₁, _, h1⟩ := dzH hb hc hc' hm hin C₁
  refine ⟨max s₁ 4, fun s hs zH hG => ?_⟩
  obtain ⟨hs1, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs3 : 3 < s := by linarith
  have hA : ∀ u ∈ Icc 0 (umax b s), zH u ∈ Adm := fun u hu => hG.adm hc hc' hs3 hu
  have hcont := branch_continuous_H hb hc hc' hs3 hm hG
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuous_snd.comp_continuousOn hcont).div (continuous_fst.comp_continuousOn hcont)
      fun u hu => (hA u hu).1.ne') fun u hu => ?_
  rw [interior_Icc] at hu
  have hu' := Ioo_subset_Icc_self hu
  obtain ⟨z', hd, p1, p2, _⟩ := h1 s hs1 zH hG u hu'
  have hd' := hd.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have d1 : HasDerivAt (fun v => (zH v).1) z'.1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hd'
  have d2 : HasDerivAt (fun v => (zH v).2) z'.2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hd'
  have ha := hA u hu'
  rw [(d2.fun_div d1 ha.1.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos ha.1 2)
  nlinarith [mul_neg_of_neg_of_pos p2 ha.1, mul_pos p1 ha.2.1]

/-- The axial ratio of the physical HCP branch increases strictly with the pressure, on the whole
half line of pressures. -/
theorem axial_monotone (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      StrictMonoOn (fun p => axr (aa b s (UU b s p) • zH (UU b s p))) (Ici 0) := by
  obtain ⟨s₁, h1⟩ := ratio_anti hb hc hc' hm hin C₁
  refine ⟨max s₁ 4, fun s hs zH hG p hp q hq hpq => ?_⟩
  obtain ⟨hs1, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hs3 : 3 < s := by linarith
  have mp := UU_mem_Icc hb hs0 hp
  have mq := UU_mem_Icc hb hs0 hq
  change axr _ < axr _
  rw [axr_smul (aa_UU_pos hb hs0 hp), axr_smul (aa_UU_pos hb hs0 hq),
    axr_lt_iff (hG.adm hc hc' hs3 mp) (hG.adm hc hc' hs3 mq)]
  exact h1 s hs1 zH hG mq mp (UU_anti hb hs0 hp hq hpq)

end Crystal.Pure
