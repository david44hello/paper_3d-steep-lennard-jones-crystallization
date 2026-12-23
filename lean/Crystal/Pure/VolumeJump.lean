-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.AxialCrossing

/-! The relative jump of the volume at the transition, to leading order for large `s`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u : ℝ}

/-- The slope of the physical pressure in `u`, without its power of the contact length. -/
def slopeD (b s u : ℝ) : ℝ := √2*s*(2+√2^(-s)) + (b*s+3)*Pn b s u/((b-1)*s*u)

/-- The relative volume jump at a crossing, without any power of the contact length. -/
theorem jump_exact (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    {zF : ℝ → ℝ} {zH : ℝ → R2}
    (hF : Good b c C₁ m s 1 (HF b s) zF) (hH : Good b c C₁ m s 1 (HH b s) zH) {us : ℝ}
    (hus : us ∈ Ioc 0 (umax b s)) (h0 : HF b s us (zF us) = HH b s us (zH us)) :
    (volH (aa b s us • zH us) - volF (aa b s us*zF us))/volF (aa b s us*zF us) =
      volH (zH us)/volF (zF us) - 1 ∧
    volH (zH us)/volF (zF us) - 1 =
      (KF s (zF us) - KH s (zH us))/(slopeD b s us*volF (zF us)) := by
  have hs0 : 0 < s := by linarith
  have hus' : us ∈ Icc 0 (umax b s) := Ioc_subset_Icc_self hus
  have ha : 0 < aa b s us := aa_pos (by linarith) hus.1
  have hFA := fam_F.box_sub hc hc' hs (hF.mem_box hus')
  have v1 : volF (aa b s us*zF us) = (aa b s us)^3*volF (zF us) :=
    fam_F.vol_smul _ ha _ hFA
  have v2 : volH (aa b s us • zH us) = (aa b s us)^3*volH (zH us) :=
    fam_H.vol_smul _ ha _ (hH.adm hc hc' hs hus')
  have hv : 0 < volF (zF us) := fam_F.vol_pos _ hFA
  have hD : 0 < slopeD b s us := slope_pos hb hs0 hus
  have h1 := volume_jump hb hc hc' hs hm hF hH hus h0
  have ha3 : 0 < (aa b s us)^3 := pow_pos ha 3
  have e : (aa b s us)^(-(b*s)) = (aa b s us)^(-(b*s)-3)*(aa b s us)^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]; congr 1; push_cast; ring
  have hq : 0 < (aa b s us)^(-(b*s)-3) := Real.rpow_pos_of_pos ha _
  constructor
  · rw [v1, v2]; field_simp
  · have h2 : volF (zF us) - volH (zH us) =
        -((KF s (zF us) - KH s (zH us))/slopeD b s us) := by
      refine mul_left_cancel₀ ha3.ne' ?_
      rw [mul_sub, ← v1, ← v2, h1, (pp_deriv hb hs0 hus.1).deriv, e]
      change _/(-(aa b s us)^(-(b*s)-3)*slopeD b s us) = _
      field_simp
    have h3 : volH (zH us) = volF (zF us) + (KF s (zF us) - KH s (zH us))/slopeD b s us := by
      linarith
    rw [h3]; field_simp; ring

section Limits
variable {us : ℝ → ℝ}

/-- The slope of the pressure times `u/s` has a finite positive limit along the crossing. -/
theorem slope_tendsto (hb : 1 < b) (hpos : ∀ᶠ s in atTop, 0 < us s)
    (hx : Tendsto (fun s => us s*TT^((b-1)*s)) atTop (𝓝 1)) :
    Tendsto (fun s => slopeD b s (us s)*us s/s) atTop (𝓝 (2*√2*b^2/(b-1))) := by
  have hb1 : b - 1 ≠ 0 := by linarith
  have h1 := base_tendsto one_lt_sqrt_two (k := 1) (by norm_num)
  have h2 := u_tendsto hb hx
  have h3 := ((h1.const_add 2).const_mul √2).mul h2
  have h4 := ((exponent_tendsto hb).mul (Pn_asymp hb hx)).mul_const (2*√2*b)
  have h5 := h3.add h4
  rw [mul_zero, zero_add, mul_one, show b/(b-1)*(2*√2*b) = 2*√2*b^2/(b-1) by ring] at h5
  refine h5.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with s hu hs
  have h20 : √2 ≠ 0 := by positivity
  have hb0 : b ≠ 0 := by linarith
  rw [slopeD, one_mul]
  field_simp

/-- In the slope of the pressure the second term dominates the first one along the crossing. -/
theorem slope_dominance (hb : 1 < b) (hpos : ∀ᶠ s in atTop, 0 < us s)
    (hx : Tendsto (fun s => us s*TT^((b-1)*s)) atTop (𝓝 1)) :
    Tendsto (fun s => ((b*s+3)*Pn b s (us s)/((b-1)*s*us s))/(√2*s*(2+√2^(-s)))) atTop atTop := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have h1 := base_tendsto one_lt_sqrt_two (k := 1) (by norm_num)
  have h2 : Tendsto us atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨u_tendsto hb hx, hpos⟩
  have h3 := ((exponent_tendsto hb).mul (Pn_asymp hb hx)).mul
    ((tendsto_const_nhds (x := 2*b)).div (h1.const_add 2) (by norm_num))
  have h4 := h3.pos_mul_atTop (by positivity) h2.inv_tendsto_nhdsGT_zero
  refine h4.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with s hu hs
  have h20 : √2 ≠ 0 := by positivity
  have h5 := sqrt_two_rpow_pos (-s)
  have h6 : 2 + √2^(-s) ≠ 0 := by linarith
  have h7 : b - 1 ≠ 0 := hb1.ne'
  simp only [Pi.inv_apply, Pi.div_apply, one_mul]
  field_simp

end Limits

/-- At the transition the relative excess of the HCP volume over the FCC volume is asymptotic to
`(b-1)/(2b²s) TT^(-bs)`; in the slope of the pressure the term with `1/u` dominates there. -/
theorem jump (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c) {C₁ : ℝ}
    {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → R2} {us : ℝ → ℝ}
    (hG : ∀ᶠ s in atTop, Good b c C₁ m s 1 (HF b s) (zF s) ∧ Good b c C₁ m s 1 (HH b s) (zH s))
    (hus : ∀ᶠ s in atTop, us s ∈ Icc 0 (umax b s) ∧
      HF b s (us s) (zF s (us s)) = HH b s (us s) (zH s (us s))) :
    Tendsto (fun s => ((volH (aa b s (us s) • zH s (us s)) - volF (aa b s (us s)*zF s (us s)))/
        volF (aa b s (us s)*zF s (us s)))/((b-1)/(2*b^2*s)*TT^(-(b*s)))) atTop (𝓝 1) ∧
    Tendsto (fun s => (volH (zH s (us s))/volF (zF s (us s)) - 1)/
        ((b-1)/(2*b^2*s)*TT^(-(b*s)))) atTop (𝓝 1) ∧
    Tendsto (fun s => ((b*s+3)*Pn b s (us s)/((b-1)*s*us s))/(√2*s*(2+√2^(-s)))) atTop atTop := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have h20 : √2 ≠ 0 := by positivity
  obtain ⟨p1, x1⟩ := crossing_tendsto hb hc hc' hm hin hG hus
  have p2 : ∀ᶠ s in atTop, 0 < us s := p1.mono fun _ h => h.1
  obtain ⟨C, s₁, _, h1⟩ := gap_derivative hb hc hc' hm hin C₁
  have L1 : Tendsto (fun s => TT^s*(KF s (zF s (us s)) - KH s (zH s (us s)))) atTop (𝓝 1) := by
    have h5 : Tendsto (fun s : ℝ => C*th^s) atTop (𝓝 0) := by simpa using th_tendsto.const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ h5)
    filter_upwards [hG, hus, eventually_ge_atTop s₁] with s hg hu hs
    exact ((h1 s hs (zF s) (zH s) hg.1 hg.2).2.1 _ hu.1).2
  have L2 : Tendsto (fun s => zF s (us s)) atTop (𝓝 1) := by
    have h5 : Tendsto (fun s : ℝ => c/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ h5)
    filter_upwards [hG, hus] with s hg hu
    exact mem_closedBall_iff_norm.1 (hg.1.mem_box hu.1)
  have L3 : Tendsto (fun s => volF (zF s (us s))) atTop (𝓝 (1/√2)) := by
    rw [← volF_one]
    exact (hasDerivAt_volF 1).continuousAt.tendsto.comp L2
  have L4 := slope_tendsto hb p2 x1
  have hlim : (2*√2*b^2/(b-1)) ≠ 0 := by positivity
  have L5 := (((L1.mul x1).div L4 hlim).div L3 (by positivity)).mul_const (2*b^2/(b-1))
  have e : 1*1/(2*√2*b^2/(b-1))/(1/√2)*(2*b^2/(b-1)) = 1 := by field_simp
  rw [e] at L5
  have main : Tendsto (fun s => (volH (zH s (us s))/volF (zF s (us s)) - 1)/
      ((b-1)/(2*b^2*s)*TT^(-(b*s)))) atTop (𝓝 1) := by
    refine L5.congr' ?_
    filter_upwards [hG, hus, p1, eventually_gt_atTop 3] with s hg hu hp hs
    have hs0 : 0 < s := by linarith
    rw [(jump_exact hb hc hc' hs hm hg.1 hg.2 (Ioo_subset_Ioc_self hp) hu.2).2]
    have hD : 0 < slopeD b s (us s) := slope_pos hb hs0 (Ioo_subset_Ioc_self hp)
    have hv : 0 < volF (zF s (us s)) :=
      fam_F.vol_pos _ (fam_F.box_sub hc hc' hs (hg.1.mem_box hu.1))
    have hT : TT^s*TT^((b-1)*s)*TT^(-(b*s)) = 1 := by
      rw [← Real.rpow_add TT_pos, ← Real.rpow_add TT_pos]
      rw [show s + (b-1)*s + -(b*s) = 0 by ring, Real.rpow_zero]
    have pT : 0 < TT^(-(b*s)) := Real.rpow_pos_of_pos TT_pos _
    have hu0 := hp.1
    set K := KF s (zF s (us s)) - KH s (zH s (us s))
    have e2 : TT^s*K*(us s*TT^((b-1)*s)) = K*us s/TT^(-(b*s)) := by
      rw [eq_div_iff pT.ne']
      linear_combination K*us s*hT
    simp only [Pi.div_apply]
    rw [e2]
    field_simp
  refine ⟨main.congr' ?_, main, slope_dominance hb p2 x1⟩
  filter_upwards [hG, hus, p1, eventually_gt_atTop 3] with s hg hu hp hs
  rw [(jump_exact hb hc hc' hs hm hg.1 hg.2 (Ioo_subset_Ioc_self hp) hu.2).1]

end Crystal.Pure
