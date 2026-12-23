-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.AxialMonotone

/-! There is exactly one pressure at which the HCP branch has the ideal axial ratio. It lies below
the transition pressure, and the quotient of the two pressures tends to `b^(-b/(b-1))`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u : ℝ}

/-- Where the two spacings of the HCP branch agree, `u` is `bλ` up to a relative error of order
`1/s`. -/
theorem equal_spacing (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ m : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      ∀ u ∈ Icc 0 (umax b s), (zH u).2 = (zH u).1 → |u/lam b s - b| ≤ C/s := by
  obtain ⟨C, s₁, hC, h1⟩ := shape_H hb hc hc' hin C₁ m
  have hb0 : 0 < b := by linarith
  have hbb : 0 < b^2-b := by nlinarith
  set K := 3*C*b^2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2*K*(b+1), max s₁ (max 1 (2*K)), by positivity, fun s hs zH hG u hu he => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hl := lam_pos b s
  have hB := BB_pos (b := b) (s := s) hu.1
  have hgap := curvature_gap hb hs0 hu.2
  have hg0 : 0 < b^2-u := by linarith [hgap.1, hgap.2]
  have hg1 : b^2-u ≤ b^2 := by linarith [hu.1]
  have h2 := h1 s hs1 zH hG u hu
  have h3 := abs_le.1 ((abs_fst_le _).trans h2)
  have h4 := abs_le.1 ((abs_snd_le _).trans h2)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_one, Prod.snd_one, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one] at h3 h4
  have h5 : |YY b s u/(6*s*(b^2-u))| ≤ C*BB b s u/s^2/2 := by
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h6 : |YY b s u| ≤ K/s*BB b s u := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 6*s*(b^2-u)), div_le_iff₀ (by positivity)] at h5
    refine h5.trans ?_
    calc C*BB b s u/s^2/2*(6*s*(b^2-u)) ≤ C*BB b s u/s^2/2*(6*s*b^2) := by gcongr
      _ = _ := by rw [hK]; field_simp; ring
  have h7 : |u - b*lam b s| ≤ K/s*(u + lam b s) := by
    rw [YY_eq_lam, BB_eq_lam, abs_mul, abs_of_pos pT] at h6
    refine le_of_mul_le_mul_left ?_ pT
    linarith
  have hKs : K/s ≤ 1/2 := by rw [div_le_iff₀ hs0]; linarith
  have h8 : u + lam b s ≤ 2*(b+1)*lam b s := by
    have h9 : K/s*(u + lam b s) ≤ 1/2*(u + lam b s) :=
      mul_le_mul_of_nonneg_right hKs (by linarith [hu.1])
    linarith [(abs_le.1 h7).2]
  have e : u/lam b s - b = (u - b*lam b s)/lam b s := by field_simp
  rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  calc _ ≤ K/s*(u + lam b s) := h7
    _ ≤ K/s*(2*(b+1)*lam b s) := by gcongr
    _ = _ := by ring

/-- For large `s` the HCP branch has the ideal axial ratio at exactly one pressure. That pressure is
positive and below the transition pressure. The axial ratio is below the ideal one at lower and
above it at higher pressures. -/
theorem axial_crossing (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    ∀ us ∈ Icc 0 (umax b s), HF b s us (zF us) = HH b s us (zH us) →
    ∃ uax ∈ Ioo us (umax b s), |uax/lam b s - b| ≤ C/s ∧
      (∀ u ∈ Icc 0 (umax b s), (zH u).2 = (zH u).1 ↔ u = uax) ∧
      0 < pp b s uax ∧ pp b s uax < pp b s us ∧
      ∀ p ≥ 0, (axr (aa b s (UU b s p) • zH (UU b s p)) = TT ↔ p = pp b s uax) ∧
        (axr (aa b s (UU b s p) • zH (UU b s p)) < TT ↔ p < pp b s uax) ∧
        (TT < axr (aa b s (UU b s p) • zH (UU b s p)) ↔ pp b s uax < p) := by
  obtain ⟨C, s₁, hC, h1⟩ := equal_spacing hb hc hc' hin C₁ m
  obtain ⟨C', s₂, _, h2⟩ := shape hb hc hc' hm hin C₁
  obtain ⟨s₃, h3⟩ := ratio_anti hb hc hc' hm hin C₁
  refine ⟨C, max (max s₁ s₂) (max s₃ 4), hC, fun s hs zF zH hF hH us hus he => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hs5 : 3 < s := by linarith
  obtain ⟨_, o1, _, o2⟩ := h2 s hs2 zF zH hF hH
  obtain ⟨hus0, _, o3, _⟩ := o2 us hus he
  have hA : ∀ u ∈ Icc 0 (umax b s), zH u ∈ Adm := fun u hu => hH.adm hc hc' hs5 hu
  have hanti := h3 s hs3 zH hH
  have hum : umax b s ∈ Icc 0 (umax b s) := ⟨(umax_pos hb hs0.le).le, le_rfl⟩
  have hcont := branch_continuous_H hb hc hc' hs5 hm hH
  have hsub : Icc us (umax b s) ⊆ Icc 0 (umax b s) := Icc_subset_Icc hus.1 le_rfl
  have hc1 : ContinuousOn (fun u => (zH u).1 - (zH u).2) (Icc us (umax b s)) :=
    ((continuous_fst.comp_continuousOn hcont).sub (continuous_snd.comp_continuousOn hcont)).mono
      hsub
  obtain ⟨uax, hax, h0⟩ := intermediate_value_Icc hus.2 hc1
    (show (0:ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have h0' : (zH uax).2 = (zH uax).1 := by
    have : (zH uax).1 - (zH uax).2 = 0 := h0
    linarith
  have hax' := hsub hax
  have l1 : us < uax := lt_of_le_of_ne hax.1 fun h => by rw [← h] at h0'; linarith
  have l2 : uax < umax b s := lt_of_le_of_ne hax.2 fun h => by rw [h] at h0'; linarith
  have hr1 : (zH uax).2/(zH uax).1 = 1 := by rw [h0', div_self (hA _ hax').1.ne']
  have k1 : ∀ u ∈ Icc 0 (umax b s), ((zH u).2 = (zH u).1 ↔ u = uax) := fun u hu => by
    rw [← hanti.injOn.eq_iff hu hax']
    simp only [hr1]
    rw [div_eq_one_iff_eq (hA u hu).1.ne']
  have k2 : ∀ u ∈ Icc 0 (umax b s), ((zH u).2 < (zH u).1 ↔ uax < u) := fun u hu => by
    rw [← hanti.lt_iff_gt hu hax']
    simp only [hr1]
    rw [div_lt_one (hA u hu).1]
  have k3 : ∀ u ∈ Icc 0 (umax b s), ((zH u).1 < (zH u).2 ↔ u < uax) := fun u hu => by
    rw [← hanti.lt_iff_gt hax' hu]
    simp only [hr1]
    rw [one_lt_div (hA u hu).1]
  have m1 : us ∈ Ioc 0 (umax b s) := ⟨hus0, hus.2⟩
  have m2 : uax ∈ Ioc 0 (umax b s) := ⟨hus0.trans l1, hax.2⟩
  have m3 : umax b s ∈ Ioc 0 (umax b s) := ⟨umax_pos hb hs0.le, le_rfl⟩
  refine ⟨uax, ⟨l1, l2⟩, h1 s hs1 zH hH uax hax' h0', k1, ?_, pp_anti hb hs0 m1 m2 l1,
    fun p hp => ?_⟩
  · rw [← pp_umax b s]; exact pp_anti hb hs0 m2 m3 l2
  · have hu := UU_mem_Icc hb hs0 hp
    obtain ⟨r1, r2, r3⟩ := axr_order (hA _ hu)
    rw [axr_smul (aa_UU_pos hb hs0 hp)]
    refine ⟨?_, ?_, ?_⟩
    · rw [r3, k1 _ hu]
      exact ⟨fun h => by rw [← h, pp_UU hb hs0 hp], fun h => by rw [h, UU_pp hb hs0 m2]⟩
    · rw [r1, k2 _ hu, lt_UU_iff hb hs0 hp m2]
    · rw [r2, k3 _ hu, UU_lt_iff hb hs0 hp m2]

/-! ### Limits for `s → ∞` -/

/-- A family with `u/λ → ξ` in the form used for the pressure. -/
theorem lam_form (b s u : ℝ) : u*TT^((b-1)*s) = u/lam b s := by
  rw [lam, Real.rpow_neg TT_pos.le, div_inv_eq_mul]

theorem crossing_tendsto (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (hin : IN2 b c) {C₁ : ℝ} {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → R2} {us : ℝ → ℝ}
    (hG : ∀ᶠ s in atTop, Good b c C₁ m s 1 (HF b s) (zF s) ∧ Good b c C₁ m s 1 (HH b s) (zH s))
    (hus : ∀ᶠ s in atTop, us s ∈ Icc 0 (umax b s) ∧
      HF b s (us s) (zF s (us s)) = HH b s (us s) (zH s (us s))) :
    (∀ᶠ s in atTop, us s ∈ Ioo 0 (umax b s)) ∧
      Tendsto (fun s => us s*TT^((b-1)*s)) atTop (𝓝 1) := by
  obtain ⟨C, s₁, _, h1⟩ := crossing hb hc hc' hm hin C₁
  have key : ∀ᶠ s in atTop, us s ∈ Ioo 0 (umax b s) ∧ |us s*TT^((b-1)*s) - 1| ≤ C*th^s := by
    filter_upwards [hG, hus, eventually_ge_atTop s₁] with s hg hu hs
    obtain ⟨u', hu', h2, h3⟩ := h1 s hs (zF s) (zH s) hg.1 hg.2
    have h4 : us s = u' := (h3 _ hu.1).2.1 hu.2
    rw [lam_form, h4]
    exact ⟨hu', h2⟩
  refine ⟨key.mono fun _ h => h.1, ?_⟩
  have h5 : Tendsto (fun s : ℝ => C*th^s) atTop (𝓝 0) := by simpa using th_tendsto.const_mul C
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (key.mono fun _ h => h.2) h5)

theorem axial_tendsto (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) {C₁ m : ℝ}
    {zH : ℝ → ℝ → R2} {uax : ℝ → ℝ}
    (hG : ∀ᶠ s in atTop, Good b c C₁ m s 1 (HH b s) (zH s))
    (hax : ∀ᶠ s in atTop, uax s ∈ Icc 0 (umax b s) ∧ (zH s (uax s)).2 = (zH s (uax s)).1) :
    Tendsto (fun s => uax s*TT^((b-1)*s)) atTop (𝓝 b) := by
  obtain ⟨C, s₁, _, h1⟩ := equal_spacing hb hc hc' hin C₁ m
  have h5 : Tendsto (fun s : ℝ => C/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h5)
  filter_upwards [hG, hax, eventually_ge_atTop s₁] with s hg hu hs
  rw [lam_form]
  exact h1 s hs (zH s) hg _ hu.1 hu.2

/-- The pressure of the ideal axial ratio over the transition pressure tends to `b^(-b/(b-1))`, and
the quotient of the two values of `u` tends to `b`. -/
theorem p_axis (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c) {C₁ : ℝ}
    {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → R2} {us uax : ℝ → ℝ}
    (hG : ∀ᶠ s in atTop, Good b c C₁ m s 1 (HF b s) (zF s) ∧ Good b c C₁ m s 1 (HH b s) (zH s))
    (hus : ∀ᶠ s in atTop, us s ∈ Icc 0 (umax b s) ∧
      HF b s (us s) (zF s (us s)) = HH b s (us s) (zH s (us s)))
    (hax : ∀ᶠ s in atTop, uax s ∈ Icc 0 (umax b s) ∧ (zH s (uax s)).2 = (zH s (uax s)).1) :
    Tendsto (fun s => pp b s (uax s)/pp b s (us s)) atTop (𝓝 (b^(-(b/(b-1))))) ∧
      Tendsto (fun s => uax s/us s) atTop (𝓝 b) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨p1, x1⟩ := crossing_tendsto hb hc hc' hm hin hG hus
  have x2 := axial_tendsto hb hc hc' hin (hG.mono fun _ h => h.2) hax
  have p2 : ∀ᶠ s in atTop, 0 < uax s := by
    filter_upwards [x2.eventually (lt_mem_nhds hb0)] with s h
    exact pos_of_mul_pos_left h (Real.rpow_nonneg TT_pos.le _)
  have q1 := p_asymp hb one_pos (p1.mono fun _ h => h.1) x1
  have q2 := p_asymp hb hb0 p2 x2
  have hbp : 0 < b^(b/(b-1)) := Real.rpow_pos_of_pos hb0 _
  rw [div_one] at q1
  rw [div_self hb0.ne', Real.one_rpow] at q2
  have q3 := q2.div q1 hbp.ne'
  rw [one_div, ← Real.rpow_neg hb0.le] at q3
  have q4 := x2.div x1 one_ne_zero
  rw [div_one] at q4
  constructor
  · refine q3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hT : 0 < TT^(b*s+3) := Real.rpow_pos_of_pos TT_pos _
    exact div_div_div_cancel_right₀ (by positivity) _ _
  · refine q4.congr fun s => ?_
    exact mul_div_mul_right _ _ (Real.rpow_pos_of_pos TT_pos _).ne'

end Crystal.Pure
