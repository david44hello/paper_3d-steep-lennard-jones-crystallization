-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.PhysicalBranches

/-! The volume of each physical branch is differentiable and strictly decreasing in the pressure,
and tends to zero at infinite pressure. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s p : ℝ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {one : E} {vol : E → ℝ}
  {S : ℝ → E → ℝ} {zq : ℝ → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The physical enthalpy is affine in the pressure. -/
theorem phys_affine (vol : E → ℝ) (S : ℝ → E → ℝ) (b s p : ℝ) :
    (fun y => phys vol S b s 0 y + p*vol y) = phys vol S b s p := by
  funext y
  simp only [phys]; ring

theorem Fam.phys_smooth (hf : Fam A one vol S) (hb : 1 < b) (hs : 3 < s) (p : ℝ) :
    ContDiffOn ℝ ∞ (phys vol S b s p) A :=
  ((contDiffOn_const.mul hf.vol_smooth).add (hf.S_smooth _ (by nlinarith))).sub
    (contDiffOn_const.mul (hf.S_smooth _ hs))

/-- Gradient and second derivative of the physical enthalpy along the branch. -/
theorem Fam.phys_derivs (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) :
    fderiv ℝ (phys vol S b s p) (yy b s zq p) = 0 ∧
      fderiv ℝ (fderiv ℝ (phys vol S b s p)) (yy b s zq p) =
        ((aa b s (UU b s p))^(-(b*s))*(aa b s (UU b s p))⁻¹*(aa b s (UU b s p))⁻¹) •
          fderiv ℝ (fderiv ℝ (enth vol S b s (UU b s p))) (zq (UU b s p)) := by
  have hs0 : 0 < s := by linarith
  have ha := aa_UU_pos hb hs0 hp
  have h : phys vol S b s p =ᶠ[𝓝 (yy b s zq p)] fun w =>
      (aa b s (UU b s p))^(-(b*s))*enth vol S b s (UU b s p) ((aa b s (UU b s p))⁻¹ • w) := by
    filter_upwards [hf.isOpen.mem_nhds (hf.yy_mem hb hc hc' hs hG hp)] with w hw
    have h1 := hf.scaling_UU hb hs0 hp (hf.smul_mem _ (inv_pos.2 ha) w hw)
    rwa [smul_inv_smul₀ ha.ne'] at h1
  obtain ⟨h1, h2⟩ := fderiv_scaled h
  have e : (aa b s (UU b s p))⁻¹ • yy b s zq p = zq (UU b s p) := inv_smul_smul₀ ha.ne' _
  rw [e] at h1 h2
  exact ⟨by rw [h1, hG.critical (UU_mem_Icc hb hs0 hp), smul_zero], h2⟩

/-- The second derivative of the physical enthalpy is positive definite along the branch. -/
theorem Fam.phys_low (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) (e : E) :
    (aa b s (UU b s p))^(-(b*s))*(aa b s (UU b s p))⁻¹*(aa b s (UU b s p))⁻¹*(m*s^2)*‖e‖^2 ≤
      fderiv ℝ (fderiv ℝ (phys vol S b s p)) (yy b s zq p) e e := by
  have hs0 : 0 < s := by linarith
  have ha := aa_UU_pos hb hs0 hp
  have hu := UU_mem_Icc hb hs0 hp
  have h1 := hG.low _ hu _ (hG.mem_box hu) e
  rw [(hf.phys_derivs hb hc hc' hs hG hp).2, smul_apply, smul_apply, smul_eq_mul,
    mul_assoc _ (m*s^2)]
  have := Real.rpow_pos_of_pos ha (-(b*s))
  gcongr

/-- Homogeneity of degree three gives the derivative of the volume in the direction of the
spacings. -/
theorem Fam.euler (hf : Fam A one vol S) {y : E} (hy : y ∈ A) : fderiv ℝ vol y y = 3*vol y := by
  have h1 : HasFDerivAt vol (fderiv ℝ vol y) ((1:ℝ) • y) := by
    rw [one_smul]
    exact ((hf.two hf.vol_smooth hy).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const y
  have h3 := h1.comp_hasDerivAt 1 h2
  have h4 : HasDerivAt (fun t : ℝ => t^3*vol y) (3*vol y) 1 := by
    simpa using (hasDerivAt_pow 3 (1:ℝ)).mul_const (vol y)
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
  exact hf.vol_smul t ht y hy

variable [FiniteDimensional ℝ E]

/-- Derivative of the branch and of its volume in the pressure. -/
theorem Fam.dV_dp (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) :
    ∃ w : E, fderiv ℝ (fderiv ℝ (phys vol S b s p)) (yy b s zq p) w =
        fderiv ℝ vol (yy b s zq p) ∧
      (∀ w', fderiv ℝ (fderiv ℝ (phys vol S b s p)) (yy b s zq p) w' =
        fderiv ℝ vol (yy b s zq p) → w' = w) ∧
      0 < fderiv ℝ vol (yy b s zq p) w ∧
      HasDerivWithinAt (yy b s zq) (-w) (Ici 0) p ∧
      HasDerivWithinAt (fun q => vol (yy b s zq q)) (-(fderiv ℝ vol (yy b s zq p) w)) (Ici 0) p := by
  have hs0 : 0 < s := by linarith
  have ha := aa_UU_pos hb hs0 hp
  have hyA := hf.yy_mem hb hc hc' hs hG hp
  have hlow := hf.phys_low hb hc hc' hs hG hp
  set μ := (aa b s (UU b s p))^(-(b*s))*(aa b s (UU b s p))⁻¹*(aa b s (UU b s p))⁻¹*(m*s^2) with hμ
  have hμ0 : 0 < μ := by
    have := Real.rpow_pos_of_pos ha (-(b*s))
    positivity
  have h := affine_branch (m := μ) hf.isOpen (hf.phys_smooth hb hs 0) hf.vol_smooth
    (z := yy b s zq) (I := Ici 0) (fun q hq => hf.yy_mem hb hc hc' hs hG hq)
    (fun q hq => by rw [phys_affine]; exact (hf.phys_derivs hb hc hc' hs hG hq).1) hp hμ0
    (hf.yy_continuous hb hc hc' hs hm hG p hp) (fun e => by rw [phys_affine]; exact hlow e)
  rw [phys_affine] at h
  obtain ⟨ζ, h1, h2, h3, _⟩ := h
  have hw : fderiv ℝ (fderiv ℝ (phys vol S b s p)) (yy b s zq p) (-ζ) =
      fderiv ℝ vol (yy b s zq p) := by rw [map_neg, h2, neg_neg]
  have hne : ζ ≠ 0 := by
    rintro rfl
    have h4 := hf.euler hyA
    rw [neg_zero, map_zero] at hw
    rw [← hw, zero_apply] at h4
    linarith [hf.vol_pos _ hyA]
  have hpos : 0 < fderiv ℝ vol (yy b s zq p) (-ζ) := by
    have h4 := hlow (-ζ)
    rw [hw, norm_neg] at h4
    have h5 : 0 < ‖ζ‖ := norm_pos_iff.2 hne
    exact lt_of_lt_of_le (by positivity) h4
  refine ⟨-ζ, hw, fun w' hw' => ?_, hpos, by rw [neg_neg]; exact h1, ?_⟩
  · have := h3 (-w') (by rw [map_neg, hw'])
    rw [← this, neg_neg]
  · have h5 := ((hf.two hf.vol_smooth hyA).differentiableAt (by norm_num)).hasFDerivAt
    have h6 := h5.comp_hasDerivWithinAt p h1
    rwa [map_neg, neg_neg]

theorem Fam.vol_anti (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) :
    StrictAntiOn (fun p => vol (yy b s zq p)) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (hf.vol_continuous hb hc hc' hs hm hG)
    fun p hp => ?_
  rw [interior_Ici] at hp
  obtain ⟨w, _, _, h1, _, h2⟩ := hf.dV_dp hb hc hc' hs hm hG (mem_Ioi.1 hp).le
  rw [(h2.hasDerivAt (Ici_mem_nhds hp)).deriv]
  linarith

theorem Fam.vol_tendsto (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hG : Good b c C₁ m s one (enth vol S b s) zq) :
    Tendsto (fun p => vol (yy b s zq p)) atTop (𝓝 0) := by
  have hs0 : 0 < s := by linarith
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hA := hf.box_sub hc hc' hs
  obtain ⟨M, hM⟩ := (isCompact_closedBall one (c/s)).exists_bound_of_continuousOn
    (hf.vol_smooth.continuousOn.mono hA)
  have h1 : Tendsto (fun p => aa b s (UU b s p)) atTop (𝓝 0) :=
    ((aa_tendsto_zero hb hs0).comp (UU_tendsto hb hs0)).mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun p => (aa b s (UU b s p))^3*M) atTop (𝓝 0) := by
    simpa using (h1.pow 3).mul_const M
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with p hp
    exact (hf.vol_pos _ (hf.yy_mem hb hc hc' hs hG hp)).le
  · filter_upwards [eventually_ge_atTop 0] with p hp
    have ha := aa_UU_pos hb hs0 hp
    have hz := hG.mem_box (UU_mem_Icc hb hs0 hp)
    rw [yy, hf.vol_smul _ ha _ (hA hz)]
    gcongr
    exact (Real.le_norm_self _).trans (hM _ hz)

end Generic

variable {zF : ℝ → ℝ} {zH : ℝ → R2}

/-- The HCP volume has the derivative `-Dv(w)` in the pressure, where `w` solves `M w = Dv` for the
positive definite second derivative `M` of the physical enthalpy. -/
theorem dV_dp_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HH b s) zH) (hp : 0 ≤ p) :
    let y := fun q => aa b s (UU b s q) • zH (UU b s q)
    let M := fderiv ℝ (fderiv ℝ (physH b s p)) (y p)
    (∀ e, e ≠ 0 → 0 < M e e) ∧ ∃ w : R2, M w = fderiv ℝ volH (y p) ∧
      (∀ w', M w' = fderiv ℝ volH (y p) → w' = w) ∧ 0 < fderiv ℝ volH (y p) w ∧
      HasDerivWithinAt y (-w) (Ici 0) p ∧
      HasDerivWithinAt (fun q => volH (y q)) (-(fderiv ℝ volH (y p) w)) (Ici 0) p := by
  refine ⟨fun e he => lt_of_lt_of_le ?_ (fam_H.phys_low hb hc hc' hs hG hp e),
    fam_H.dV_dp hb hc hc' hs hm hG hp⟩
  have ha := aa_UU_pos hb (by linarith : 0 < s) hp
  have h1 := Real.rpow_pos_of_pos ha (-(b*s))
  have h2 : 0 < ‖e‖ := norm_pos_iff.2 he
  have h3 : 0 < s := by linarith
  positivity

/-- The FCC volume has the derivative `-Dv(w)` in the pressure, where `w` solves `M w = Dv` for the
positive second derivative `M` of the physical enthalpy. -/
theorem dV_dp_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HF b s) zF) (hp : 0 ≤ p) :
    let y := fun q => aa b s (UU b s q)*zF (UU b s q)
    let M := fderiv ℝ (fderiv ℝ (physF b s p)) (y p)
    (∀ e, e ≠ 0 → 0 < M e e) ∧ ∃ w : ℝ, M w = fderiv ℝ volF (y p) ∧
      (∀ w', M w' = fderiv ℝ volF (y p) → w' = w) ∧ 0 < fderiv ℝ volF (y p) w ∧
      HasDerivWithinAt y (-w) (Ici 0) p ∧
      HasDerivWithinAt (fun q => volF (y q)) (-(fderiv ℝ volF (y p) w)) (Ici 0) p := by
  refine ⟨fun e he => lt_of_lt_of_le ?_ (fam_F.phys_low hb hc hc' hs hG hp e),
    fam_F.dV_dp hb hc hc' hs hm hG hp⟩
  have ha := aa_UU_pos hb (by linarith : 0 < s) hp
  have h1 := Real.rpow_pos_of_pos ha (-(b*s))
  have h2 : 0 < ‖e‖ := norm_pos_iff.2 he
  have h3 : 0 < s := by linarith
  positivity

/-- The FCC volume strictly decreases in the pressure and tends to zero. -/
theorem volume_decreasing_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HF b s) zF) :
    StrictAntiOn (fun p => volF (aa b s (UU b s p)*zF (UU b s p))) (Ici 0) ∧
      Tendsto (fun p => volF (aa b s (UU b s p)*zF (UU b s p))) atTop (𝓝 0) :=
  ⟨fam_F.vol_anti hb hc hc' hs hm hG, fam_F.vol_tendsto hb hc hc' hs hG⟩

/-- The HCP volume strictly decreases in the pressure and tends to zero. -/
theorem volume_decreasing_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HH b s) zH) :
    StrictAntiOn (fun p => volH (aa b s (UU b s p) • zH (UU b s p))) (Ici 0) ∧
      Tendsto (fun p => volH (aa b s (UU b s p) • zH (UU b s p))) atTop (𝓝 0) :=
  ⟨fam_H.vol_anti hb hc hc' hs hm hG, fam_H.vol_tendsto hb hc hc' hs hG⟩

end Crystal.Pure
