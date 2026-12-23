-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Crossing
public import Crystal.Pure.Units

/-! The branches in physical units: scaling, the derivative of the minimal enthalpy in the pressure,
the order of the two branches and the sign of the volume jump. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u p : ℝ}

/-- Physical FCC enthalpy at pressure `p`. -/
def physF (b s p y : ℝ) : ℝ := p*volF y + SF (b*s) y - b*SF s y

/-- Physical HCP enthalpy at pressure `p`. -/
def physH (b s p : ℝ) (y : R2) : ℝ := p*volH y + SH (b*s) y - b*SH s y

theorem aa_pow (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) : (aa b s u)^((b-1)*s) = u/b := by
  have hd : (b-1)*s ≠ 0 := (mul_pos (by linarith) hs).ne'
  rw [aa, ← Real.rpow_mul (div_pos hu (by linarith)).le, one_div, inv_mul_cancel₀ hd,
    Real.rpow_one]

theorem aa_UU_pos (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : 0 < aa b s (UU b s p) :=
  aa_pos (by linarith) (UU_mem hb hs hp).1

theorem aa_UU_continuous (hb : 1 < b) (hs : 0 < s) :
    ContinuousOn (fun p => aa b s (UU b s p)) (Ici 0) := fun p hp =>
  (hasDerivAt_aa hb hs (UU_mem hb hs hp).1).continuousAt.comp_continuousWithinAt
    (UU_continuous hb hs p hp)

theorem UU_mem_Icc (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : UU b s p ∈ Icc 0 (umax b s) :=
  Ioc_subset_Icc_self (UU_mem hb hs hp)

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} {one : E} {vol : E → ℝ}
  {S : ℝ → E → ℝ} {zq : ℝ → E}

/-- Physical enthalpy built from a volume and a site sum. -/
def phys (vol : E → ℝ) (S : ℝ → E → ℝ) (b s p : ℝ) (y : E) : ℝ :=
  p*vol y + S (b*s) y - b*S s y

/-- The branch in physical units as a function of the pressure. -/
def yy (b s : ℝ) (zq : ℝ → E) (p : ℝ) : E := aa b s (UU b s p) • zq (UU b s p)

/-- The physical enthalpy is the normalized one in other units. -/
theorem Fam.scaling (hf : Fam A one vol S) (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) {z : E}
    (hz : z ∈ A) : phys vol S b s (pp b s u) (aa b s u • z) =
      (aa b s u)^(-(b*s))*enth vol S b s u z := by
  have hb0 : 0 < b := by linarith
  have ha : 0 < aa b s u := aa_pos hb0 hu
  have e1 : (aa b s u)^(-(b*s)-3)*(aa b s u)^3 = (aa b s u)^(-(b*s)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]; congr 1; push_cast; ring
  have e2 : b*(aa b s u)^(-s) = (aa b s u)^(-(b*s))*u := by
    have h : (aa b s u)^(-s) = (aa b s u)^(-(b*s))*(aa b s u)^((b-1)*s) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    rw [h, aa_pow hb hs hu]; field_simp
  rw [phys, hf.vol_smul _ ha z hz, hf.S_smul _ _ ha z hz, hf.S_smul _ _ ha z hz, enth, pp]
  linear_combination Pn b s u*vol z*e1 - S s z*e2

theorem Fam.scaling_UU (hf : Fam A one vol S) (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) {z : E}
    (hz : z ∈ A) : phys vol S b s p (aa b s (UU b s p) • z) =
      (aa b s (UU b s p))^(-(b*s))*enth vol S b s (UU b s p) z := by
  have h := hf.scaling hb hs (UU_mem hb hs hp).1 hz
  rwa [pp_UU hb hs hp] at h

/-- The physical branch minimizes the physical enthalpy on the scaled box. -/
theorem Fam.minimizer (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) :
    IsMinOn (phys vol S b s p) ((fun z => aa b s (UU b s p) • z) '' closedBall one (c/s))
      (yy b s zq p) := by
  have hs0 : 0 < s := by linarith
  have hA := hf.box_sub hc hc' hs
  have hu := UU_mem_Icc hb hs0 hp
  rw [isMinOn_iff]
  rintro _ ⟨z, hz, rfl⟩
  rw [yy, hf.scaling_UU hb hs0 hp (hA hz), hf.scaling_UU hb hs0 hp (hA (hG.mem_box hu))]
  exact mul_le_mul_of_nonneg_left (isMinOn_iff.1 (hG.min _ hu) z hz)
    (Real.rpow_nonneg (aa_UU_pos hb hs0 hp).le _)

variable [FiniteDimensional ℝ E]

theorem Fam.yy_continuous (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) :
    ContinuousOn (yy b s zq) (Ici 0) := by
  have hs0 : 0 < s := by linarith
  exact (aa_UU_continuous hb hs0).smul ((hf.branch_continuous hb hc hc' hs hm hG).comp
    (UU_continuous hb hs0) fun p hp => UU_mem_Icc hb hs0 hp)

omit [FiniteDimensional ℝ E] in
theorem Fam.yy_mem (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) :
    yy b s zq p ∈ A := by
  have hs0 : 0 < s := by linarith
  exact hf.smul_mem _ (aa_UU_pos hb hs0 hp) _
    (hf.box_sub hc hc' hs (hG.mem_box (UU_mem_Icc hb hs0 hp)))

theorem Fam.vol_continuous (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) :
    ContinuousOn (fun p => vol (yy b s zq p)) (Ici 0) :=
  hf.vol_smooth.continuousOn.comp (hf.yy_continuous hb hc hc' hs hm hG)
    fun _ hp => hf.yy_mem hb hc hc' hs hG hp

/-- For nearby pressures each of the two scaled boxes contains the minimizer of the other
pressure. -/
theorem Fam.local_comparison (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) {p₀ : ℝ}
    (hp₀ : 0 ≤ p₀) : ∀ᶠ p in 𝓝[Ici 0] p₀,
      yy b s zq p ∈ (fun z => aa b s (UU b s p₀) • z) '' closedBall one (c/s) ∧
      yy b s zq p₀ ∈ (fun z => aa b s (UU b s p) • z) '' closedBall one (c/s) := by
  have hs0 : 0 < s := by linarith
  have h0 := (aa_UU_pos hb hs0 hp₀).ne'
  have hb0 := hG.mem _ (UU_mem_Icc hb hs0 hp₀)
  have c1 := hf.yy_continuous hb hc hc' hs hm hG p₀ hp₀
  have c2 := aa_UU_continuous hb hs0 p₀ hp₀
  have e : (aa b s (UU b s p₀))⁻¹ • yy b s zq p₀ = zq (UU b s p₀) := inv_smul_smul₀ h0 _
  have t1 : Tendsto (fun p => (aa b s (UU b s p₀))⁻¹ • yy b s zq p) (𝓝[Ici 0] p₀)
      (𝓝 (zq (UU b s p₀))) := by
    rw [← e]; exact Tendsto.const_smul c1 _
  have t2 : Tendsto (fun p => (aa b s (UU b s p))⁻¹ • yy b s zq p₀) (𝓝[Ici 0] p₀)
      (𝓝 (zq (UU b s p₀))) := by
    rw [← e]; exact (Tendsto.inv₀ c2 h0).smul tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, t1.eventually (isOpen_ball.mem_nhds hb0),
    t2.eventually (isOpen_ball.mem_nhds hb0)] with p hp h1 h2
  exact ⟨⟨_, ball_subset_closedBall h1, smul_inv_smul₀ h0 _⟩,
    ⟨_, ball_subset_closedBall h2, smul_inv_smul₀ (aa_UU_pos hb hs0 hp).ne' _⟩⟩

/-- The minimal physical enthalpy has the volume of the branch as derivative in the pressure. -/
theorem Fam.dh_dp (hf : Fam A one vol S) (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hs : 3 < s) (hm : 0 < m) (hG : Good b c C₁ m s one (enth vol S b s) zq) (hp : 0 ≤ p) :
    HasDerivWithinAt (fun q => phys vol S b s q (yy b s zq q)) (vol (yy b s zq p)) (Ici 0) p := by
  refine Crystal.Branch.envelope (g := fun q => phys vol S b s q (yy b s zq q))
    (k := fun q => vol (yy b s zq q)) (hf.vol_continuous hb hc hc' hs hm hG p hp) ?_
  filter_upwards [self_mem_nhdsWithin, hf.local_comparison hb hc hc' hs hm hG hp] with q hq h
  have h1 := isMinOn_iff.1 (hf.minimizer hb hc hc' hs hG hp) _ h.1
  have h2 := isMinOn_iff.1 (hf.minimizer hb hc hc' hs hG hq) _ h.2
  simp only [phys] at h1 h2 ⊢
  constructor <;> linarith

end Generic

/-! ### The two crystals -/

variable {zF : ℝ → ℝ} {zH : ℝ → R2}

theorem scaling_F (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) {z : ℝ} (hz : 0 < z) :
    physF b s (pp b s u) (aa b s u*z) = (aa b s u)^(-(b*s))*HF b s u z :=
  fam_F.scaling hb hs hu hz

theorem scaling_H (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) {z : R2} (hz : z ∈ Adm) :
    physH b s (pp b s u) (aa b s u • z) = (aa b s u)^(-(b*s))*HH b s u z :=
  fam_H.scaling hb hs hu hz

/-- The physical FCC branch minimizes the physical enthalpy on the scaled box. -/
theorem minimizer_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s)
    (hG : Good b c C₁ m s 1 (HF b s) zF) (hp : 0 ≤ p) :
    IsMinOn (physF b s p) ((fun z => aa b s (UU b s p)*z) '' closedBall 1 (c/s))
      (aa b s (UU b s p)*zF (UU b s p)) :=
  fam_F.minimizer hb hc hc' hs hG hp

/-- The physical HCP branch minimizes the physical enthalpy on the scaled box. -/
theorem minimizer_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s)
    (hG : Good b c C₁ m s 1 (HH b s) zH) (hp : 0 ≤ p) :
    IsMinOn (physH b s p) ((fun z : R2 => aa b s (UU b s p) • z) '' closedBall 1 (c/s))
      (aa b s (UU b s p) • zH (UU b s p)) :=
  fam_H.minimizer hb hc hc' hs hG hp

/-- The derivative of the minimal FCC enthalpy in the pressure is the volume, and the volume is
continuous. -/
theorem dh_dp_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HF b s) zF) :
    (∀ p ≥ 0, HasDerivWithinAt (fun q => physF b s q (aa b s (UU b s q)*zF (UU b s q)))
      (volF (aa b s (UU b s p)*zF (UU b s p))) (Ici 0) p) ∧
    ContinuousOn (fun q => volF (aa b s (UU b s q)*zF (UU b s q))) (Ici 0) :=
  ⟨fun _ hp => fam_F.dh_dp hb hc hc' hs hm hG hp, fam_F.vol_continuous hb hc hc' hs hm hG⟩

/-- The derivative of the minimal HCP enthalpy in the pressure is the volume, and the volume is
continuous. -/
theorem dh_dp_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hG : Good b c C₁ m s 1 (HH b s) zH) :
    (∀ p ≥ 0, HasDerivWithinAt (fun q => physH b s q (aa b s (UU b s q) • zH (UU b s q)))
      (volH (aa b s (UU b s p) • zH (UU b s p))) (Ici 0) p) ∧
    ContinuousOn (fun q => volH (aa b s (UU b s q) • zH (UU b s q))) (Ici 0) :=
  ⟨fun _ hp => fam_H.dh_dp hb hc hc' hs hm hG hp, fam_H.vol_continuous hb hc hc' hs hm hG⟩

/-- The gap of the physical branches is the normalized gap in other units. -/
theorem phys_gap (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s)
    (hF : Good b c C₁ m s 1 (HF b s) zF) (hH : Good b c C₁ m s 1 (HH b s) zH) (hp : 0 ≤ p) :
    physF b s p (aa b s (UU b s p)*zF (UU b s p)) -
      physH b s p (aa b s (UU b s p) • zH (UU b s p)) =
    (aa b s (UU b s p))^(-(b*s))*
      (HF b s (UU b s p) (zF (UU b s p)) - HH b s (UU b s p) (zH (UU b s p))) := by
  have hs0 : 0 < s := by linarith
  have hu := UU_mem_Icc hb hs0 hp
  have h1 := fam_F.scaling_UU hb hs0 hp (fam_F.box_sub hc hc' hs (hF.mem_box hu))
  have h2 := fam_H.scaling_UU hb hs0 hp (fam_H.box_sub hc hc' hs (hH.mem_box hu))
  rw [mul_sub]
  exact congrArg₂ (· - ·) h1 h2

/-- If the normalized branches cross exactly at `us`, then the physical branches cross exactly at
the pressure of `us`; FCC is lower above and HCP is lower below that pressure. -/
theorem phys_order (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s)
    (hF : Good b c C₁ m s 1 (HF b s) zF) (hH : Good b c C₁ m s 1 (HH b s) zH) {us : ℝ}
    (hus : us ∈ Ioo 0 (umax b s))
    (hcr : ∀ u ∈ Icc 0 (umax b s), (HF b s u (zF u) < HH b s u (zH u) ↔ u < us) ∧
      (HF b s u (zF u) = HH b s u (zH u) ↔ u = us)) :
    0 < pp b s us ∧ ∀ p ≥ 0,
      (physF b s p (aa b s (UU b s p)*zF (UU b s p)) <
        physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ pp b s us < p) ∧
      (physF b s p (aa b s (UU b s p)*zF (UU b s p)) =
        physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ p = pp b s us) ∧
      (physH b s p (aa b s (UU b s p) • zH (UU b s p)) <
        physF b s p (aa b s (UU b s p)*zF (UU b s p)) ↔ p < pp b s us) := by
  have hs0 : 0 < s := by linarith
  have hus' : us ∈ Ioc 0 (umax b s) := Ioo_subset_Ioc_self hus
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← pp_umax b s]
    exact pp_anti hb hs0 hus' ⟨umax_pos hb hs0.le, le_rfl⟩ hus.2
  · have h1 := phys_gap hb hc hc' hs hF hH hp
    have h2 : 0 < (aa b s (UU b s p))^(-(b*s)) := Real.rpow_pos_of_pos (aa_UU_pos hb hs0 hp) _
    obtain ⟨h3, h4⟩ := hcr _ (UU_mem_Icc hb hs0 hp)
    have a1 : physF b s p (aa b s (UU b s p)*zF (UU b s p)) <
        physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ pp b s us < p := by
      rw [← UU_lt_iff hb hs0 hp hus', ← h3, ← sub_neg, h1, ← sub_neg (a := HF b s _ _)]
      refine ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg h2 h⟩
      by_contra h5
      exact absurd h (not_lt.2 (mul_nonneg h2.le (not_lt.1 h5)))
    have a2 : physF b s p (aa b s (UU b s p)*zF (UU b s p)) =
        physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ p = pp b s us := by
      have h5 : UU b s p = us ↔ p = pp b s us :=
        ⟨fun h => by rw [← h, pp_UU hb hs0 hp], fun h => by rw [h, UU_pp hb hs0 hus']⟩
      rw [← h5, ← h4, ← sub_eq_zero, h1, ← sub_eq_zero (a := HF b s _ _)]
      exact mul_eq_zero_iff_left h2.ne'
    refine ⟨a1, a2, ?_⟩
    constructor
    · intro h
      rcases lt_trichotomy p (pp b s us) with h6 | h6 | h6
      · exact h6
      · exact absurd (a2.2 h6) h.ne'
      · exact absurd (a1.2 h6) h.not_gt
    · intro h
      rcases lt_trichotomy (physF b s p (aa b s (UU b s p)*zF (UU b s p)))
        (physH b s p (aa b s (UU b s p) • zH (UU b s p))) with h6 | h6 | h6
      · exact absurd (a1.1 h6) h.not_gt
      · exact absurd (a2.1 h6) h.ne
      · exact h6

/-- The jump of the volume at a crossing is the slope of the normalized gap over the slope of the
pressure, in physical units. -/
theorem volume_jump (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (hm : 0 < m)
    (hF : Good b c C₁ m s 1 (HF b s) zF) (hH : Good b c C₁ m s 1 (HH b s) zH) {us : ℝ}
    (hus : us ∈ Ioc 0 (umax b s)) (h0 : HF b s us (zF us) = HH b s us (zH us)) :
    volF (aa b s us*zF us) - volH (aa b s us • zH us) =
      (aa b s us)^(-(b*s))*(KF s (zF us) - KH s (zH us))/deriv (pp b s) us := by
  have hs0 : 0 < s := by linarith
  have hp : 0 ≤ pp b s us := pp_nonneg hb hs0 hus
  have hU : UU b s (pp b s us) = us := UU_pp hb hs0 hus
  have hus' : us ∈ Icc 0 (umax b s) := Ioc_subset_Icc_self hus
  have d1 := ((dh_dp_F hb hc hc' hs hm hF).1 _ hp).sub ((dh_dp_H hb hc hc' hs hm hH).1 _ hp)
  have ha : 0 < aa b s us := aa_pos (by linarith) hus.1
  have g1 : HasDerivAt (fun v => (aa b s v)^(-(b*s))) _ us :=
    (hasDerivAt_aa hb hs0 hus.1).rpow_const (p := -(b*s)) (Or.inl ha.ne')
  have g2 : HasDerivWithinAt (fun v => HF b s v (zF v) - HH b s v (zH v))
      (KF s (zF us) - KH s (zH us)) (Icc 0 (umax b s)) us :=
    (fam_F.value_deriv hb hc hc' hs hm hF hus').sub (fam_H.value_deriv hb hc hc' hs hm hH hus')
  have g3 := g1.hasDerivWithinAt.mul g2
  have g4 := UU_deriv hb hs0 hp
  rw [← hU] at g3
  have g5 := HasDerivWithinAt.comp (pp b s us) g3 g4 fun q hq => UU_mem_Icc hb hs0 hq
  have d2 := g5.congr (f₁ := fun q => physF b s q (aa b s (UU b s q)*zF (UU b s q)) -
      physH b s q (aa b s (UU b s q) • zH (UU b s q)))
    (fun q hq => phys_gap hb hc hc' hs hF hH hq) (phys_gap hb hc hc' hs hF hH hp)
  have e := (uniqueDiffOn_Ici (0:ℝ) _ hp).eq_deriv _ d1 d2
  simp only [hU] at e
  rw [e, h0, sub_self, mul_zero, zero_add, div_eq_mul_inv]

/-- For large `s` there is exactly one transition pressure. FCC is the lower branch above it, HCP
below it, and FCC has the smaller volume there. -/
theorem physical_crossing (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (hin : IN2 b c) (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    ∃ us ∈ Ioo 0 (umax b s), |us/lam b s - 1| ≤ C*th^s ∧
      (∀ u ∈ Icc 0 (umax b s), (HF b s u (zF u) < HH b s u (zH u) ↔ u < us) ∧
        (HF b s u (zF u) = HH b s u (zH u) ↔ u = us)) ∧
      0 < pp b s us ∧
      (∀ p ≥ 0,
        (physF b s p (aa b s (UU b s p)*zF (UU b s p)) <
          physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ pp b s us < p) ∧
        (physF b s p (aa b s (UU b s p)*zF (UU b s p)) =
          physH b s p (aa b s (UU b s p) • zH (UU b s p)) ↔ p = pp b s us) ∧
        (physH b s p (aa b s (UU b s p) • zH (UU b s p)) <
          physF b s p (aa b s (UU b s p)*zF (UU b s p)) ↔ p < pp b s us)) ∧
      volF (aa b s us*zF us) - volH (aa b s us • zH us) =
        (aa b s us)^(-(b*s))*(KF s (zF us) - KH s (zH us))/deriv (pp b s) us ∧
      volF (aa b s us*zF us) < volH (aa b s us • zH us) := by
  obtain ⟨C, s₁, hC, h1⟩ := crossing hb hc hc' hm hin C₁
  obtain ⟨C', s₂, hC', h2⟩ := gap_derivative hb hc hc' hm hin C₁
  refine ⟨C, max (max s₁ s₂) (max 4 (34*C')), hC, fun s hs zF zH hF hH => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs4, hsC⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs3 : 3 < s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨us, hus, h3, h4⟩ := h1 s hs1 zF zH hF hH
  obtain ⟨h5, h6⟩ := phys_order hb hc hc' hs3 hF hH hus h4
  have hus' : us ∈ Ioc 0 (umax b s) := Ioo_subset_Ioc_self hus
  have hus2 : us ∈ Icc 0 (umax b s) := Ioo_subset_Icc_self hus
  have h7 := volume_jump hb hc hc' hs3 hm hF hH hus' ((h4 us hus2).2.2 rfl)
  refine ⟨us, hus, h3, h4, h5, h6, h7, ?_⟩
  have h8 := (abs_le.1 ((h2 s hs2 zF zH hF hH).2.1 us hus2).2).1
  have h9 : C'*th^s ≤ 1/2 := th_small hC'.le hs0 (by linarith)
  have pT : 0 < TT^s := Real.rpow_pos_of_pos TT_pos _
  have h10 : 0 < KF s (zF us) - KH s (zH us) := by
    refine (mul_pos_iff_of_pos_left pT).1 ?_
    linarith
  rw [← sub_neg, h7]
  exact div_neg_of_pos_of_neg
    (mul_pos (Real.rpow_pos_of_pos (aa_pos (by linarith) hus.1) _) h10) (deriv_pp_neg hb hs0 hus')

end Crystal.Pure
