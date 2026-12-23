-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.Statements
public import Crystal.Main.BranchesTails
public import Crystal.Main.BranchesMinimizers
public import Crystal.Pure.AxialMonotone

/-!
# The two branches for all pressures

The normalized models, the physical lengths and the comparison pressures that belong to the two
branches of box minimizers, with their regularity and their shell errors.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric Deductions
open Crystal.Pure (HF HH KF KH TT UU aa pp umax BB Good volF volH SF SH yy phys)

/-! ### The data of a pair of branches -/

/-- The normalized model that belongs to the weight `u`. -/
def branchModel (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) : Model where
  b := b
  s := s
  u := u
  gaussian := false
  zF := zF u
  z₁ := (zH u).1
  z₂ := (zH u).2

/-- The normalized models, the unit lengths and the slopes as functions of the pressure. -/
def branchPath (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) : PathData where
  model p := branchModel b s zF zH (UU b s p)
  unitLength p := aa b s (UU b s p)
  slopeU p := KF s (zF (UU b s p)) - KH s (zH (UU b s p))

/-- The physical lengths of a path, with the two comparison pressures as infima. -/
def branchLengths (T : PathData) : Branches where
  pStar := sInf {p : ℝ | 0 ≤ p ∧ T.gap p ≤ 0}
  pAx := sInf {p : ℝ | 0 ≤ p ∧ ideal ≤
    2*(T.unitLength p*Model.layer (T.model p).z₁ (T.model p).z₂)/(T.unitLength p*(T.model p).z₁)}
  f p := T.unitLength p*(T.model p).zF
  a p := T.unitLength p*(T.model p).z₁
  d p := T.unitLength p*Model.layer (T.model p).z₁ (T.model p).z₂

variable {b s c C₁ m u p : ℝ} {zF : ℝ → ℝ} {zH : ℝ → Pure.R2}

theorem model_W (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) :
    (branchModel b s zF zH u).W = Branch.Wpow b s u := by
  funext t
  simp [Model.W, branchModel, Branch.Wpow]

theorem model_P (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) :
    (branchModel b s zF zH u).P = Pure.Pn b s u := by
  simp only [Model.P, branchModel, Pure.Pn, vCell]
  have h : √2 ≠ 0 := by positivity
  simp only [Bool.false_eq_true, ite_false]
  field_simp

theorem model_HF (hb : 1 < b) (hs : 5 ≤ s) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) {z : ℝ}
    (hz : 0 < z) : (branchModel b s zF zH u).HF z = HF b s u z := by
  rw [Pure.HF_eq hb (by linarith) hz, ← Branch.H2_eq_HF _ hz, model_W, model_P,
    Pure.Pn_eq_Ppow]

theorem model_HH (hb : 1 < b) (hs : 5 ≤ s) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) {z : Pure.R2}
    (hz : z ∈ Pure.Adm) : (branchModel b s zF zH u).HH z.1 z.2 = HH b s u z := by
  rw [Pure.HH_eq hb (by linarith) hz, ← Branch.H2_eq_HH _ hz.1 hz.2.2, model_W, model_P,
    Pure.Pn_eq_Ppow]

/-! ### The box -/

theorem box_small (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 5 ≤ s) : c/s ≤ 1/100 :=
  (div_le_self hc.le (by linarith)).trans hc'

theorem pos_of_box (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 5 ≤ s) {z : ℝ} (hz : |z-1| ≤ c/s) :
    0 < z := by
  have h := box_small hc hc' hs
  linarith [(abs_le.1 hz).1]

theorem mem_box_pair {r x y : ℝ} (hx : |x-1| ≤ r) (hy : |y-1| ≤ r) :
    ((x, y) : Pure.R2) ∈ closedBall 1 r := by
  rw [mem_closedBall, Prod.dist_eq]
  exact max_le (by simpa [Real.dist_eq] using hx) (by simpa [Real.dist_eq] using hy)

theorem adm_of_box (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 5 ≤ s) {z : Pure.R2}
    (hz : z ∈ closedBall 1 (c/s)) : z ∈ Pure.Adm :=
  Pure.box_sub_Adm ((mem_closedBall_iff_norm.1 hz).trans (box_small hc hc' hs))

theorem branchF_near (gF : Good b c C₁ m s 1 (HF b s) zF) (hu : u ∈ Icc 0 (umax b s)) :
    |zF u - 1| ≤ c/s := by
  have h := gF.mem_box hu
  rwa [mem_closedBall, Real.dist_eq] at h

theorem branchH_near (gH : Good b c C₁ m s 1 (HH b s) zH) (hu : u ∈ Icc 0 (umax b s)) :
    |(zH u).1 - 1| ≤ c/s ∧ |(zH u).2 - 1| ≤ c/s := by
  have h := gH.mem_box hu
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at h
  simpa [Real.dist_eq] using h

theorem model_gF (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (zH : ℝ → Pure.R2) (hu : u ∈ Icc 0 (umax b s)) :
    (branchModel b s zF zH u).gF = HF b s u (zF u) :=
  model_HF hb hs zF zH u (pos_of_box hc hc' hs (branchF_near gF hu))

theorem model_gH (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gH : Good b c C₁ m s 1 (HH b s) zH) (zF : ℝ → ℝ) (hu : u ∈ Icc 0 (umax b s)) :
    (branchModel b s zF zH u).gH = HH b s u (zH u) :=
  model_HH hb hs zF zH u (adm_of_box hc hc' hs (gH.mem_box hu))

/-! ### The normalized models -/

/-- The normalized model at every pressure has minimizing spacings in the box. -/
theorem branch_normal (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (gH : Good b c C₁ m s 1 (HH b s) zH) (hp : 0 ≤ p) :
    Normal b s p c (branchLengths (branchPath b s zF zH)) (branchPath b s zF zH) := by
  have hs0 : 0 < s := by linarith
  have hu := Pure.UU_mem hb hs0 hp
  have hu' := Pure.UU_mem_Icc hb hs0 hp
  refine ⟨rfl, rfl, rfl, ⟨hb, show 4 < s by linarith, fun _ => ⟨hu.1.le, hu.2⟩⟩,
    ⟨branchF_near gF hu', (branchH_near gH hu').1, (branchH_near gH hu').2, fun z hz => ?_,
      fun x y hx hy => ?_⟩, Pure.aa_UU_pos hb hs0 hp, ?_, ?_, rfl, rfl, rfl⟩
  · change |z - 1| ≤ c/s at hz
    change (branchModel b s zF zH (UU b s p)).gF ≤ (branchModel b s zF zH (UU b s p)).HF z
    rw [model_gF hb hs hc hc' gF zH hu', model_HF hb hs _ _ _ (pos_of_box hc hc' hs hz)]
    exact gF.min _ hu' (by rwa [mem_closedBall, Real.dist_eq])
  · change |x - 1| ≤ c/s at hx
    change |y - 1| ≤ c/s at hy
    have mem := mem_box_pair hx hy
    change (branchModel b s zF zH (UU b s p)).gH ≤ (branchModel b s zF zH (UU b s p)).HH x y
    rw [model_gH hb hs hc hc' gH zF hu',
      model_HH hb hs zF zH (UU b s p) (z := (x, y)) (adm_of_box hc hc' hs mem)]
    exact gH.min _ hu' mem
  · change UU b s p = b*(aa b s (UU b s p))^((b-1)*s)
    have : b ≠ 0 := by linarith
    rw [Pure.aa_pow hb hs0 hu.1]
    field_simp
  · change p = (branchModel b s zF zH (UU b s p)).P*(aa b s (UU b s p))^(-(b*s)-3)
    rw [model_P]
    exact (Pure.pp_UU hb hs0 hp).symm

/-! ### Regularity -/

/-- At a positive pressure the weight lies strictly inside its range. -/
theorem weight_interior (hb : 1 < b) (hs : 0 < s) (hp : 0 < p) :
    UU b s p ∈ Ioo 0 (umax b s) := by
  refine ⟨(Pure.UU_mem hb hs hp.le).1, ?_⟩
  rw [Pure.UU_lt_iff hb hs hp.le ⟨Pure.umax_pos hb hs.le, le_rfl⟩, Pure.pp_umax]
  exact hp

theorem weight_hasDerivAt (hb : 1 < b) (hs : 0 < s) (hp : 0 < p) :
    ∃ v : ℝ, v < 0 ∧ HasDerivAt (UU b s) v p :=
  ⟨_, inv_lt_zero.2 (Pure.deriv_pp_neg hb hs (Pure.UU_mem hb hs hp.le)),
    (Pure.UU_deriv hb hs hp.le).hasDerivAt (Ici_mem_nhds hp)⟩

/-- The difference of the two minimal enthalpies as a function of the weight. -/
def gapProfile (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (u : ℝ) : ℝ :=
  HF b s u (zF u) - HH b s u (zH u)

theorem gapProfile_deriv (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (gH : Good b c C₁ m s 1 (HH b s) zH)
    (hu : u ∈ Icc 0 (umax b s)) :
    HasDerivWithinAt (gapProfile b s zF zH) (KF s (zF u) - KH s (zH u)) (Icc 0 (umax b s)) u :=
  (Pure.fam_F.value_deriv hb hc hc' (by linarith) hm gF hu).sub
    (Pure.fam_H.value_deriv hb hc hc' (by linarith) hm gH hu)

theorem gap_eq_profile (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (gH : Good b c C₁ m s 1 (HH b s) zH) (hp : 0 ≤ p) :
    (branchPath b s zF zH).gap p = gapProfile b s zF zH (UU b s p) := by
  have hu := Pure.UU_mem_Icc hb (by linarith : 0 < s) hp
  change (branchModel b s zF zH (UU b s p)).gF - (branchModel b s zF zH (UU b s p)).gH = _
  rw [model_gF hb hs hc hc' gF zH hu, model_gH hb hs hc hc' gH zF hu, gapProfile]

/-- The minimal FCC enthalpy in physical units. -/
theorem pathF_eq (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (zH : ℝ → Pure.R2) (hp : 0 ≤ p) :
    Differentiation.F b s (branchPath b s zF zH) p = phys volF SF b s p (yy b s zF p) := by
  have hs0 : 0 < s := by linarith
  have hu := Pure.UU_mem_Icc hb hs0 hp
  have ha := Pure.aa_UU_pos hb hs0 hp
  rw [yy, Pure.fam_F.scaling_UU hb hs0 hp (pos_of_box hc hc' hs (branchF_near gF hu))]
  change (branchModel b s zF zH (UU b s p)).gF/(aa b s (UU b s p))^(b*s) = _
  rw [model_gF hb hs hc hc' gF zH hu, Real.rpow_neg ha.le, div_eq_inv_mul]
  rfl

/-- The minimal HCP enthalpy in physical units. -/
theorem pathH_eq (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gH : Good b c C₁ m s 1 (HH b s) zH) (zF : ℝ → ℝ) (hp : 0 ≤ p) :
    Differentiation.H b s (branchPath b s zF zH) p = phys volH SH b s p (yy b s zH p) := by
  have hs0 : 0 < s := by linarith
  have hu := Pure.UU_mem_Icc hb hs0 hp
  have ha := Pure.aa_UU_pos hb hs0 hp
  rw [yy, Pure.fam_H.scaling_UU hb hs0 hp (adm_of_box hc hc' hs (gH.mem_box hu))]
  change (branchModel b s zF zH (UU b s p)).gH/(aa b s (UU b s p))^(b*s) = _
  rw [model_gH hb hs hc hc' gH zF hu, Real.rpow_neg ha.le, div_eq_inv_mul]
  rfl

theorem lengths_vF (b s : ℝ) (zF : ℝ → ℝ) (zH : ℝ → Pure.R2) (p : ℝ) :
    (branchLengths (branchPath b s zF zH)).vF p = volF (yy b s zF p) := rfl

theorem lengths_vH (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gH : Good b c C₁ m s 1 (HH b s) zH) (zF : ℝ → ℝ) (hp : 0 ≤ p) :
    (branchLengths (branchPath b s zF zH)).vH p = volH (yy b s zH p) := by
  have hs0 : 0 < s := by linarith
  have hu := Pure.UU_mem_Icc hb hs0 hp
  rw [yy, Pure.fam_H.vol_smul _ (Pure.aa_UU_pos hb hs0 hp) _
    (adm_of_box hc hc' hs (gH.mem_box hu))]
  change √3/2*(aa b s (UU b s p)*(zH (UU b s p)).1)^2*(aa b s (UU b s p)*
    √((zH (UU b s p)).2^2 - (zH (UU b s p)).1^2/3)) = _
  rw [volH]
  ring

/-- The relaxed crystal at one pressure is a trial crystal at every nearby pressure. -/
theorem trial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {one : E} {vol : E → ℝ} {S : ℝ → E → ℝ} {zq : ℝ → E}
    (hf : Pure.Fam A one vol S) (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hm : 0 < m) (hG : Good b c C₁ m s one (Pure.enth vol S b s) zq) (hp : 0 < p) :
    ∀ᶠ q in 𝓝 p, 0 ≤ q ∧ phys vol S b s q (yy b s zq q) ≤
      phys vol S b s p (yy b s zq p) + (q-p)*vol (yy b s zq p) := by
  have h := hf.local_comparison hb hc hc' (by linarith) hm hG hp.le
  rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds hp)] at h
  filter_upwards [h, lt_mem_nhds hp] with q hq hq0
  refine ⟨hq0.le, ?_⟩
  have h1 := isMinOn_iff.1 (hf.minimizer hb hc hc' (by linarith) hG hq0.le) _ hq.2
  simp only [phys] at h1 ⊢
  linarith

/-- The pure branches have the regularity and the trial inequalities of the analysis. -/
theorem branch_analysis (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (gH : Good b c C₁ m s 1 (HH b s) zH)
    (motion : ∀ u ∈ Icc 0 (umax b s), ∃ z' : Pure.R2,
      HasDerivWithinAt zH z' (Icc 0 (umax b s)) u ∧ 0 < z'.1 ∧ z'.2 < 0) :
    Analysis b s (branchLengths (branchPath b s zF zH)) (branchPath b s zF zH) := by
  have hs0 : 0 < s := by linarith
  have hs3 : 3 < s := by linarith
  have maps : MapsTo (UU b s) (Ici 0) (Icc 0 (umax b s)) := fun p hp =>
    Pure.UU_mem_Icc hb hs0 hp
  have contU := Pure.UU_continuous hb hs0
  refine ⟨rfl, rfl, ?_, ?_, ⟨gapProfile b s zF zH, fun p hp => ⟨?_, ?_⟩⟩, fun p hp => ?_,
    fun p hp => ⟨?_, ?_, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · have h : ContinuousOn (gapProfile b s zF zH) (Icc 0 (umax b s)) := fun u hu =>
      (gapProfile_deriv hb hs hc hc' hm gF gH hu).continuousWithinAt
    exact (h.comp contU maps).congr fun p hp => gap_eq_profile hb hs hc hc' gF gH hp
  · have h : ContinuousOn (fun p => zH (UU b s p)) (Ici 0) :=
      (Pure.branch_continuous_H hb hc hc' hs3 hm gH).comp contU maps
    have h1 : ContinuousOn (fun p => (zH (UU b s p)).1) (Ici 0) :=
      continuous_fst.comp_continuousOn h
    have h2 : ContinuousOn (fun p => (zH (UU b s p)).2) (Ici 0) :=
      continuous_snd.comp_continuousOn h
    have h3 := Pure.aa_UU_continuous hb hs0
    have h4 : ContinuousOn
        (fun p => Model.layer (zH (UU b s p)).1 (zH (UU b s p)).2) (Ici 0) :=
      ((h2.pow 2).sub ((h1.pow 2).div_const 3)).sqrt
    refine (continuousOn_const.mul (h3.mul h4)).div (h3.mul h1) fun p hp => ?_
    exact (mul_pos (Pure.aa_UU_pos hb hs0 hp)
      (pos_of_box hc hc' hs (branchH_near gH (maps hp)).1)).ne'
  · exact gap_eq_profile hb hs hc hc' gF gH hp.le
  · have hu := weight_interior hb hs0 hp
    exact (gapProfile_deriv hb hs hc hc' hm gF gH (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  · obtain ⟨v, hv, dU⟩ := weight_hasDerivAt hb hs0 hp
    have hu := weight_interior hb hs0 hp
    obtain ⟨z', dz, h1, h2⟩ := motion _ (Ioo_subset_Icc_self hu)
    have d := (dz.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).scomp p dU
    refine ⟨v*z'.1, v*z'.2, mul_neg_of_neg_of_pos hv h1, mul_pos_of_neg_of_neg hv h2, ?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p d
    · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p d
  · obtain ⟨v, -, dU⟩ := weight_hasDerivAt hb hs0 hp
    exact ((Pure.hasDerivAt_aa hb hs0 (Pure.UU_mem hb hs0 hp.le).1).comp p dU).differentiableAt
  · have h := (Pure.fam_F.dh_dp hb hc hc' hs3 hm gF hp.le).hasDerivAt (Ici_mem_nhds hp)
    refine (h.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [lt_mem_nhds hp] with q hq using pathF_eq hb hs hc hc' gF zH (le_of_lt hq)
  · have h := (Pure.fam_H.dh_dp hb hc hc' hs3 hm gH hp.le).hasDerivAt (Ici_mem_nhds hp)
    refine (h.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [lt_mem_nhds hp] with q hq using pathH_eq hb hs hc hc' gH zF (le_of_lt hq)
  · filter_upwards [trial Pure.fam_F hb hs hc hc' hm gF hp] with q hq
    rw [pathF_eq hb hs hc hc' gF zH hq.1, pathF_eq hb hs hc hc' gF zH hp.le, lengths_vF]
    exact hq.2
  · filter_upwards [trial Pure.fam_H hb hs hc hc' hm gH hp] with q hq
    rw [pathH_eq hb hs hc hc' gH zF hq.1, pathH_eq hb hs hc hc' gH zF hp.le,
      lengths_vH hb hs hc hc' gH zF hp.le]
    exact hq.2

/-! ### The shell errors -/

theorem mass_eq_BB (b s u : ℝ) : ScaleTerms.mass b s u = BB b s u := rfl

/-- The difference of the two components of the displacement. -/
theorem split_error {C : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hC : 0 ≤ C) (hu : u ∈ Icc 0 (umax b s))
    (h : ‖zH u - 1 - ((u*TT^(-s) - b*TT^(-(b*s)))/(6*s*(b^2-u))) • ((1, -3) : Pure.R2)‖ ≤
      C*BB b s u/s^2) :
    |6*s*(b^2-u)*((zH u).2-(zH u).1) + 4*ScaleTerms.shape b s u| ≤ 12*b^2*C/s*BB b s u := by
  have hs0 : 0 < s := by linarith
  have hB : 0 < BB b s u := Pure.BB_pos hu.1
  have hk : 0 < b^2 - u := by
    have h1 := Pure.umax_lt (s := s) hb hs0
    nlinarith [hu.2]
  have hY : ScaleTerms.shape b s u = u*TT^(-s) - b*TT^(-(b*s)) := rfl
  rw [hY]
  set Y := u*TT^(-s) - b*TT^(-(b*s))
  set k := b^2 - u
  have h1 := (norm_fst_le _).trans h
  have h2 := (norm_snd_le _).trans h
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_one, Prod.snd_one, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Real.norm_eq_abs] at h1 h2
  have e : 6*s*k*((zH u).2-(zH u).1) + 4*Y =
      6*s*k*(((zH u).2 - 1 - Y/(6*s*k)*(-3)) - ((zH u).1 - 1 - Y/(6*s*k)*1)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 6*s*k)]
  have h3 := (abs_sub ((zH u).2 - 1 - Y/(6*s*k)*(-3)) ((zH u).1 - 1 - Y/(6*s*k)*1)).trans
    (add_le_add h2 h1)
  have hk' : k ≤ b^2 := by
    have := hu.1
    simp only [k]
    linarith
  calc _ ≤ 6*s*k*(C*BB b s u/s^2 + C*BB b s u/s^2) := by gcongr
    _ = 12*k*C/s*BB b s u := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The shell errors of the two branches. -/
theorem branch_errors {C₂ C₃ C₄ : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hc : 0 < c) (hc' : c ≤ 1/100)
    (gF : Good b c C₁ m s 1 (HF b s) zF) (gH : Good b c C₁ m s 1 (HH b s) zH)
    (h2 : 0 < C₂) (h3 : 0 < C₃) (h4 : 0 < C₄)
    (gap : ∀ u ∈ Icc 0 (umax b s),
      |HF b s u (zF u) - HH b s u (zH u) - TT^(-s)*(u - Pure.lam b s)| ≤
        C₂*Pure.th^s*TT^(-s)*(u + Pure.lam b s))
    (shape : ∀ u ∈ Icc 0 (umax b s),
      ‖zH u - 1 - ((u*TT^(-s) - b*TT^(-(b*s)))/(6*s*(b^2-u))) • ((1, -3) : Pure.R2)‖ ≤
        C₃*BB b s u/s^2)
    (slope : ∀ u ∈ Icc 0 (umax b s), |TT^s*(KF s (zF u) - KH s (zH u)) - 1| ≤ C₄*Pure.th^s) :
    ScaleTerms.Errors b s ((C₂+C₄)*Pure.th^s + 12*b^2*C₃/s) (branchPath b s zF zH) := by
  have hs0 : 0 < s := by linarith
  have ht : 0 < Pure.th^s := Real.rpow_pos_of_pos Pure.th_pos _
  have hT : 0 < TT^s := Real.rpow_pos_of_pos Pure.TT_pos _
  have e2 : 0 < C₂*Pure.th^s := by positivity
  have e4 : 0 < C₄*Pure.th^s := by positivity
  have e3 : 0 < 12*b^2*C₃/s := by
    have : 0 < b := by linarith
    positivity
  refine ⟨by linarith, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hu := Pure.UU_mem_Icc hb hs0 hp
    have hB : 0 < BB b s (UU b s p) := Pure.BB_pos hu.1
    have h := gap _ hu
    rw [gap_eq_profile hb hs hc hc' gF gH hp, gapProfile]
    change |_ + (branchModel b s zF zH (UU b s p)).W ideal| ≤ _*BB b s (UU b s p)
    rw [model_W]
    change |_ + (TT^(-(b*s)) - UU b s p*TT^(-s))| ≤ _
    have e : TT^(-s)*(UU b s p - Pure.lam b s) = -(TT^(-(b*s)) - UU b s p*TT^(-s)) := by
      rw [mul_sub, Pure.lam_mul]
      ring
    rw [e, sub_neg_eq_add] at h
    refine h.trans ?_
    have e5 : C₂*Pure.th^s*TT^(-s)*(UU b s p + Pure.lam b s) =
        C₂*Pure.th^s*BB b s (UU b s p) := by
      rw [Pure.BB_eq_lam]
      ring
    rw [e5]
    exact mul_le_mul_of_nonneg_right (by linarith) hB.le
  · have hu := Pure.UU_mem_Icc hb hs0 hp
    have hB : 0 < BB b s (UU b s p) := Pure.BB_pos hu.1
    refine (split_error hb hs h3.le hu (shape _ hu)).trans ?_
    change _ ≤ _*BB b s (UU b s p)
    exact mul_le_mul_of_nonneg_right (by linarith) hB.le
  · have hu := Pure.UU_mem_Icc hb hs0 hp.le
    have h := slope _ hu
    change |(KF s (zF (UU b s p)) - KH s (zH (UU b s p)))/TT^(-s) - 1| ≤ _
    rw [Real.rpow_neg Pure.TT_pos.le, div_inv_eq_mul, mul_comm]
    refine h.trans ?_
    linarith

theorem error_tendsto (C B : ℝ) :
    Tendsto (fun s : ℝ => C*Pure.th^s + B/s) atTop (𝓝 0) := by
  have h1 : Pure.th < 1 := by
    rw [Pure.th, Real.sqrt_lt' one_pos]
    norm_num
  have h2 := tendsto_rpow_atTop_of_base_lt_one Pure.th (by linarith [Pure.th_pos]) h1
  have h3 : Tendsto (fun s : ℝ => B/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa using (h2.const_mul C).add h3

/-- Section 3: the two branches for all pressures, for each small box. -/
theorem exists_branches {b : ℝ} (hb : 1 < b) : ∃ box₀ > 0, ∀ box, 0 < box → box ≤ box₀ →
    ∃ (D : ℝ → Branches) (T : ℝ → PathData) (err : ℝ → ℝ), Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ s : ℝ in atTop, Analysis b s (D s) (T s) ∧ ScaleTerms.Errors b s (err s) (T s) ∧
        ∀ p, 0 ≤ p → Normal b s p box (D s) (T s) := by
  obtain ⟨c₁, hc₁, h100, hcb, C₁, m, -, hm, good⟩ := exists_good hb
  refine ⟨c₁, hc₁, fun c hc hle => ?_⟩
  have hc' : c ≤ 1/100 := hle.trans h100
  have hin : Pure.IN2 b c := tails_small hb (hle.trans hcb)
  obtain ⟨s₁, h5, good⟩ := good c hc hle
  obtain ⟨C₂, s₂, h2, gap⟩ := Pure.gap_linear hb hc hin C₁ m
  obtain ⟨C₃, s₃, -, form⟩ := Pure.shape hb hc hc' hm hin C₁
  obtain ⟨C₄, s₄, h4, slope⟩ := Pure.gap_derivative hb hc hc' hm hin C₁
  obtain ⟨_, s₅, -, motion⟩ := Pure.dzH hb hc hc' hm hin C₁
  have pair : ∀ s : ℝ, ∃ (zF : ℝ → ℝ) (zH : ℝ → Pure.R2), s₁ ≤ s →
      Good b c C₁ m s 1 (HF b s) zF ∧ Good b c C₁ m s 1 (HH b s) zH := by
    intro s
    by_cases h : s₁ ≤ s
    · obtain ⟨zF, zH, h1⟩ := good s h
      exact ⟨zF, zH, fun _ => h1⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h' => absurd h' h⟩
  choose zF zH pair using pair
  refine ⟨fun s => branchLengths (branchPath b s (zF s) (zH s)),
    fun s => branchPath b s (zF s) (zH s),
    fun s => (C₂+C₄)*Pure.th^s + 12*b^2*(|C₃|+1)/s, error_tendsto _ _, ?_⟩
  filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop s₂, eventually_ge_atTop s₃,
    eventually_ge_atTop s₄, eventually_ge_atTop s₅] with s k1 k2 k3 k4 k5
  obtain ⟨gF, gH⟩ := pair s k1
  have hs : 5 ≤ s := h5.trans k1
  refine ⟨branch_analysis hb hs hc hc' hm gF gH fun u hu => ?_,
    branch_errors hb hs hc hc' gF gH h2 (by positivity) h4 (gap s k2 _ _ gF gH) (fun u hu => ?_)
      fun u hu => ((slope s k4 _ _ gF gH).2.1 u hu).2,
    fun p hp => branch_normal hb hs hc hc' gF gH hp⟩
  · obtain ⟨z', d, h5, h6, -⟩ := motion s k5 _ gH u hu
    exact ⟨z', d, h5, h6⟩
  · have hB := (Pure.BB_pos (b := b) (s := s) hu.1).le
    refine ((form s k3 _ _ gF gH).1 u hu).1.trans ?_
    gcongr
    linarith [le_abs_self C₃]

end Crystal.Main
