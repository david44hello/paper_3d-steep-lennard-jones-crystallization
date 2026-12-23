-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All

/-!
# The part of a ball between two planes

The volume of the intersection of the unit ball with two half-spaces through its center is
proportional to the angle between their boundary planes.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- The volume inside the unit ball. -/
def inBall : Measure Point := volume.restrict (Metric.ball 0 1)

/-- The open half-space with a given inner normal. -/
def half (n : Point) : Set Point := {x | 0 < ⟪n, x⟫}

instance : IsFiniteMeasure inBall := by
  unfold inBall
  exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem half_measurable (n : Point) : MeasurableSet (half n) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-! ### Half-spaces in the ball -/

theorem inBall_univ : inBall.real univ = 4 * Real.pi / 3 := by
  rw [inBall, measureReal_restrict_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem inBall_neg {S : Set Point} (hS : MeasurableSet S) :
    inBall.real (Neg.neg ⁻¹' S) = inBall.real S := by
  have h := (Measure.measurePreserving_neg (volume : Measure Point)).restrict_preimage
    (s := Metric.ball 0 1) measurableSet_ball
  have ball : Neg.neg ⁻¹' Metric.ball (0 : Point) 1 = Metric.ball 0 1 := by
    ext x
    simp
  rw [ball] at h
  exact congrArg ENNReal.toReal (h.measure_preimage hS.nullMeasurableSet)

theorem inBall_plane {n : Point} (hn : n ≠ 0) : inBall {x | ⟪n, x⟫ = 0} = 0 := by
  refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
  have := Measure.addHaar_submodule (volume : Measure Point) (innerₛₗ ℝ n).ker (fun top => by
    have : n ∈ (innerₛₗ ℝ n).ker := top ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at this
    exact hn this)
  exact this

/-- A plane through the center splits every set. -/
theorem inBall_split {n : Point} (hn : n ≠ 0) (S : Set Point) :
    inBall.real S = inBall.real (S ∩ half n) + inBall.real (S ∩ half (-n)) := by
  rw [← measureReal_inter_add_sdiff (half_measurable n)]
  congr 1
  refine measureReal_congr ?_
  have := measure_eq_zero_iff_ae_notMem.mp (inBall_plane hn)
  filter_upwards [this] with x hx
  refine propext (and_congr_right fun _ => ?_)
  change ¬ (0 < ⟪n, x⟫) ↔ 0 < ⟪-n, x⟫
  rw [inner_neg_left, Left.neg_pos_iff, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hx, le_of_lt⟩

theorem inBall_half {n : Point} (hn : n ≠ 0) : inBall.real (half n) = 2 * Real.pi / 3 := by
  have split := inBall_split hn univ
  have flip : Neg.neg ⁻¹' half n = half (-n) := by
    ext x
    simp [half]
  rw [univ_inter, univ_inter, ← flip, inBall_neg (half_measurable n), inBall_univ] at split
  linarith only [split]

/-! ### Sectors of the plane -/

/-- The points of the plane on the positive side of two lines through the origin. -/
def sector (θ : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < Real.cos θ * z.re + Real.sin θ * z.im}

theorem sector_measurable (θ : ℝ) : MeasurableSet (sector θ) := by
  have h₁ : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h₂ : IsOpen {z : ℂ | 0 < Real.cos θ * z.re + Real.sin θ * z.im} :=
    isOpen_lt continuous_const ((continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im))
  exact (h₁.inter h₂).measurableSet

/-- A sector in polar coordinates. -/
theorem polar_mem_sector {θ r φ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) (hr : 0 < r)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.polarCoord.symm (r, φ) ∈ sector θ ↔ φ ∈ Ioo (θ - Real.pi / 2) (Real.pi / 2) := by
  have re : (Complex.polarCoord.symm (r, φ)).re = r * Real.cos φ := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have im : (Complex.polarCoord.symm (r, φ)).im = r * Real.sin φ := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have combine : Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
      r * Real.cos (φ - θ) := by
    rw [Real.cos_sub]
    ring
  change (0 < _ ∧ 0 < _) ↔ _
  rw [re, im, combine, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨h₁, h₂⟩
    have upper : φ < Real.pi / 2 := by
      by_contra not
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp not)
        (by linarith only [hφ.2, Real.pi_pos])
      linarith only [this, h₁]
    refine ⟨?_, upper⟩
    by_contra not
    have low : -(Real.pi / 2) < φ := by
      by_contra not'
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -φ)
        (by linarith only [not_lt.mp not']) (by linarith only [hφ.1, Real.pi_pos])
      rw [Real.cos_neg] at this
      linarith only [this, h₁]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(φ - θ))
      (by linarith only [not_lt.mp not]) (by linarith only [low, hπ])
    rw [Real.cos_neg] at this
    linarith only [this, h₂]
  · rintro ⟨h₁, h₂⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith only [h₁, h₀], h₂⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [h₁], by linarith only [h₂, h₀]⟩⟩

/-- The integral of a radial function over a sector is proportional to the angle. -/
theorem lintegral_sector {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z in sector θ, g ‖z‖ =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r) * ENNReal.ofReal (Real.pi - θ) := by
  rw [← lintegral_indicator (sector_measurable θ), ← Complex.lintegral_comp_polarCoord_symm]
  have eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (sector θ).indicator (fun z => g ‖z‖) (Complex.polarCoord.symm p) =
        ENNReal.ofReal p.1 * g p.1 *
          (Ioo (θ - Real.pi / 2) (Real.pi / 2)).indicator (fun _ => 1) p.2 := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    have hr : 0 < r := hr
    have mem := polar_mem_sector h₀ hπ hr hφ
    by_cases h : φ ∈ Ioo (θ - Real.pi / 2) (Real.pi / 2)
    · rw [indicator_of_mem (mem.mpr h), indicator_of_mem h, Complex.norm_polarCoord_symm,
        abs_of_pos hr, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem (fun h' => h (mem.mp h')), indicator_of_notMem h, smul_zero,
        mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet eq]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r => ENNReal.ofReal r * g r) (by fun_prop)
      ((measurable_const.indicator measurableSet_Ioo).aemeasurable),
    lintegral_indicator measurableSet_Ioo, setLIntegral_one,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr, Real.volume_Ioo]
  · congr 2
    ring
  · exact Ioo_subset_Ioo (by linarith only [h₀, Real.pi_pos]) (by linarith only [Real.pi_pos])

/-! ### Wedges of the ball -/

/-- Cylindrical coordinates along an orthonormal basis. -/
def cylinder (b : OrthonormalBasis (Fin 3) ℝ Point) (x : Point) : ℝ × ℂ :=
  (⟪b 2, x⟫, ⟨⟪b 0, x⟫, ⟪b 1, x⟫⟩)

theorem cylinder_preserving (b : OrthonormalBasis (Fin 3) ℝ Point) :
    MeasurePreserving (cylinder b) := by
  have h₁ := b.measurePreserving_repr
  have h₂ := PiLp.volume_preserving_ofLp (Fin 3)
  have h₃ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h₄ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    Complex.volume_preserving_equiv_pi.symm
  convert h₄.comp (h₃.comp (h₂.comp h₁)) using 1
  funext x
  refine Prod.ext ?_ ?_
  · exact (b.repr_apply_apply x 2).symm
  · refine Complex.ext ?_ ?_
    · simp [cylinder, Fin.removeNth, Fin.succAbove, b.repr_apply_apply]
    · simp [cylinder, Fin.removeNth, Fin.succAbove, b.repr_apply_apply]

/-- The square of the distance from the center in cylindrical coordinates. -/
theorem cylinder_norm (b : OrthonormalBasis (Fin 3) ℝ Point) (x : Point) :
    ‖x‖ ^ 2 = (cylinder b x).1 ^ 2 + ‖(cylinder b x).2‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right x, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [cylinder, Real.norm_eq_abs, sq_abs]
  ring

/-- The length of the chord of the ball over a point of the plane. -/
def chord (r : ℝ) : ℝ≥0∞ := volume {t : ℝ | t ^ 2 + r ^ 2 < 1}

theorem disk_measurable : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

theorem chord_measurable : Measurable chord := measurable_measure_prodMk_right disk_measurable

theorem inBall_sector (b : OrthonormalBasis (Fin 3) ℝ Point) {θ : ℝ} (h₀ : 0 ≤ θ)
    (hπ : θ ≤ Real.pi) :
    inBall (half (b 0) ∩ half (Real.cos θ • b 0 + Real.sin θ • b 1)) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * chord r) * ENNReal.ofReal (Real.pi - θ) := by
  rw [← lintegral_sector h₀ hπ chord_measurable]
  set T : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} ∩ Prod.snd ⁻¹' sector θ with hT
  have meas : MeasurableSet T := by
    refine MeasurableSet.inter ?_ (measurable_snd (sector_measurable θ))
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have eq : (half (b 0) ∩ half (Real.cos θ • b 0 + Real.sin θ • b 1)) ∩ Metric.ball 0 1 =
      cylinder b ⁻¹' T := by
    ext x
    have norm : x ∈ Metric.ball (0 : Point) 1 ↔ ‖x‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff, sq_lt_one_iff₀ (norm_nonneg x)]
    rw [mem_inter_iff, norm, cylinder_norm b x, and_comm]
    refine and_congr_right fun _ => ?_
    change (0 < _ ∧ 0 < _) ↔ (0 < _ ∧ 0 < _)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rfl
  rw [inBall, Measure.restrict_apply ((half_measurable _).inter (half_measurable _)), eq,
    (cylinder_preserving b).measure_preimage meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm meas, ← lintegral_indicator (sector_measurable θ)]
  refine lintegral_congr fun z => ?_
  by_cases h : z ∈ sector θ
  · rw [indicator_of_mem h]
    unfold chord
    congr 1
    ext t
    exact and_iff_left h
  · rw [indicator_of_notMem h]
    refine measure_mono_null (t := ∅) (fun t ht => h ht.2) measure_empty

theorem half_smul {s : ℝ} (hs : 0 < s) (n : Point) : half (s • n) = half n := by
  ext x
  change 0 < ⟪s • n, x⟫ ↔ 0 < ⟪n, x⟫
  rw [real_inner_smul_left, mul_pos_iff_of_pos_left hs]

/-- Two independent directions in an orthonormal basis. -/
theorem exists_wedge_basis {m n : Point} (hm : m ≠ 0) (hn : n ≠ 0)
    (hs : 0 < Real.sin (InnerProductGeometry.angle m n)) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Point, m = ‖m‖ • b 0 ∧
      n = ‖n‖ • (Real.cos (InnerProductGeometry.angle m n) • b 0 +
        Real.sin (InnerProductGeometry.angle m n) • b 1) := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hn' : 0 < ‖n‖ := norm_pos_iff.mpr hn
  set c := Real.cos (InnerProductGeometry.angle m n) with hc
  set s := Real.sin (InnerProductGeometry.angle m n) with hsdef
  have inner : ⟪m, n⟫ = c * (‖m‖ * ‖n‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm m n).symm
  have unit : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set e₀ : Point := ‖m‖⁻¹ • m with he₀
  set e₁ : Point := s⁻¹ • (‖n‖⁻¹ • n - c • e₀) with he₁
  have n₀ : ⟪e₀, e₀⟫ = 1 := by
    rw [he₀, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have cross : ⟪e₀, ‖n‖⁻¹ • n⟫ = c := by
    rw [he₀, real_inner_smul_left, real_inner_smul_right, inner]
    field_simp
  have nn : ⟪‖n‖⁻¹ • n, ‖n‖⁻¹ • n⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have o : ⟪e₀, e₁⟫ = 0 := by
    rw [he₁, real_inner_smul_right, inner_sub_right, cross, real_inner_smul_right, n₀, mul_one,
      sub_self, mul_zero]
  have n₁ : ⟪e₁, e₁⟫ = 1 := by
    have expand : ⟪‖n‖⁻¹ • n - c • e₀, ‖n‖⁻¹ • n - c • e₀⟫ = s ^ 2 := by
      have cross' := (real_inner_comm e₀ (‖n‖⁻¹ • n)).trans cross
      rw [inner_sub_left, inner_sub_right, inner_sub_right, nn,
        real_inner_smul_right (‖n‖⁻¹ • n) e₀ c, real_inner_smul_left e₀ _ c,
        real_inner_smul_left e₀ _ c, real_inner_smul_right e₀ e₀ c, n₀, cross, cross']
      linarith only [unit]
    rw [he₁, real_inner_smul_left, real_inner_smul_right, expand]
    field_simp
  have norm_one {e : Point} (h : ⟪e, e⟫ = 1) : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).mp h
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := Point) (ι := Fin 3) (by simp) (v := ![e₀, e₁, 0]) (s := {0, 1}) (by
      constructor
      · rintro ⟨i, rfl | rfl⟩
        · exact norm_one n₀
        · exact norm_one n₁
      · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ ne
        · exact absurd rfl ne
        · exact o
        · exact (real_inner_comm _ _).trans o
        · exact absurd rfl ne)
  have b₀ : b 0 = e₀ := hb 0 (by simp)
  have b₁ : b 1 = e₁ := hb 1 (by simp)
  refine ⟨b, ?_, ?_⟩
  · rw [b₀, he₀, smul_inv_smul₀ hm'.ne']
  · rw [b₀, b₁, he₁, smul_inv_smul₀ hs.ne', add_sub_cancel, smul_inv_smul₀ hn'.ne']

/-- The part of the unit ball between two planes through its center. -/
theorem inBall_wedge {m n : Point} (hm : m ≠ 0) (hn : n ≠ 0)
    (hs : 0 < Real.sin (InnerProductGeometry.angle m n)) :
    inBall.real (half m ∩ half n) =
      2 / 3 * (Real.pi - InnerProductGeometry.angle m n) := by
  obtain ⟨b, h₀, h₁⟩ := exists_wedge_basis hm hn hs
  have a₀ := InnerProductGeometry.angle_nonneg m n
  have a₁ := InnerProductGeometry.angle_le_pi m n
  have e₀ : half m = half (b 0) := by
    rw [h₀, half_smul (norm_pos_iff.mpr hm)]
  have e₁ : half n = half (Real.cos (InnerProductGeometry.angle m n) • b 0 +
      Real.sin (InnerProductGeometry.angle m n) • b 1) := by
    conv_lhs => rw [h₁, half_smul (norm_pos_iff.mpr hn)]
  have general := congrArg ENNReal.toReal (inBall_sector b a₀ a₁)
  have flat := congrArg ENNReal.toReal (inBall_sector b le_rfl Real.pi_pos.le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [a₁])] at general
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [Real.pi_pos]), Real.cos_zero,
    Real.sin_zero, one_smul, zero_smul, add_zero, inter_self, sub_zero] at flat
  have whole := (inBall_half (b.toBasis.ne_zero 0)).symm.trans
    ((congrArg (fun x => inBall.real (half x)) (b.coe_toBasis ▸ rfl)).trans flat)
  rw [e₀, e₁]
  refine general.trans ?_
  congr 1
  have := mul_right_cancel₀ (b := Real.pi) Real.pi_ne_zero
    (whole.symm.trans (by ring : 2 * Real.pi / 3 = 2 / 3 * Real.pi))
  exact this

end Crystal.Volume
