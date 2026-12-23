-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Limits.Crystals
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-! # Volumes of nearest-point cells -/

@[expose] public section
noncomputable section
namespace Crystal.Limits
open Filter Topology MeasureTheory
open scoped Classical Pointwise InnerProductSpace

/-- The points of space for which `x` is a nearest point of `T`. -/
def nearest (T : Set Point) (x : Point) : Set Point := {z | ∀ y ∈ T, dist z x ≤ dist z y}

theorem nearest_closed (T : Set Point) (x : Point) : IsClosed (nearest T x) := by
  have : nearest T x = ⋂ y ∈ T, {z | dist z x ≤ dist z y} := by
    ext z
    simp [nearest]
  rw [this]
  exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)

theorem preserve (h : Point ≃ᵢ Point) : MeasurePreserving h volume volume := by
  have key := (measurePreserving_add_left (volume : Measure Point) (h 0)).comp
    (Motion.rotation h).measurePreserving
  have eq : (h : Point → Point) = (fun z => h 0 + z) ∘ Motion.rotation h := by
    funext z
    change h z = h 0 + Motion.rotation h z
    rw [← Motion.map_sum, zero_add]
  rw [eq]
  exact key

theorem image_volume (h : Point ≃ᵢ Point) (A : Set Point) : volume (h '' A) = volume A := by
  have eq : h '' A = h.symm ⁻¹' A := h.toEquiv.image_eq_preimage_symm A
  rw [eq]
  exact (preserve h.symm).measure_preimage_emb h.symm.toHomeomorph.measurableEmbedding A

theorem unit_volume : volume (ZSpan.fundamentalDomain Tiling.unitBasis) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Tiling.unitBasis volume)]
  simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped

theorem domain_volume (X : Periodic) : volume.real (Tiling.domain X) = X.cellVolume := by
  rw [Tiling.volume_formula, measureReal_def, unit_volume, ENNReal.toReal_one, mul_one]

theorem nearest_exists (X : Periodic) (z : Point) : ∃ p ∈ X.sites, z ∈ nearest X.sites p := by
  obtain ⟨ρ, -, net⟩ := sites_net X
  obtain ⟨a, ha, near⟩ := net z
  have bound {y : Point} (h : dist z y ≤ ρ) : ‖y‖ ≤ ‖z‖ + ρ := by
    have := norm_sub_norm_le y z
    rw [dist_comm, dist_eq_norm] at h
    linarith
  obtain ⟨p, hp, least⟩ := Set.exists_min_image _ (fun y => dist z y)
    (sites_finite X (‖z‖ + ρ)) ⟨a, ha, bound near⟩
  refine ⟨p, hp.1, fun y hy => ?_⟩
  by_cases h : dist z y ≤ ρ
  · exact least y ⟨hy, bound h⟩
  · exact (least a ⟨ha, bound near⟩).trans (near.trans (not_le.mp h).le)

theorem nearest_bounded (X : Periodic) : ∃ ρ : ℝ, 0 < ρ ∧
    nearest X.sites 0 ⊆ Metric.closedBall 0 ρ := by
  obtain ⟨ρ, hr, net⟩ := sites_net X
  refine ⟨ρ, hr, fun z hz => ?_⟩
  obtain ⟨p, hp, near⟩ := net z
  exact (hz p hp).trans near

theorem nearest_transport {T : Set Point} {g : Point ≃ᵢ Point} (hg : g '' T = T) :
    nearest T (g 0) = g '' nearest T 0 := by
  ext z
  constructor
  · intro hz
    refine ⟨g.symm z, fun y hy => ?_, g.apply_symm_apply z⟩
    rw [← g.dist_eq, ← g.dist_eq (g.symm z) y, g.apply_symm_apply]
    exact hz _ (hg ▸ Set.mem_image_of_mem g hy)
  · rintro ⟨w, hw, rfl⟩ y hy
    obtain ⟨u, hu, rfl⟩ : y ∈ g '' T := hg.symm ▸ hy
    rw [g.dist_eq, g.dist_eq]
    exact hw u hu

/-- The cell of a site in a homogeneous crystal has at least the volume per particle. -/
theorem cell_volume {X : Periodic} (hom : homogeneous X.sites) :
    X.volume ≤ volume.real (nearest X.sites 0) := by
  let Z := ⋃ y ∈ X.reps, nearest X.sites y
  let _ := Tiling.count X
  have sum := (ZSpan.isAddFundamentalDomain' (Tiling.basis X) volume).measure_eq_tsum Z
  have cover : Tiling.domain X ⊆ ⋃ v : (Tiling.L X).toAddSubgroup, (v +ᵥ Z) ∩ Tiling.domain X := by
    intro z hz
    obtain ⟨_, ⟨y, hy, j, rfl⟩, near⟩ := nearest_exists X z
    let v : Tiling.L X := ⟨X.shift j, (Tiling.shifts X _).mpr ⟨j, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨v, ⟨z - v.val, Set.mem_iUnion₂.mpr ⟨y, hy, fun q hq => ?_⟩, ?_⟩, hz⟩
    · have h := near _ (Tiling.add_shift hq v)
      rw [dist_eq_norm, dist_eq_norm] at h ⊢
      convert h using 2 <;> (simp only [v]; abel)
    · exact add_sub_cancel v.val z
  have each (y : Point) (hy : y ∈ X.reps) :
      volume (nearest X.sites y) = volume (nearest X.sites 0) := by
    obtain ⟨g, rfl, hg⟩ := hom y (Copies.rep hy)
    rw [nearest_transport hg, image_volume]
  have total : volume (Tiling.domain X) ≤ X.n * volume (nearest X.sites 0) := by
    calc volume (Tiling.domain X) ≤ _ := measure_mono cover
      _ ≤ _ := measure_iUnion_le _
      _ = volume Z := sum.symm
      _ ≤ ∑ y ∈ X.reps, volume (nearest X.sites y) := measure_biUnion_finset_le _ _
      _ = _ := by rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]; rfl
  obtain ⟨ρ, -, sub⟩ := nearest_bounded X
  have fin : volume (nearest X.sites 0) ≠ ⊤ :=
    (Metric.isBounded_closedBall.subset sub).measure_lt_top.ne
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) total
  rw [← measureReal_def, domain_volume, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Periodic.volume, div_le_iff₀ X.n_pos, mul_comm]
  exact real

/-- A slightly shrunk crystal cell stays nearest to the origin when the other points move a
little. -/
theorem shrunk_nearest {w p q : Point} {ρ δ t ε : ℝ} (hd : 0 < δ) (ht : 0 < t) (ht' : t < 1)
    (hw : ‖w‖ ≤ ρ) (hp : δ ≤ ‖p‖) (closer : ‖w‖ ≤ ‖w - p‖) (move : ‖q - p‖ ≤ ε)
    (h₁ : 4 * ρ * ε ≤ t * δ ^ 2) (h₂ : 4 * ε ≤ t * δ) :
    ‖(1 - t) • w‖ ≤ ‖(1 - t) • w - q‖ := by
  have hr : 0 ≤ ρ := (norm_nonneg w).trans hw
  have he : 0 ≤ ε := (norm_nonneg _).trans move
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have sq := pow_le_pow_left₀ (norm_nonneg w) closer 2
  rw [norm_sub_sq_real] at sq
  rw [norm_sub_sq_real, real_inner_smul_left]
  have split : ⟪w, q⟫_ℝ = ⟪w, p⟫_ℝ + ⟪w, q - p⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
  have cross : ⟪w, q - p⟫_ℝ ≤ ρ * ε :=
    (real_inner_le_norm w (q - p)).trans (mul_le_mul hw move (norm_nonneg _) hr)
  have low : ‖p‖ - ε ≤ ‖q‖ := by
    have := norm_sub_norm_le p q
    rw [norm_sub_rev] at this
    linarith
  have small : ε ≤ ‖p‖ := by nlinarith
  have sq' : ‖p‖ ^ 2 - 2 * ε * ‖p‖ ≤ ‖q‖ ^ 2 := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr small) low 2
    nlinarith [sq_nonneg ε]
  have g₁ : 4 * ρ * ε ≤ t * ‖p‖ ^ 2 :=
    h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hp 2) ht.le)
  have g₂ : 4 * ε * ‖p‖ ≤ t * ‖p‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left hp ht.le))
      (norm_nonneg p)
    linarith
  have inner : ⟪w, q⟫_ℝ ≤ ‖p‖ ^ 2 / 2 + ρ * ε := by rw [split]; linarith
  have scaled := mul_le_mul_of_nonneg_left inner (sub_pos.mpr ht').le
  have loss : 0 ≤ t * (ρ * ε) := by positivity
  nlinarith

/-- The cell of a matched site, cut off at the observation radius, has almost the volume per
particle of the crystal. -/
theorem matched_cell {X : Periodic} (hom : homogeneous X.sites) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ →
      ∀ (S : Finset Point) (x : Point), x ∈ S → matchesAt S x X.sites R ε →
        X.volume - η ≤ volume.real (Metric.closedBall x R ∩ nearest S x) := by
  obtain ⟨ρ, hr, sub⟩ := nearest_bounded X
  obtain ⟨δ, hd, apart⟩ := sites_gap X
  let v := volume.real (nearest X.sites 0)
  have hv : 0 ≤ v := measureReal_nonneg
  let t := η / (3 * (v + η))
  have ht : 0 < t := by positivity
  have ht' : t < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have loss : 3 * t * v ≤ η := by
    have : 3 * t * v = η * v / (v + η) := by simp only [t]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨2 * ρ, by positivity, fun R hR =>
    ⟨min (t * δ ^ 2 / (4 * ρ)) (t * δ / 4), by positivity, fun ε hε S x hx m => ?_⟩⟩
  obtain ⟨he₁, he₂⟩ := le_min_iff.mp hε
  rw [le_div_iff₀ (by positivity)] at he₁ he₂
  obtain ⟨h, g, h0, g0, inj, close, -⟩ := localForm hom hx (by linarith) m
  have inside : h '' ((1 - t) • nearest X.sites 0) ⊆ Metric.closedBall x R ∩ nearest S x := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.mp (sub hw)
    have hz : ‖(1 - t) • w‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]
    change h ((1 - t) • w) ∈ _
    constructor
    · rw [Metric.mem_closedBall, ← h0, h.dist_eq, dist_zero_right]
      linarith
    · intro y hy
      obtain ⟨q, rfl⟩ := h.surjective y
      rw [← h0, h.dist_eq, h.dist_eq, dist_zero_right, dist_eq_norm]
      by_cases far : ‖q‖ ≤ R
      · by_cases zero : q = 0
        · rw [zero, sub_zero]
        obtain ⟨site, moved⟩ := close q hy far
        have ne : g q ≠ 0 := fun eq => zero (inj ⟨hy, far⟩
          ⟨by rw [h0]; exact hx, by rw [norm_zero]; linarith⟩ (eq.trans g0.symm))
        have near := hw _ site
        rw [dist_zero_right, dist_eq_norm] at near
        rw [dist_eq_norm] at moved
        exact shrunk_nearest hd ht ht' hw' (apart _ site ne) near moved.le
          (by linarith) (by linarith)
      · have := norm_sub_norm_le q ((1 - t) • w)
        rw [norm_sub_rev] at this
        linarith
  have fin : volume (Metric.closedBall x R ∩ nearest S x) ≠ ⊤ :=
    (Metric.isBounded_closedBall.subset Set.inter_subset_left).measure_lt_top.ne
  have size : volume.real (h '' ((1 - t) • nearest X.sites 0)) = (1 - t) ^ 3 * v := by
    rw [measureReal_def, image_volume, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (by linarith) 3)]
    rfl
  have mono := measureReal_mono inside fin
  rw [size] at mono
  have cube : 1 - 3 * t ≤ (1 - t) ^ 3 := by nlinarith [sq_nonneg t]
  have := mul_le_mul_of_nonneg_right cube hv
  have base := cell_volume hom
  change X.volume ≤ v at base
  linarith

theorem box_volume {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    volume {z : Point | ∀ i, z i ∈ Set.Icc (-R) (L + R)} = ENNReal.ofReal ((L + 2 * R) ^ 3) := by
  have eq : {z : Point | ∀ i, z i ∈ Set.Icc (-R) (L + R)} =
      (WithLp.ofLp : Point → Fin 3 → ℝ) ⁻¹' Set.Icc (fun _ => -R) (fun _ => L + R) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact forall_and
  rw [eq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring

/-- The cut-off cells of a finite set in a cube fit into the enlarged cube. -/
theorem cells_fit {S : Finset Point} {L R : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hS : (S : Set Point) ⊆ cube L) :
    ∑ x ∈ S, volume.real (Metric.closedBall x R ∩ nearest S x) ≤ (L + 2 * R) ^ 3 := by
  let cell (x : Point) := Metric.closedBall x R ∩ nearest S x
  have apart : Set.Pairwise (S : Set Point) (Function.onFun (AEDisjoint volume) cell) := by
    intro x hx y hy hne
    have null : volume (AffineSubspace.perpBisector x y : Set Point) = 0 :=
      Measure.addHaar_affineSubspace _ _ (AffineSubspace.perpBisector_eq_top.not.mpr hne)
    refine measure_mono_null ?_ null
    rintro z ⟨⟨-, h₁⟩, -, h₂⟩
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm (h₁ y hy) (h₂ x hx))
  have meas (x : Point) : MeasurableSet (cell x) :=
    (Metric.isClosed_closedBall.inter (nearest_closed _ _)).measurableSet
  have union := measure_biUnion_finset₀ apart fun x _ => (meas x).nullMeasurableSet
  have inside : (⋃ x ∈ S, cell x) ⊆ {z : Point | ∀ i, z i ∈ Set.Icc (-R) (L + R)} := by
    intro z hz i
    obtain ⟨x, hx, hzx, -⟩ := Set.mem_iUnion₂.mp hz
    have near := (PiLp.dist_apply_le z x i).trans hzx
    rw [Real.dist_eq, abs_le] at near
    have box := hS hx i
    exact ⟨by linarith [box.1], by linarith [box.2]⟩
  have le := measure_mono (μ := volume) inside
  rw [union, box_volume hR hL] at le
  have fin (x : Point) (_ : x ∈ S) : volume (cell x) ≠ ⊤ :=
    (Metric.isBounded_closedBall.subset Set.inter_subset_left).measure_lt_top.ne
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_sum fin, ENNReal.toReal_ofReal (by positivity)] at real
  exact real

end Crystal.Limits
