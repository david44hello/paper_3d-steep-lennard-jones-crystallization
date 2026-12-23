-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.TetVolume

/-! The part of a nearly regular cell that is nearest to one vertex has almost the same volume for
all vertices, with an error linear in the displacement of the vertices. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace Pointwise

/-- The part of the hull of the points `p` in which `p i` is a nearest point of the family. -/
def shareL {ι : Type*} (p : ι → E3) (i : ι) : Set E3 :=
  {z ∈ convexHull ℝ (range p) | ∀ j, dist z (p i) ≤ dist z (p j)}

namespace Share
open TetVol

/-- Cells centred at the origin, with vertices at mutual distance at least one, whose symmetries
act transitively on the vertices. Small balls around the points halfway to the vertices lie in
the cell. -/
structure GoodCell {ι : Type*} [Fintype ι] (q : ι → E3) : Prop where
  norm_le : ∀ i, ‖q i‖ ≤ 71 / 100
  norm_eq : ∀ i j, ‖q i‖ = ‖q j‖
  sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)
  ball : ∀ i, closedBall ((1 / 2 : ℝ) • q i) (1 / 10) ⊆ convexHull ℝ (range q)
  symm : ∀ i j, ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm ι, (∀ k, e (q k) = q (π k)) ∧ π i = j
  small : volume.real (convexHull ℝ (range q)) ≤ 9 / 100 * Fintype.card ι

section General
variable {ι : Type*} {p q : ι → E3}

/-- The difference of two squared distances is affine along segments. -/
theorem bisector_comb (z ξ a b : E3) (t : ℝ) :
    ‖(1 - t) • z + t • ξ - a‖ ^ 2 - ‖(1 - t) • z + t • ξ - b‖ ^ 2 =
      (1 - t) * (‖z - a‖ ^ 2 - ‖z - b‖ ^ 2) + t * (‖ξ - a‖ ^ 2 - ‖ξ - b‖ ^ 2) := by
  simp only [norm_sub_sq_real, inner_add_left, real_inner_smul_left]
  ring

/-- Squared distances to two nearby points are close. -/
theorem sq_dist_close {z a b : E3} {η : ℝ} (hz : ‖z‖ ≤ 3 / 4) (ha : ‖a‖ ≤ 3 / 4)
    (hb : ‖b‖ ≤ 3 / 4) (hab : dist a b ≤ η) : |‖z - a‖ ^ 2 - ‖z - b‖ ^ 2| ≤ 3 * η := by
  have h1 : |‖z - a‖ - ‖z - b‖| ≤ η := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rwa [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  have h2 : ‖z - a‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by linarith)
  have h3 : ‖z - b‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖z - a‖ ^ 2 - ‖z - b‖ ^ 2 = (‖z - a‖ - ‖z - b‖) * (‖z - a‖ + ‖z - b‖) := by ring
  rw [h4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z - a‖ + ‖z - b‖)]
  have h5 : 0 ≤ η := (abs_nonneg _).trans h1
  nlinarith [mul_le_mul h1 (by linarith : ‖z - a‖ + ‖z - b‖ ≤ 3) (by positivity) h5]

/-- A hull moves by no more than its vertices do. -/
theorem hull_close {η : ℝ} (h : ∀ j, dist (p j) (q j) ≤ η) {z : E3}
    (hz : z ∈ convexHull ℝ (range p)) : ∃ z₀ ∈ convexHull ℝ (range q), ‖z - z₀‖ ≤ η := by
  have hc : Convex ℝ (convexHull ℝ (range q) + closedBall (0 : E3) η) :=
    (convex_convexHull ℝ _).add (convex_closedBall 0 η)
  have hs : range p ⊆ convexHull ℝ (range q) + closedBall (0 : E3) η := by
    rintro _ ⟨j, rfl⟩
    refine ⟨q j, subset_convexHull ℝ _ ⟨j, rfl⟩, p j - q j, ?_, by simp⟩
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact h j
  obtain ⟨x, hx, y, hy, rfl⟩ := convexHull_min hs hc hz
  exact ⟨x, hx, by simpa using hy⟩

theorem hull_norm_le {R : ℝ} (h : ∀ j, ‖p j‖ ≤ R) {z : E3} (hz : z ∈ convexHull ℝ (range p)) :
    ‖z‖ ≤ R := by
  have hs : range p ⊆ closedBall (0 : E3) R := by
    rintro _ ⟨j, rfl⟩; simpa using h j
  simpa using convexHull_min hs (convex_closedBall 0 R) hz

/-- Shrinking the share of one family towards a point deep inside the share of a second, nearby
family moves it into the latter share. -/
theorem share_shrink {i : ι} {ξ : E3} {r c η t : ℝ} (hp : ∀ j, ‖p j‖ ≤ 3 / 4)
    (hq : ∀ j, ‖q j‖ ≤ 3 / 4) (h : ∀ j, dist (p j) (q j) ≤ η)
    (hb : closedBall ξ r ⊆ convexHull ℝ (range q))
    (hc : ∀ j, j ≠ i → c ≤ ‖ξ - q j‖ ^ 2 - ‖ξ - q i‖ ^ 2) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h1 : η ≤ t * r) (h2 : 6 * η ≤ t * c) :
    AffineMap.homothety ξ (1 - t) '' shareL p i ⊆ shareL q i := by
  have hη : 0 ≤ η := dist_nonneg.trans (h i)
  rintro _ ⟨z, ⟨hz, hzj⟩, rfl⟩
  have hform : AffineMap.homothety ξ (1 - t) z = (1 - t) • z + t • ξ := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
  rw [hform]
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨z₀, hz₀, hd⟩ := hull_close h hz
    have h3 : ξ + ((1 - t) / t) • (z - z₀) ∈ convexHull ℝ (range q) := by
      apply hb
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_nonneg (by linarith) ht0.le), div_mul_eq_mul_div, div_le_iff₀ ht0]
      nlinarith [norm_nonneg (z - z₀)]
    have h4 := (convex_convexHull ℝ (range q)) hz₀ h3 (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    convert h4 using 1
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne']
    module
  · by_cases hj : j = i
    · rw [hj]
    have hzn := hull_norm_le hp hz
    have e1 := abs_le.1 (sq_dist_close hzn (hp j) (hq j) (h j))
    have e2 := abs_le.1 (sq_dist_close hzn (hp i) (hq i) (h i))
    have e3 : ‖z - p i‖ ^ 2 ≤ ‖z - p j‖ ^ 2 := by
      have := hzj j
      rw [dist_eq_norm, dist_eq_norm] at this
      gcongr
    have e4 := bisector_comb z ξ (q j) (q i) t
    have e5 : -(6 * η) ≤ ‖z - q j‖ ^ 2 - ‖z - q i‖ ^ 2 := by linarith [e1.1, e1.2, e2.1, e2.2]
    have e6 := mul_le_mul_of_nonneg_left e5 (by linarith : 0 ≤ 1 - t)
    have e7 := mul_le_mul_of_nonneg_left (hc j hj) ht0.le
    have e8 : 0 ≤ t * η := mul_nonneg ht0.le hη
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith

/-- If a ball lies in a hull and the vertices move by at most `η`, the ball with radius smaller
by `η` lies in the new hull. -/
theorem ball_perturbed [Finite ι] (i : ι) {ξ : E3} {r η : ℝ} (h : ∀ j, dist (p j) (q j) ≤ η)
    (hb : closedBall ξ r ⊆ convexHull ℝ (range q)) :
    closedBall ξ (r - η) ⊆ convexHull ℝ (range p) := by
  have hη : 0 ≤ η := dist_nonneg.trans (h i)
  intro y hy
  by_contra hyp
  obtain ⟨f, u, hu, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range p))
    ((finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed hyp
  set v : E3 := (InnerProductSpace.toDual ℝ E3).symm f with hv
  have hfv : ∀ x, f x = ⟪v, x⟫_ℝ := fun x => by
    rw [hv, InnerProductSpace.toDual_symm_apply]
  have hv0 : ‖v‖ ≠ 0 := by
    intro h0
    have h1 := hu (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hfv] at h1 hfy
    rw [norm_eq_zero.1 h0, inner_zero_left] at h1 hfy
    linarith
  have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv0.symm
  have hy' : y + (η / ‖v‖) • v ∈ convexHull ℝ (range q) := by
    apply hb
    have h1 : ‖(η / ‖v‖) • v‖ = η := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη hvp.le), div_mul_cancel₀ _ hv0]
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y + (η / ‖v‖) • v - ξ‖ = ‖(y - ξ) + (η / ‖v‖) • v‖ := by congr 1; abel
      _ ≤ ‖y - ξ‖ + ‖(η / ‖v‖) • v‖ := norm_add_le _ _
      _ ≤ r := by rw [h1]; linarith
  obtain ⟨x, hx, hd⟩ := hull_close (fun j => by rw [dist_comm]; exact h j) hy'
  have h2 := hu x hx
  have h3 : ⟪v, y + (η / ‖v‖) • v - x⟫_ℝ ≤ ‖v‖ * η :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd hvp.le)
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
  rw [hfv] at h2 hfy
  have h4 : η / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * η := by field_simp
  linarith

theorem isClosed_shareL [Finite ι] (p : ι → E3) (i : ι) : IsClosed (shareL p i) := by
  have h1 : IsClosed {z : E3 | ∀ j, dist z (p i) ≤ dist z (p j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  exact ((finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed.inter h1

theorem volume_hull_ne_top [Finite ι] (p : ι → E3) : volume (convexHull ℝ (range p)) ≠ ⊤ :=
  ((finite_range p).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

theorem volume_shareL_ne_top [Finite ι] (p : ι → E3) (i : ι) : volume (shareL p i) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ hz => hz.1) (volume_hull_ne_top p)

/-- The shares of distinct vertices fill the hull and overlap in null sets. -/
theorem sum_shareL [Fintype ι] [Nonempty ι] (hp : Function.Injective p) :
    ∑ i, volume.real (shareL p i) = volume.real (convexHull ℝ (range p)) := by
  have hU : convexHull ℝ (range p) = ⋃ i ∈ (Finset.univ : Finset ι), shareL p i := by
    ext z
    simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := Finite.exists_min fun i => dist z (p i)
      exact ⟨i, hz, hi⟩
    · rintro ⟨i, hi⟩; exact hi.1
  rw [hU, measureReal_biUnion_finset₀ ?_
    (fun i _ => (isClosed_shareL p i).measurableSet.nullMeasurableSet)
    (fun i _ => volume_shareL_ne_top p i)]
  intro i _ j _ hij
  have h0 : volume (AffineSubspace.perpBisector (p i) (p j) : Set E3) = 0 :=
    Measure.addHaar_affineSubspace _ _ fun h =>
      hij (hp (AffineSubspace.perpBisector_eq_top.1 h))
  refine measure_mono_null ?_ h0
  rintro z ⟨h1, h2⟩
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.2 (le_antisymm (h1.2 j) (h2.2 i))

/-- A symmetry of the vertex set does not make a share smaller. -/
theorem volume_share_le [Finite ι] (e : E3 ≃ₗᵢ[ℝ] E3) (π : Equiv.Perm ι)
    (he : ∀ k, e (q k) = q (π k)) (i : ι) :
    volume.real (shareL q i) ≤ volume.real (shareL q (π i)) := by
  have hsub : shareL q i ⊆ e ⁻¹' shareL q (π i) := by
    rintro z ⟨hz, hzj⟩
    refine ⟨?_, fun j => ?_⟩
    · have h1 : e z ∈ e.toLinearEquiv.toLinearMap '' convexHull ℝ (range q) := ⟨z, hz, rfl⟩
      rw [LinearMap.image_convexHull] at h1
      refine convexHull_mono ?_ h1
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨π k, (he k).symm⟩
    · have h1 : q j = e (q (π.symm j)) := by rw [he, Equiv.apply_symm_apply]
      rw [← he, h1, e.dist_map, e.dist_map]
      exact hzj _
  have h1 : volume (e ⁻¹' shareL q (π i)) = volume (shareL q (π i)) :=
    e.measurePreserving.measure_preimage (isClosed_shareL q _).measurableSet.nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← h1]
  exact ENNReal.toReal_mono (by rw [h1]; exact volume_shareL_ne_top q _) (measure_mono hsub)

/-- Volumes under the shrinking of `share_shrink`. -/
theorem volume_shrink [Finite ι] {i : ι} {ξ : E3} {t : ℝ} (ht : t ≤ 1)
    (h : AffineMap.homothety ξ (1 - t) '' shareL p i ⊆ shareL q i) :
    (1 - t) ^ 3 * volume.real (shareL p i) ≤ volume.real (shareL q i) := by
  have h1 := ENNReal.toReal_mono (volume_shareL_ne_top q i) (measure_mono (μ := volume) h)
  rw [Measure.addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg (by linarith) 3)] at h1
  exact h1

/-- The numerical step for the upper bound. -/
theorem upper_number {A B t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 8) (hB : B ≤ 9 / 100)
    (h : (1 - t) ^ 3 * A ≤ B) : A ≤ B + t := by
  have hs : 5 / 8 ≤ 1 - t := by linarith
  have h1 : 9 / 100 * (3 - 3 * t + t ^ 2) ≤ (1 - t) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (1 - t)),
      mul_nonneg (sub_nonneg.2 hs) (by linarith : 0 ≤ 1 - t)]
  have h2 : 0 ≤ 3 - 3 * t + t ^ 2 := by nlinarith
  have h3 : B * (3 - 3 * t + t ^ 2) ≤ (1 - t) ^ 3 :=
    (mul_le_mul_of_nonneg_right hB h2).trans h1
  have h4 : B ≤ (1 - t) ^ 3 * (B + t) := by nlinarith [mul_le_mul_of_nonneg_left h3 ht0]
  exact le_of_mul_le_mul_left (h.trans h4) (by positivity)

/-- The numerical step for the lower bound. -/
theorem lower_number {A B η : ℝ} (hη : 0 ≤ η) (hη1 : 20 * η ≤ 1) (hB0 : 0 ≤ B)
    (hB : B ≤ 9 / 100) (h : (1 - 20 * η) ^ 3 * B ≤ A) : B ≤ A + 12 * η := by
  have h1 : 1 - 60 * η ≤ (1 - 20 * η) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg η) (by linarith : 0 ≤ 3 - 20 * η)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hB0, mul_le_mul_of_nonneg_left hB hη]

variable [Fintype ι]

theorem GoodCell.injective (hq : GoodCell q) : Function.Injective q := by
  intro i j hij
  by_contra hne
  have := hq.sep i j hne
  rw [hij, dist_self] at this
  linarith

/-- All shares of a good cell have the same volume. -/
theorem GoodCell.share_eq (hq : GoodCell q) (i : ι) :
    volume.real (shareL q i) = volume.real (convexHull ℝ (range q)) / Fintype.card ι := by
  have : Nonempty ι := ⟨i⟩
  have hle : ∀ i j, volume.real (shareL q i) ≤ volume.real (shareL q j) := by
    intro i j
    obtain ⟨e, π, he, rfl⟩ := hq.symm i j
    exact volume_share_le e π he i
  have h1 := sum_shareL hq.injective
  rw [Finset.sum_congr rfl fun j _ => le_antisymm (hle j i) (hle i j), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h1
  rw [← h1, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

/-- Halfway to a vertex the bisector functions are at least one half. -/
theorem GoodCell.half_gap (hq : GoodCell q) {i j : ι} (hj : j ≠ i) :
    1 / 2 ≤ ‖(1 / 2 : ℝ) • q i - q j‖ ^ 2 - ‖(1 / 2 : ℝ) • q i - q i‖ ^ 2 := by
  have h1 : 1 ≤ ‖q i - q j‖ ^ 2 := by
    have := hq.sep i j hj.symm
    rw [dist_eq_norm] at this
    nlinarith
  rw [norm_sub_sq_real] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [hq.norm_eq j i] at h1 ⊢
  linarith

/-- The share of a vertex in a perturbed good cell, compared with the unperturbed cell. -/
theorem share_reference (hq : GoodCell q) {η : ℝ} (hη : η ≤ 1 / 32)
    (h : ∀ j, dist (p j) (q j) ≤ η) (i : ι) :
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range q)) / Fintype.card ι|
      ≤ 12 * η := by
  rw [← hq.share_eq i]
  have hη0 : 0 ≤ η := dist_nonneg.trans (h i)
  rcases hη0.eq_or_lt with h0 | h0
  · have : p = q := funext fun j => dist_le_zero.1 ((h j).trans h0.symm.le)
    rw [this, ← h0]; simp
  have : Nonempty ι := ⟨i⟩
  have hq' : ∀ j, ‖q j‖ ≤ 3 / 4 := fun j => (hq.norm_le j).trans (by norm_num)
  have hp' : ∀ j, ‖p j‖ ≤ 3 / 4 := fun j => by
    have h1 : ‖p j‖ ≤ ‖q j‖ + ‖p j - q j‖ := by
      simpa using norm_add_le (q j) (p j - q j)
    have h2 := h j
    rw [dist_eq_norm] at h2
    linarith [hq.norm_le j]
  have h' : ∀ j, dist (q j) (p j) ≤ η := fun j => by rw [dist_comm]; exact h j
  set ξ : E3 := (1 / 2 : ℝ) • q i with hξ
  have hξn : ‖ξ‖ ≤ 3 / 4 := by
    rw [hξ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hq.norm_le i, norm_nonneg (q i)]
  have hB : volume.real (shareL q i) ≤ 9 / 100 := by
    rw [hq.share_eq i, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    exact hq.small
  have up := volume_shrink (by linarith) (share_shrink (t := 12 * η) hp' hq' h (hq.ball i)
    (fun j hj => hq.half_gap hj) (by linarith) (by linarith) (by linarith) (by linarith))
  have hgap : ∀ j, j ≠ i → 5 / 16 ≤ ‖ξ - p j‖ ^ 2 - ‖ξ - p i‖ ^ 2 := fun j hj => by
    have e1 := abs_le.1 (sq_dist_close hξn (hp' j) (hq' j) (h j))
    have e2 := abs_le.1 (sq_dist_close hξn (hp' i) (hq' i) (h i))
    have e3 := hq.half_gap hj
    linarith [e1.1, e2.2]
  have low := volume_shrink (by linarith) (share_shrink (t := 20 * η) hq' hp' h'
    (ball_perturbed i h (hq.ball i)) hgap (by linarith) (by linarith) (by nlinarith)
    (by linarith))
  have a1 := upper_number (by linarith) (by linarith) hB up
  have a2 := lower_number hη0 (by linarith) measureReal_nonneg hB low
  rw [abs_le]
  constructor <;> linarith

/-- In a perturbed good cell each vertex has almost the same share of the volume. -/
theorem share_lipschitz (hq : GoodCell q) {η : ℝ} (hη : η ≤ 1 / 32)
    (h : ∀ j, dist (p j) (q j) ≤ η) (i : ι) :
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range p)) / Fintype.card ι|
      ≤ 24 * η := by
  have : Nonempty ι := ⟨i⟩
  have hp : Function.Injective p := by
    intro a b hab
    by_contra hne
    have h1 := hq.sep a b hne
    have h2 := dist_triangle_left (q a) (q b) (p a)
    have h3 := h b
    rw [← hab] at h3
    linarith [h a]
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : |volume.real (convexHull ℝ (range p)) / Fintype.card ι -
      volume.real (convexHull ℝ (range q)) / Fintype.card ι| ≤ 12 * η := by
    rw [← sub_div, abs_div, abs_of_pos hk, div_le_iff₀ hk, ← sum_shareL hp]
    have h1 : ∑ j, volume.real (shareL p j) - volume.real (convexHull ℝ (range q)) =
        ∑ j, (volume.real (shareL p j) -
          volume.real (convexHull ℝ (range q)) / Fintype.card ι) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hk.ne']
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => share_reference hq hη h j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  have h1 := abs_le.1 (share_reference hq hη h i)
  have h2 := abs_le.1 hs
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end General

/-! ### The regular octahedron -/

/-- The circumradius of the octahedron with unit edges. -/
def oc : ℝ := 1 / √2

theorem oc_pos : 0 < oc := by unfold oc; positivity

theorem oc_sq : oc ^ 2 = 1 / 2 := by
  unfold oc; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem octQ_apply (i : Fin 3 × Bool) (k : Fin 3) :
    octQ i k = if k = i.1 then sgn i.2 * oc else 0 := by
  rcases i with ⟨a, b⟩
  cases b <;> by_cases h : k = a <;> simp [octQ, sgn, oc, h]

theorem octQ_eq (i : Fin 3 × Bool) :
    octQ i = EuclideanSpace.single i.1 (sgn i.2 * oc) := by
  ext k
  rw [octQ_apply]
  by_cases h : k = i.1 <;> simp [h]

theorem norm_octQ (i : Fin 3 × Bool) : ‖octQ i‖ = oc := by
  rw [octQ_eq, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos oc_pos]
  rcases sgn_cases i.2 with h | h <;> simp [h]

theorem sum_abs_octQ (i : Fin 3 × Bool) : ∑ k, |octQ i k| = oc := by
  simp only [octQ_apply]
  rw [Finset.sum_eq_single i.1 (fun k _ hk => by simp [hk]) (by simp)]
  rw [ite_eq_left rfl, abs_mul, abs_of_pos oc_pos]
  rcases sgn_cases i.2 with h | h <;> simp [h]

theorem weighted_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → E3) (k : Fin 3) :
    (∑ i, w i • q i) k = ∑ i, w i * q i k := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The regular octahedron is a ball of the sum norm. -/
theorem oct_hull : convexHull ℝ (range octQ) = {z : E3 | ∑ k, |z k| ≤ oc} := by
  have hs := oc_pos
  ext z
  rw [mem_hull_iff]
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    show ∑ k, |(∑ i, w i • octQ i) k| ≤ oc
    calc ∑ k, |(∑ i, w i • octQ i) k| ≤ ∑ k, ∑ i, w i * |octQ i k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [weighted_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]
      _ = ∑ i, w i * ∑ k, |octQ i k| := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = oc := by simp only [sum_abs_octQ, ← Finset.sum_mul, hw1, one_mul]
  · intro hz
    have hz' : ∑ k, |z k| ≤ oc := hz
    have h1 : ∀ k, max (z k) 0 + max (-z k) 0 = |z k| := fun k =>
      max_zero_add_max_neg_zero_eq_abs_self _
    have h2 : ∀ k, max (z k) 0 - max (-z k) 0 = z k := fun k =>
      max_zero_sub_max_neg_zero_eq_self _
    refine ⟨fun i => max (sgn i.2 * z i.1) 0 / oc + (1 - (∑ k, |z k|) / oc) / 6,
      fun i => ?_, ?_, ?_⟩
    · have h3 : (∑ k, |z k|) / oc ≤ 1 := (div_le_one hs).2 hz'
      have h4 : 0 ≤ max (sgn i.2 * z i.1) 0 / oc := div_nonneg (le_max_right _ _) hs.le
      dsimp only
      linarith
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, sgn, ite_true,
        Bool.false_eq_true, ite_false, one_mul, neg_mul, ← h1]
      field_simp
      ring
    · ext k
      rw [weighted_apply]
      simp only [octQ_apply, Fintype.sum_prod_type, Fintype.sum_bool, sgn, ite_true,
        Bool.false_eq_true, ite_false, one_mul, neg_mul]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp only [ite_true]
      conv_rhs => rw [← h2 k]
      field_simp
      ring

theorem volume_oct : volume.real (convexHull ℝ (range octQ)) = 4 / 3 * oc ^ 3 := by
  have h : convexHull ℝ (range octQ) =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' {x | ∑ k, |x k| ≤ oc} := oct_hull
  have h1 : 0 ≤ 4 / 3 * oc ^ 3 := by have := oc_pos; positivity
  rw [measureReal_def, h,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,
    volume_cross oc_pos.le, ENNReal.toReal_ofReal h1]

/-- The square of the sum norm is at most three times the square of the Euclidean norm. -/
theorem sum_abs_sq_le (d : E3) : (∑ k, |d k|) ^ 2 ≤ 3 * ‖d‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (|d 0| - |d 1|), sq_nonneg (|d 1| - |d 2|), sq_nonneg (|d 0| - |d 2|),
    sq_abs (d 0), sq_abs (d 1), sq_abs (d 2)]

theorem good_oct : GoodCell octQ where
  norm_le i := by
    rw [norm_octQ]
    nlinarith [oc_sq, oc_pos]
  norm_eq i j := by rw [norm_octQ, norm_octQ]
  sep i j hij := by
    have h1 : ⟪octQ i, octQ j⟫_ℝ ≤ 0 := by
      rw [octQ_eq, octQ_eq, EuclideanSpace.inner_single_left]
      by_cases h : i.1 = j.1
      · have h2 : i.2 ≠ j.2 := fun h3 => hij (Prod.ext h h3)
        have h3 : sgn i.2 * sgn j.2 = -1 := by
          cases h4 : i.2 <;> cases h5 : j.2 <;> simp_all [sgn]
        simp only [h, PiLp.single_apply, ite_true, conj_trivial]
        nlinarith [oc_sq]
      · simp [h]
    have h2 : 1 ≤ ‖octQ i - octQ j‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_octQ, norm_octQ, oc_sq]; linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (octQ i - octQ j)]
  ball i z hz := by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [oct_hull]
    show ∑ k, |z k| ≤ oc
    set d := z - (1 / 2 : ℝ) • octQ i with hd
    have h1 : ∀ k, |z k| ≤ 1 / 2 * |octQ i k| + |d k| := by
      intro k
      have h2 : z k = 1 / 2 * octQ i k + d k := by simp [hd]
      rw [h2]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : ∑ k, |z k| ≤ 1 / 2 * oc + ∑ k, |d k| := by
      refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_abs_octQ]
    have h3 := sum_abs_sq_le d
    have h4 : ‖d‖ ^ 2 ≤ (1 / 10) ^ 2 := by gcongr
    have h5 : ∑ k, |d k| ≤ 1 / 2 * oc := by
      have := oc_pos
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [oc_sq]
    linarith
  symm i j := by
    rcases i with ⟨a, s⟩
    rcases j with ⟨b, t⟩
    by_cases hst : s = t
    · refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b),
        (Equiv.swap a b).prodCongr (Equiv.refl _), fun k => ?_, by simp [hst]⟩
      rw [octQ_eq, octQ_eq, LinearIsometryEquiv.piLpCongrLeft_single]
      rfl
    · refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)).trans
        (LinearIsometryEquiv.neg ℝ), (Equiv.swap a b).prodCongr Equiv.boolNot, fun k => ?_, ?_⟩
      · rw [LinearIsometryEquiv.trans_apply, octQ_eq, octQ_eq,
          LinearIsometryEquiv.piLpCongrLeft_single, LinearIsometryEquiv.coe_neg]
        ext l
        rcases k with ⟨c, u⟩
        cases u <;> by_cases h : l = Equiv.swap a b c <;> simp [sgn, h]
      · cases s <;> cases t <;> simp_all
  small := by
    rw [volume_oct]
    have h1 : oc ^ 3 = oc / 2 := by rw [pow_succ, oc_sq]; ring
    have h2 : oc ≤ 71 / 100 := by nlinarith [oc_sq, oc_pos]
    rw [h1]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    norm_num
    linarith

/-! ### The regular tetrahedron -/

/-- The absolute value of the coordinates of the tetrahedron with unit edges. -/
def tc : ℝ := 1 / (2 * √2)

theorem tc_pos : 0 < tc := by unfold tc; positivity

theorem tc_sq : tc ^ 2 = 1 / 8 := by
  unfold tc; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The signs of the coordinates of the tetrahedron. -/
def tetS : Matrix (Fin 4) (Fin 3) ℝ := !![1, 1, 1; 1, -1, -1; -1, 1, -1; -1, -1, 1]

theorem tetQ_apply (i : Fin 4) (k : Fin 3) : tetQ i k = tc * tetS i k := by
  fin_cases i <;> fin_cases k <;> simp [tetQ, tetS, tc]

theorem tetS_sq (i : Fin 4) (k : Fin 3) : tetS i k ^ 2 = 1 := by
  fin_cases i <;> fin_cases k <;> simp [tetS]

theorem tetS_gram (i j : Fin 4) : ∑ k, tetS i k * tetS j k = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [tetS, Fin.sum_univ_three] <;> norm_num

theorem inner_tetQ (i j : Fin 4) :
    ⟪tetQ i, tetQ j⟫_ℝ = 1 / 8 * if i = j then 3 else -1 := by
  rw [← tetS_gram, ← tc_sq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tetQ_apply, tetQ_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_tetQ (i : Fin 4) : ‖tetQ i‖ ^ 2 = 3 / 8 := by
  rw [← real_inner_self_eq_norm_sq, inner_tetQ, ite_eq_left rfl]; norm_num

/-- Points with nonnegative barycentric coordinates lie in the regular tetrahedron. -/
theorem mem_tetQ {z : E3} (h : ∀ i, 0 ≤ 1 / 4 + 2 * tc * ∑ k, tetS i k * z k) :
    z ∈ convexHull ℝ (range tetQ) := by
  rw [mem_hull_iff]
  refine ⟨_, h, ?_, ?_⟩
  · simp [Fin.sum_univ_four, Fin.sum_univ_three, tetS]; ring
  · ext k
    rw [weighted_apply]
    simp only [tetQ_apply]
    have h8 : z k = 8 * tc ^ 2 * z k := by rw [tc_sq]; ring
    rw [h8]
    fin_cases k <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, tetS] <;> ring

/-- The rotations by half a turn around the coordinate axes. -/
def halfTurn (a : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2 fun k =>
  if k = a then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem halfTurn_apply (a : Fin 3) (z : E3) (k : Fin 3) :
    halfTurn a z k = if k = a then z k else -z k := by
  by_cases h : k = a <;> simp [halfTurn, h]

theorem tet_turn (i : Fin 4) : ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm (Fin 4),
    (∀ k, e (tetQ k) = tetQ (π k)) ∧ π i = 0 ∧ π 0 = i := by
  have key : ∀ (a : Fin 3) (π : Equiv.Perm (Fin 4)),
      (∀ k l, (if l = a then tetS k l else -tetS k l) = tetS (π k) l) →
      ∀ k, halfTurn a (tetQ k) = tetQ (π k) := by
    intro a π h k
    ext l
    rw [halfTurn_apply, tetQ_apply, tetQ_apply, ← h k l]
    split_ifs <;> ring
  fin_cases i
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, Equiv.refl _, fun k => rfl, rfl, rfl⟩
  · refine ⟨halfTurn 0, Equiv.swap 0 1 * Equiv.swap 2 3, key _ _ fun k l => ?_, by decide,
      by decide⟩
    fin_cases k <;> fin_cases l <;> simp [tetS, Equiv.swap_apply_def]
  · refine ⟨halfTurn 1, Equiv.swap 0 2 * Equiv.swap 1 3, key _ _ fun k l => ?_, by decide,
      by decide⟩
    fin_cases k <;> fin_cases l <;> simp [tetS, Equiv.swap_apply_def]
  · refine ⟨halfTurn 2, Equiv.swap 0 3 * Equiv.swap 1 2, key _ _ fun k l => ?_, by decide,
      by decide⟩
    fin_cases k <;> fin_cases l <;> simp [tetS, Equiv.swap_apply_def]

theorem volume_tet : volume.real (convexHull ℝ (range tetQ)) = tc / 3 := by
  rw [tet_volume, Matrix.det_fin_three]
  have h : tc ^ 3 = tc / 8 := by rw [pow_succ, tc_sq]; ring
  have h1 := tc_pos
  simp only [Matrix.of_apply, PiLp.sub_apply, tetQ_apply]
  have h2 : ∀ x : ℝ, x = 2 * tc ∨ x = -(2 * tc) → |x| = 2 * tc := by
    rintro x (rfl | rfl)
    · exact abs_of_pos (by linarith)
    · rw [abs_neg]; exact abs_of_pos (by linarith)
  rw [h2 _ ?_]
  · ring
  · simp [tetS]
    ring_nf
    rw [h]
    right; ring

theorem good_tet : GoodCell tetQ where
  norm_le i := by nlinarith [norm_sq_tetQ i, norm_nonneg (tetQ i)]
  norm_eq i j := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_tetQ, norm_sq_tetQ]
  sep i j hij := by
    have h2 : ‖tetQ i - tetQ j‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_sq_tetQ, norm_sq_tetQ, inner_tetQ, ite_eq_right hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (tetQ i - tetQ j)]
  ball i z hz := by
    rw [mem_closedBall, dist_eq_norm] at hz
    refine mem_tetQ fun j => ?_
    set d := z - (1 / 2 : ℝ) • tetQ i with hd
    have h1 : ∑ k, tetS j k * z k =
        1 / 2 * tc * ∑ k, tetS j k * tetS i k + ∑ k, tetS j k * d k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : z k = 1 / 2 * (tc * tetS i k) + d k := by simp [hd, tetQ_apply]
      rw [h2]; ring
    have h2 : -1 ≤ ∑ k, tetS j k * tetS i k := by
      rw [tetS_gram]; split_ifs <;> norm_num
    have h3 : |∑ k, tetS j k * d k| ≤ ∑ k, |d k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 : |tetS j k| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, tetS_sq, one_pow]
      rw [abs_mul, h4, one_mul]
    have h4 := sum_abs_sq_le d
    have h5 : ‖d‖ ^ 2 ≤ (1 / 10) ^ 2 := by gcongr
    have h6 : 0 ≤ ∑ k, |d k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    have h7 : 2 * tc * ∑ k, |d k| ≤ 1 / 8 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, mul_pow, tc_sq]
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 (by linarith [tc_pos] : 0 ≤ 2 * tc)
    rw [h1]
    nlinarith [tc_sq]
  symm i j := by
    obtain ⟨e, π, he, hi, -⟩ := tet_turn i
    obtain ⟨e', π', he', -, hj⟩ := tet_turn j
    refine ⟨e.trans e', π.trans π', fun k => ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, he, he']; rfl
    · rw [Equiv.trans_apply, hi, hj]
  small := by
    rw [volume_tet]
    have h2 : tc ≤ 36 / 100 := by nlinarith [tc_sq, tc_pos]
    simp only [Fintype.card_fin]
    norm_num
    linarith

end Share

/-! ### The two regular cells -/

open Share in
/-- In a perturbed regular octahedron each vertex has nearly one sixth of the volume. -/
theorem share_lipschitz_oct {p : Fin 3 × Bool → E3} {η : ℝ} (hη : η ≤ 1 / 32)
    (h : ∀ j, dist (p j) (octQ j) ≤ η) (i : Fin 3 × Bool) :
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range octQ)) / 6| ≤ 12 * η ∧
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range p)) / 6| ≤ 24 * η := by
  have hc : (Fintype.card (Fin 3 × Bool) : ℝ) = 6 := by simp
  have h1 := share_reference good_oct hη h i
  have h2 := share_lipschitz good_oct hη h i
  rw [hc] at h1 h2
  exact ⟨h1, h2⟩

open Share in
/-- In a perturbed regular tetrahedron each vertex has nearly one fourth of the volume. -/
theorem share_lipschitz_tet {p : Fin 4 → E3} {η : ℝ} (hη : η ≤ 1 / 32)
    (h : ∀ j, dist (p j) (tetQ j) ≤ η) (i : Fin 4) :
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range tetQ)) / 4| ≤ 12 * η ∧
    |volume.real (shareL p i) - volume.real (convexHull ℝ (range p)) / 4| ≤ 24 * η := by
  have hc : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  have h1 := share_reference good_tet hη h i
  have h2 := share_lipschitz good_tet hη h i
  rw [hc] at h1 h2
  exact ⟨h1, h2⟩

end Crystal.Cells
