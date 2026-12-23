-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Partition
public import Crystal.Volume.Shares
import Mathlib

/-!
# Points that lose their closest vertex are far from it

If a point of an ordinary cell belongs to the modified cell of another vertex, then a barrier
crosses the segment to the closest vertex. A barrier has at most one edge longer than a contact,
so all its points have squared distance at least nearly one half from every other vertex.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales Filter Topology
open scoped Classical RealInnerProductSpace

/-! ### Weighted means of three points -/

/-- The squared distance from a weighted mean of three points. -/
theorem mean_dist_sq (u v w q : Point) {a b c : ℝ} (one : a + b + c = 1) :
    dist (a • u + b • v + c • w) q ^ 2 =
      a * dist u q ^ 2 + b * dist v q ^ 2 + c * dist w q ^ 2 -
        (a * b * dist u v ^ 2 + a * c * dist u w ^ 2 + b * c * dist v w ^ 2) := by
  obtain rfl : c = 1 - a - b := by linarith only [one]
  have expand (x y : Point) :
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  simp only [expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point of a triangle with at most one long edge is far from every point that is far from
the vertices. -/
theorem triangle_far {u v w q : Point} {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (one : a + b + c = 1) (hs : 0 ≤ s) (huv : dist u v ^ 2 ≤ 4 * (1 + s))
    (huw : dist u w ^ 2 ≤ 4 * (1 + s)) (hvw : dist v w ^ 2 ≤ 8) (hu : 4 ≤ dist u q ^ 2)
    (hv : 4 ≤ dist v q ^ 2) (hw : 4 ≤ dist w q ^ 2) :
    2 - s ≤ dist (a • u + b • v + c • w) q ^ 2 := by
  rw [mean_dist_sq u v w q one]
  have h₁ := mul_le_mul_of_nonneg_left huv (mul_nonneg ha hb)
  have h₂ := mul_le_mul_of_nonneg_left huw (mul_nonneg ha hc)
  have h₃ := mul_le_mul_of_nonneg_left hvw (mul_nonneg hb hc)
  have h₄ := mul_le_mul_of_nonneg_left hu ha
  have h₅ := mul_le_mul_of_nonneg_left hv hb
  have h₆ := mul_le_mul_of_nonneg_left hw hc
  have key : a * b * (4 * (1 + s)) + a * c * (4 * (1 + s)) + b * c * 8 ≤ 2 + s := by
    have squares : 0 ≤ 2 * a ^ 2 + 2 * (b - c) ^ 2 + s * (2 * a - 1) ^ 2 := by positivity
    obtain rfl : c = 1 - a - b := by linarith only [one]
    linarith only [squares]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, key, one]

/-! ### Barriers -/

/-- A barrier has a vertex whose two edges are short. -/
theorem barrier_edges {M : Set Point} {T : Finset Point} (h : (index M).barrier T) :
    ∃ u v w, T = {u, v, w} ∧ u ≠ v ∧ u ≠ w ∧ dist u v ≤ 2 * t₀ ∧ dist u w ≤ 2 * t₀ ∧
      dist v w ≤ Real.sqrt 8 := by
  have diam := (barrier_basic h).2
  have pair : ∃ a b : Point, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ({v, w} : Finset Point) ≠ {a, b} →
      dist v w ≤ 2 * t₀ := by
    rcases h.2 with short | ⟨S, hS, sub⟩
    · refine ⟨0, 0, fun v hv w hw ne _ => ?_⟩
      obtain ⟨a, -, b, -, -, eq, d⟩ := (short v hv).2 w hw ne
      have hv' : v ∈ ({a, b} : Finset Point) := by simp [← eq]
      have hw' : w ∈ ({a, b} : Finset Point) := by simp [← eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact absurd rfl ne
      · exact d
      · rwa [dist_comm]
      · exact absurd rfl ne
    · rcases quasi_or_quarter hS with quasi | ⟨a, b, quarter⟩
      · exact ⟨0, 0, fun v hv w hw _ _ => quasi.2 v (sub hv) w (sub hw)⟩
      · exact ⟨a, b, fun v hv w hw _ ne => quarter.2.2.2.2.2 v (sub hv) w (sub hw) ne⟩
  obtain ⟨a, b, pair⟩ := pair
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.mp h.1
  have hu : u ∈ ({u, v, w} : Finset Point) := by simp
  have hv : v ∈ ({u, v, w} : Finset Point) := by simp
  have hw : w ∈ ({u, v, w} : Finset Point) := by simp
  have other {x y z t : Point} (h₁ : x ≠ z) (h₂ : x ≠ t) :
      ({x, y} : Finset Point) ≠ {z, t} := by
    intro eq
    have mem : x ∈ ({z, t} : Finset Point) := by simp [← eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    exact mem.elim h₁ h₂
  by_cases first : ({v, w} : Finset Point) = {a, b}
  · refine ⟨u, v, w, rfl, uv, uw, pair u hu v hv uv ?_, pair u hu w hw uw ?_, diam v hv w hw⟩
    · rw [← first]
      exact other uv uw
    · rw [← first]
      exact other uv uw
  · by_cases second : ({u, w} : Finset Point) = {a, b}
    · refine ⟨v, u, w, Finset.insert_comm _ _ _, uv.symm, vw, pair v hv u hu uv.symm ?_,
        pair v hv w hw vw first, diam u hu w hw⟩
      rw [← second]
      exact other uv.symm vw
    · refine ⟨w, u, v, ?_, uw.symm, vw.symm, pair w hw u hu uw.symm ?_,
        pair w hw v hv vw.symm ?_, diam u hu v hv⟩
      · ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rwa [Finset.pair_comm]
      · rwa [Finset.pair_comm]

/-- A vertex of a barrier does not lie in its relative interior, because all angles of a barrier
are at most right angles. -/
theorem vertex_notMem_core {M : Set Point} (pack : Packing M) {T : Finset Point}
    (h : (index M).barrier T) {p : Point} (hp : p ∈ T) : p ∉ core T := by
  intro inside
  obtain ⟨v, hv, ne⟩ : ∃ v ∈ T, v ≠ p :=
    Finset.exists_mem_ne (by rw [h.1]; norm_num) p
  have basic := barrier_basic h
  have two {x y : Point} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) : 2 ≤ dist x y :=
    not_lt.mp fun lt => hxy (pack x (basic.1 hx) y (basic.1 hy) lt)
  unfold core at inside
  rw [Set.image_id] at inside
  obtain ⟨y, hy, eq⟩ := mem_intrinsicInterior.mp inside
  have span {x : Point} (hx : x ∈ T) : x ∈ affineSpan ℝ (convexHull ℝ (T : Set Point)) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ hx)
  let line : ℝ → affineSpan ℝ (convexHull ℝ (T : Set Point)) := fun t =>
    ⟨AffineMap.lineMap p v t, AffineMap.lineMap_mem t (span hp) (span hv)⟩
  have cont : Continuous line := AffineMap.lineMap_continuous.subtype_mk _
  have start : line 0 = y := Subtype.ext (by simp [line, eq])
  have near : ∀ᶠ t in 𝓝 (0 : ℝ),
      line t ∈ ((↑) ⁻¹' convexHull ℝ (T : Set Point) :
        Set (affineSpan ℝ (convexHull ℝ (T : Set Point)))) := by
    refine cont.continuousAt.eventually ?_
    rw [start]
    exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨t, ht, neg⟩ :=
    ((near.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
  have mem : AffineMap.lineMap p v t ∈ convexHull ℝ (T : Set Point) := ht
  have half : convexHull ℝ (T : Set Point) ⊆ {z | ⟪v - p, p⟫ ≤ ⟪v - p, z⟫} := by
    refine convexHull_min (fun w hw => ?_)
      (convex_halfSpace_ge ⟨fun x y => inner_add_right _ _ _, fun c x => by
        rw [real_inner_smul_right, smul_eq_mul]⟩ _)
    rw [Set.mem_ofPred_eq, ← sub_nonneg, ← inner_sub_right]
    by_cases hwp : w = p
    · rw [hwp, sub_self, inner_zero_right]
    · have h₁ := pow_le_pow_left₀ zero_le_two (two hv hp ne) 2
      have h₂ := pow_le_pow_left₀ zero_le_two (two hw hp hwp) 2
      have h₃ := pow_le_pow_left₀ dist_nonneg (basic.2 v hv w hw) 2
      rw [Real.sq_sqrt (by norm_num)] at h₃
      have h₄ := norm_sub_sq_real (v - p) (w - p)
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at h₄
      linarith only [h₁, h₂, h₃, h₄]
  have low : ⟪v - p, p⟫ ≤ ⟪v - p, AffineMap.lineMap p v t⟫ := half mem
  have value : ⟪v - p, AffineMap.lineMap p v t⟫ = t * ‖v - p‖ ^ 2 + ⟪v - p, p⟫ := by
    rw [AffineMap.lineMap_apply_module', inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have pos : 0 < ‖v - p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) 2
  have neg' : t < 0 := neg
  linarith only [low, value, mul_neg_of_neg_of_pos neg' pos]

/-- Almost every point lies in no plane of a barrier. -/
theorem ae_off_barriers {M : Set Point} (h : Packing M) :
    ∀ᵐ y : Point, ∀ T, (index M).barrier T → y ∉ affineSpan ℝ (T : Set Point) := by
  refine (ae_ball_iff (barriers_countable h)).mpr fun T hT => ?_
  refine measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_affineSubspace volume _ fun top => ?_)
  have full := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Point Point top
  have rank := finrank_vectorSpan_image_finset_le ℝ (id : Point → Point) T (n := 2) hT.1
  rw [Finset.image_id, full, finrank_top, finrank_euclideanSpace_fin] at rank
  omega

/-! ### The crossing point -/

/-- If a point in general position belongs to the ordinary cell of `i` and to the modified cell
of another vertex, then the segment to `i` meets a barrier that does not have `i` as a vertex. -/
theorem exists_crossing {Λ : Set Point} (sat : Saturated (double Λ)) {x i h : Point}
    (reg : Regular (double Λ) ((2 : ℝ) • x))
    (off : ∀ T, (index (double Λ)).barrier T → (2 : ℝ) • x ∉ affineSpan ℝ (T : Set Point))
    (hi : i ∈ Λ) (hh : h ∈ Λ) (ne : h ≠ i) (ord : x ∈ ordinary Λ i) (mod : x ∈ modified Λ h) :
    ∃ T, (index (double Λ)).barrier T ∧ (2 : ℝ) • i ∉ T ∧
      ∃ p ∈ core T, dist p ((2 : ℝ) • i) ≤ dist ((2 : ℝ) • x) ((2 : ℝ) • i) := by
  have hi' : (2 : ℝ) • i ∈ double Λ := ⟨i, hi, rfl⟩
  have hh' : (2 : ℝ) • h ∈ double Λ := ⟨h, hh, rfl⟩
  have ne' : (2 : ℝ) • h ≠ (2 : ℝ) • i := fun eq => ne (smul_right_injective Point (two_ne_zero' ℝ) eq)
  have scale (y : Point) : dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
    rw [dist_smul₀, Real.norm_ofNat]
  have closer : ¬ dist ((2 : ℝ) • x) ((2 : ℝ) • h) ≤ dist ((2 : ℝ) • x) ((2 : ℝ) • i) := by
    intro le
    refine reg.distinct _ hh' _ hi' ne' (le_antisymm le ?_)
    rw [scale, scale]
    linarith only [ord h hh]
  have assigned := (mem_cell_iff sat reg).mp mod
  have hidden : (2 : ℝ) • i ∉ (index (double Λ)).visible id ((2 : ℝ) • x) := by
    intro vis
    rcases assigned.2 with ⟨-, low⟩ | ⟨-, -, -, low⟩
    · exact closer (low _ vis)
    · exact closer (low _ hi')
  have cube : ∀ k, |((2 : ℝ) • x) k - ((2 : ℝ) • i) k| ≤ 2 := by
    intro k
    have one := Metric.mem_closedBall.mp ((ordinary_partition sat).2.2 i hi ord)
    have le := PiLp.norm_apply_le ((2 : ℝ) • x - (2 : ℝ) • i) k
    rw [← dist_eq_norm, scale] at le
    exact le.trans (by linarith only [one])
  have blocked : (index (double Λ)).obstructed id ((2 : ℝ) • x) ((2 : ℝ) • i) := by
    by_contra clear
    exact hidden ⟨hi', cube, clear⟩
  obtain ⟨T, bar, p, seg, hp⟩ := obstructed_iff.mp blocked
  refine ⟨T, bar, fun hiT => ?_, p, hp, ?_⟩
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := seg
    rcases ha.eq_or_lt with rfl | pos
    · obtain rfl : b = 1 := by linarith only [hab]
      rw [zero_smul, zero_add, one_smul] at hp
      exact vertex_notMem_core sat.1 bar hiT hp
    · refine off T bar ?_
      have hull : a • (2 : ℝ) • x + b • (2 : ℝ) • i ∈ affineSpan ℝ (T : Set Point) := by
        have := intrinsicInterior_subset hp
        rw [Set.image_id] at this
        exact convexHull_subset_affineSpan _ this
      have vertex : (2 : ℝ) • i ∈ affineSpan ℝ (T : Set Point) := subset_affineSpan ℝ _ hiT
      have back := AffineMap.lineMap_mem a⁻¹ vertex hull
      have eq : AffineMap.lineMap ((2 : ℝ) • i) (a • (2 : ℝ) • x + b • (2 : ℝ) • i) a⁻¹ =
          (2 : ℝ) • x := by
        obtain rfl : b = 1 - a := by linarith only [hab]
        ext k
        simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      rwa [eq] at back
  · have ball : segment ℝ ((2 : ℝ) • x) ((2 : ℝ) • i) ⊆
        Metric.closedBall ((2 : ℝ) • i) (dist ((2 : ℝ) • x) ((2 : ℝ) • i)) :=
      (convex_closedBall _ _).segment_subset (Metric.mem_closedBall.mpr le_rfl)
        (Metric.mem_closedBall_self dist_nonneg)
    exact ball seg

/-- In an accurate patch a point in general position that loses its closest vertex `i` has
squared distance at least nearly one half from `i`. -/
theorem reassigned_far {Λ : Set Point} (sat : Saturated (double Λ)) {r ε : ℝ} (hr : 3 ≤ r)
    (hε : ε ≤ 1 / 100) {x i h : Point} (acc : accurate Λ i r ε)
    (reg : Regular (double Λ) ((2 : ℝ) • x))
    (off : ∀ T, (index (double Λ)).barrier T → (2 : ℝ) • x ∉ affineSpan ℝ (T : Set Point))
    (hi : i ∈ Λ) (hh : h ∈ Λ) (ne : h ≠ i) (ord : x ∈ ordinary Λ i) (mod : x ∈ modified Λ h) :
    1 / 2 - excess Λ i r ≤ dist x i ^ 2 := by
  obtain ⟨T, bar, out, p, hp, le⟩ := exists_crossing sat reg off hi hh ne ord mod
  have nonneg := excess_nonneg sat.1 i r
  have one := Metric.mem_closedBall.mp ((ordinary_partition sat).2.2 i hi ord)
  rw [dist_smul₀, Real.norm_ofNat] at le
  have basic := barrier_basic bar
  have near {y : Point} (hy : (2 : ℝ) • y ∈ T) : dist y i ≤ r := by
    have h₁ := core_dist bar hp hy
    have h₂ := dist_triangle_left ((2 : ℝ) • y) ((2 : ℝ) • i) p
    rw [dist_smul₀, Real.norm_ofNat] at h₂
    linarith only [h₁, h₂, le, one, hr, root_eight]
  have member {y : Point} (hy : (2 : ℝ) • y ∈ T) : y ∈ Λ := by
    obtain ⟨z, hz, eq⟩ := basic.1 hy
    rwa [← smul_right_injective Point (two_ne_zero' ℝ) eq]
  have half (y : Point) : ∃ y', y = (2 : ℝ) • y' :=
    ⟨(2 : ℝ)⁻¹ • y, (smul_inv_smul₀ (two_ne_zero' ℝ) y).symm⟩
  have edge {y z : Point} (hy : y ∈ T) (hz : z ∈ T) (hyz : y ≠ z) (short : dist y z ≤ 2 * t₀) :
      dist y z ^ 2 ≤ 4 * (1 + 3 * excess Λ i r) := by
    obtain ⟨y, rfl⟩ := half y
    obtain ⟨z, rfl⟩ := half z
    have hyz' : y ≠ z := fun eq => hyz (by rw [eq])
    rw [dist_smul₀, Real.norm_ofNat] at short ⊢
    unfold t₀ at short
    have close := patch_contact hε acc (member hy) (member hz) (near hy) (near hz) hyz'
      (by linarith only [short])
    have bound := contact_le_excess sat.1 (member hz) (member hy) (near hz) hyz'
      (by linarith only [close, hε])
    have low := packing_half sat.1 (member hy) (member hz) hyz'
    nlinarith only [close, bound, low, hε, nonneg]
  have far {y : Point} (hy : y ∈ T) : 4 ≤ dist y ((2 : ℝ) • i) ^ 2 := by
    have hne : y ≠ (2 : ℝ) • i := fun eq => out (eq ▸ hy)
    have two : 2 ≤ dist y ((2 : ℝ) • i) :=
      not_lt.mp fun lt => hne (sat.1 y (basic.1 hy) _ ⟨i, hi, rfl⟩ lt)
    nlinarith only [two]
  obtain ⟨u, v, w, rfl, uv, uw, huv, huw, hvw⟩ := barrier_edges bar
  have hu : u ∈ ({u, v, w} : Finset Point) := by simp
  have hv : v ∈ ({u, v, w} : Finset Point) := by simp
  have hw : w ∈ ({u, v, w} : Finset Point) := by simp
  have hull := intrinsicInterior_subset hp
  rw [Set.image_id, Finset.coe_insert, Finset.coe_pair,
    convexHull_insert (Set.insert_nonempty _ _), convexHull_pair] at hull
  obtain ⟨a, b, c, ha, hb, hc, sum, rfl⟩ : ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a + b + c = 1 ∧ a • u + b • v + c • w = p := by
    obtain ⟨u', hu', q, ⟨b, c, hb, hc, hbc, rfl⟩, a, d, ha, hd, had, rfl⟩ :=
      mem_convexJoin.mp hull
    obtain rfl : u' = u := hu'
    refine ⟨a, d * b, d * c, ha, mul_nonneg hd hb, mul_nonneg hd hc, ?_, ?_⟩
    · rw [add_assoc, ← mul_add, hbc, mul_one, had]
    · rw [smul_add, smul_smul, smul_smul, add_assoc]
  have long : dist v w ^ 2 ≤ 8 := by
    have := pow_le_pow_left₀ dist_nonneg hvw 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have main := triangle_far ha hb hc sum (by positivity) (edge hu hv uv huv) (edge hu hw uw huw)
    long (far hu) (far hv) (far hw)
  have square := pow_le_pow_left₀ dist_nonneg le 2
  linarith only [main, square, nonneg]

end Crystal.Volume
