-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialCone
public import Crystal.Volume.Partition
public import Crystal.Volume.SharesTransfer
import Mathlib

/-!
# The score of a triangular region

If the cone over a closed triangle contains only one simplex of the Q-system at the center, then
the score of the triangle is at most the compression of this simplex.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module MeasureTheory
open scoped Classical

section
variable {M : Set Point} {v p q r : Point} {b : Basis (Fin 3) ℝ Point}

theorem closedTri_nonempty (b : Basis (Fin 3) ℝ Point) : (closedTri b).Nonempty := by
  refine ⟨ray (b 0) (b.ne_zero 0), fun m => ?_⟩
  rw [ray_coord]
  refine mul_nonneg (inv_norm_pos (b.ne_zero 0)).le ?_
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The cone over a closed triangle in coordinates. -/
theorem mem_cone {x : Point} : x ∈ Index.coneOver id v (closedTri b) ↔
    ∀ m, 0 ≤ b.coord m (x - v) := by
  constructor
  · rintro ⟨e, he, s, hs, rfl⟩ m
    rw [id, add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_nonneg hs (he m)
  · intro h
    by_cases zero : x - v = 0
    · obtain ⟨e, he⟩ := closedTri_nonempty b
      exact ⟨e, he, 0, le_rfl, by rw [zero_smul, add_zero, id, sub_eq_zero.mp zero]⟩
    · refine ⟨ray _ zero, fun m => ?_, ‖x - v‖, norm_nonneg _, ?_⟩
      · rw [ray_coord]
        exact mul_nonneg (inv_norm_pos zero).le (h m)
      · change x = v + ‖x - v‖ • (‖x - v‖⁻¹ • (x - v))
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr zero), add_sub_cancel]

variable (hp : b 0 = p - v) (hq : b 1 = q - v) (hr : b 2 = r - v)
include hp hq hr

/-- A simplex lies in the cone spanned by its edges at one vertex. -/
theorem hull_coord {x : Point} (hx : x ∈ convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point))
    (m : Fin 3) : 0 ≤ b.coord m (x - v) := by
  have convex : Convex ℝ {x : Point | 0 ≤ b.coord m (x - v)} := by
    intro x hx y hy s t hs ht hst
    have eq : s • x + t • y - v = s • (x - v) + t • (y - v) := by
      have : v = (s + t) • v := by rw [hst, one_smul]
      nth_rewrite 1 [this]
      module
    change 0 ≤ b.coord m _
    rw [eq, map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  have vertex (n : Fin 3) : 0 ≤ b.coord m (b n) := by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  refine convexHull_min ?_ convex hx
  intro y hy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  change 0 ≤ b.coord m (y - v)
  rcases hy with rfl | rfl | rfl | rfl
  · rw [sub_self, map_zero]
  · rw [← hp]; exact vertex 0
  · rw [← hq]; exact vertex 1
  · rw [← hr]; exact vertex 2

/-- Points of the cone close to its vertex lie in the simplex. -/
theorem mem_hull {x : Point} (h : ∀ m, 0 ≤ b.coord m (x - v))
    (sum : b.coord 0 (x - v) + b.coord 1 (x - v) + b.coord 2 (x - v) ≤ 1) :
    x ∈ convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point) := by
  have eq := expand b (x - v)
  set α := b.coord 0 (x - v)
  set β := b.coord 1 (x - v)
  set γ := b.coord 2 (x - v)
  have mem (y : Point) (hy : y ∈ ({v, p, q, r} : Finset Point)) :
      y ∈ convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point) := subset_convexHull ℝ _ hy
  have := (convex_convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)).sum_mem
    (t := Finset.univ) (w := ![1 - (α + β + γ), α, β, γ]) (z := ![v, p, q, r])
    (fun n _ => by
      fin_cases n
      · exact sub_nonneg.mpr sum
      · exact h 0
      · exact h 1
      · exact h 2)
    (by rw [Fin.sum_univ_four]; simp only [Matrix.cons_val]; ring)
    (fun n _ => by
      fin_cases n
      · exact mem v (by simp)
      · exact mem p (by simp)
      · exact mem q (by simp)
      · exact mem r (by simp))
  rw [Fin.sum_univ_four] at this
  simp only [Matrix.cons_val] at this
  convert this using 1
  rw [hp, hq, hr] at eq
  rw [← sub_eq_zero, ← sub_eq_zero.mpr eq]
  module

/-- The solid angle of the simplex is the area of the closed triangle. -/
theorem sol_eq_area : sol (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) v =
    ((volume : Measure Point).toSphere (closedTri b)).toReal := by
  unfold sol
  congr 2
  ext e
  constructor
  · rintro ⟨x, hx, ne, eq⟩ m
    rw [eq, map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hull_coord hp hq hr hx m)
  · intro he
    have one : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    set T := b.coord 0 e.val + b.coord 1 e.val + b.coord 2 e.val with hT
    have hT' : 0 ≤ T := add_nonneg (add_nonneg (he 0) (he 1)) (he 2)
    have pos : 0 < 1 + T := by linarith only [hT']
    have diff : v + (1 + T)⁻¹ • e.val - v = (1 + T)⁻¹ • e.val := add_sub_cancel_left _ _
    refine ⟨v + (1 + T)⁻¹ • e.val, mem_hull hp hq hr (fun m => ?_) ?_, fun eq => ?_, ?_⟩
    · rw [diff, map_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr pos.le) (he m)
    · simp only [diff, map_smul, smul_eq_mul]
      rw [← mul_add, ← mul_add, ← hT, inv_mul_le_iff₀ pos]
      linarith only
    · have := add_eq_left.mp eq
      rw [smul_eq_zero] at this
      rcases this with h | h
      · exact (inv_pos.mpr pos).ne' h
      · rw [h, norm_zero] at one
        exact zero_ne_one one
    · rw [diff, norm_smul, one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
        inv_smul_smul₀ (inv_ne_zero pos.ne')]

omit hp hq hr in
theorem cell_ne_top (M : Set Point) (v : Point) : volume ((index M).cell id v) ≠ ⊤ := by
  have sub : {y | (index M).assigned id y v} ⊆ Metric.closedBall v (2 * Real.sqrt 3) := by
    rintro y ⟨-, h | h⟩
    · exact Metric.mem_closedBall.mpr (cube_dist h.1.2.1)
    · exact h.2.2.1
  exact measure_ne_top_of_subset (closure_minimal sub Metric.isClosed_closedBall)
    measure_closedBall_lt_top.ne

/-- The part of the simplex next to the center lies in the cell of the center. -/
theorem simplexCell_le (sat : Saturated M) (inside : SimplexCells)
    (system : QSystem M {v, p, q, r}) :
    (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      (volume ((index M).cell id v ∩ Index.coneOver id v (closedTri b))).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_left (cell_ne_top M v)) ?_
  refine measure_mono_ae ?_
  have basic := QSystem.basic system
  have off : ∀ᵐ x : Point, x ∉ frontier
      (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) :=
    measure_eq_zero_iff_ae_notMem.mp ((convex_convexHull ℝ _).addHaar_frontier volume)
  filter_upwards [off, ae_distinct sat.1] with x hf distinct hx
  obtain ⟨hull, close⟩ := hx
  rw [Set.image_id] at hull
  have int : x ∈ interior (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) := by
    by_contra not
    exact hf ⟨subset_closure hull, not⟩
  refine ⟨inside M sat _ system x int ?_ v (by simp) close, mem_cone.mpr (hull_coord hp hq hr hull)⟩
  exact fun w hw w' hw' ne => distinct w (basic.1 hw) w' (basic.1 hw') ne

/-- The score of a closed triangle is at most the compression of its simplex. -/
theorem region_le (sat : Saturated M) (inside : SimplexCells)
    (card : ({v, p, q, r} : Finset Point).card = 4) (quasi : Quasi M {v, p, q, r})
    (small : circum {v, p, q, r} < 1.41)
    (sole : ∀ S, QSystem M S → v ∈ S → (∀ x ∈ S, ∀ m, 0 ≤ b.coord m (x - v)) →
      S = {v, p, q, r}) :
    (index M).regionScore id v (closedTri b) ≤ compression {v, p, q, r} := by
  have system := QSystem.tetrahedron _ card quasi
  have only : {S : Finset Point | S ∈ (index M).system ∧ v ∈ S ∧
      convexHull ℝ (id '' (S : Set Point)) ⊆ Index.coneOver id v (closedTri b)} =
        {({v, p, q, r} : Finset Point)} := by
    ext S
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hS, hv, sub⟩
      refine sole S hS hv fun x hx => mem_cone.mp (sub (subset_convexHull ℝ _ ?_))
      exact ⟨x, hx, rfl⟩
    · rintro rfl
      refine ⟨system, by simp, fun x hx => mem_cone.mpr ?_⟩
      rw [Set.image_id] at hx
      exact hull_coord hp hq hr hx
  have volumes := simplexCell_le hp hq hr sat inside system
  have hd := δoct_pos
  unfold Index.regionScore
  rw [only, finsum_mem_singleton]
  unfold Index.transfer
  rw [simplexScore_eq card quasi small, Set.image_id, id, sol_eq_area hp hq hr]
  set Vc := (volume ((index M).cell id v ∩ Index.coneOver id v (closedTri b))).toReal
  set Vs := (volume (Index.simplexCell id {v, p, q, r} v)).toReal
  set area := ((volume : Measure Point).toSphere (closedTri b)).toReal
  have eq : 4 * (-δoct * Vc + area / 3) - 4 * δoct * (-Vs + area / (3 * δoct) -
      compression {v, p, q, r} / (4 * δoct)) =
        compression {v, p, q, r} - 4 * δoct * (Vc - Vs) := by
    field_simp
    ring
  rw [eq]
  have := mul_nonneg (mul_pos four_pos hd).le (sub_nonneg.mpr volumes)
  linarith only [this]

end

end Crystal.Volume
