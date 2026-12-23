-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.LocalShift
import Mathlib.Tactic

/-!
# The score is determined by the star

Lemmas 4.4 and 4.7 with Corollary 4.5 of T. C. Hales, A proof of the Kepler conjecture,
Ann. of Math. 162 (2005), 1065-1185, for the score of a labelled star. Everything that enters
the score at `v` lies within `d₀` of `v`, so it can be read off from the labelled vertices.
-/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open MeasureTheory
open scoped Classical

/-! ### Distances -/

theorem sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem two_t₀_le : 2 * t₀ ≤ Real.sqrt 8 := by
  unfold t₀
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem d₀_eq : d₀ = Real.sqrt 8 + 4 * Real.sqrt 3 := by
  rw [d₀, sqrt_eight]

theorem two_sqrt_eight_le : 2 * Real.sqrt 8 ≤ d₀ := by
  have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  have := Real.sqrt_nonneg 3
  rw [d₀, sqrt_eight]
  linarith

theorem sqrt_eight_le : Real.sqrt 8 ≤ d₀ := by
  have := two_sqrt_eight_le
  have := Real.sqrt_nonneg 8
  linarith

/-- A cube of half side two lies in the ball of radius `2√3`. -/
theorem dist_le_of_cube {x y : Point} (h : ∀ k, |x k - y k| ≤ 2) :
    dist x y ≤ 2 * Real.sqrt 3 := by
  have sq (k : Fin 3) : dist (x k) (y k) ^ 2 ≤ 4 := by
    rw [Real.dist_eq]
    nlinarith [h k, abs_nonneg (x k - y k)]
  have eq : 2 * Real.sqrt 3 = Real.sqrt 12 := by
    rw [show (12:ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [EuclideanSpace.dist_eq, eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  linarith [sq 0, sq 1, sq 2]

/-- A point of a convex hull is as close to `s` as the farthest vertex. -/
theorem dist_le_of_mem_hull {A : Set Point} {s y : Point} {r : ℝ} (h : ∀ p ∈ A, dist p s ≤ r)
    (hy : y ∈ convexHull ℝ A) : dist y s ≤ r :=
  convexHull_min (fun p hp => Metric.mem_closedBall.mpr (h p hp)) (convex_closedBall s r) hy

section Edges
variable {Λ : Set Point} {S : Finset Point} {a b p q : Point}

theorem Long.ne (h : Long a b) : a ≠ b := by
  rintro rfl
  have := h.1
  rw [dist_self] at this
  unfold t₀ at this
  norm_num at this

theorem Long.symm (h : Long a b) : Long b a := by
  unfold Long
  rw [dist_comm]
  exact h

/-- All edges of a quarter have length at most `√8`. -/
theorem QuarterAlong.dist_le (h : QuarterAlong Λ a b S) (hp : p ∈ S) (hq : q ∈ S) :
    dist p q ≤ Real.sqrt 8 := by
  by_cases eq : ({p, q} : Finset Point) = {a, b}
  · have hp' : p ∈ ({a, b} : Finset Point) := by simp [← eq]
    have hq' : q ∈ ({a, b} : Finset Point) := by simp [← eq]
    have long := h.2.2.2.2.1.2.le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · simp
    · exact long
    · rwa [dist_comm]
    · simp
  · exact (h.2.2.2.2.2 p hp q hq eq).trans two_t₀_le

/-- The diagonal of a quarter is its only long edge. -/
theorem QuarterAlong.eq_of_long (h : QuarterAlong Λ a b S) (hp : p ∈ S) (hq : q ∈ S)
    (long : Long p q) : ({p, q} : Finset Point) = {a, b} := by
  by_contra ne
  exact absurd (h.2.2.2.2.2 p hp q hq ne) (not_le.mpr long.1)

/-- A vertex of a quarter is an end of at most one long edge. -/
theorem StrictQuarter.unique {r : Point} (h : StrictQuarter Λ S) (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∈ S) (long : Long p q) (long' : Long p r) : q = r := by
  obtain ⟨a, b, along⟩ := h
  have eq := (along.eq_of_long hp hq long).trans (along.eq_of_long hp hr long').symm
  have : q ∈ ({p, r} : Finset Point) := by simp [← eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this.resolve_left long.ne.symm

/-- A simplex of the Q-system is quasi-regular or a quarter. -/
theorem QSystem.kind (h : QSystem Λ S) : Quasi Λ S ∨ StrictQuarter Λ S := by
  cases h with
  | tetrahedron _ _ h => exact .inl h
  | free a b _ h _ => exact .inr ⟨a, b, h⟩
  | many a b _ h _ _ => exact .inr ⟨a, b, h⟩
  | octahedron a b O F h _ _ mem => exact .inr ⟨a, b, h.2.2.1 _ mem⟩
  | three v₁ _ v₃ _ _ _ h => exact .inr ⟨v₁, v₃, h⟩

theorem StrictQuarter.subset (h : StrictQuarter Λ S) : (S : Set Point) ⊆ Λ := by
  obtain ⟨_, _, h⟩ := h
  exact h.1

theorem StrictQuarter.dist_le (h : StrictQuarter Λ S) (hp : p ∈ S) (hq : q ∈ S) :
    dist p q ≤ Real.sqrt 8 := by
  obtain ⟨_, _, h⟩ := h
  exact h.dist_le hp hq

theorem QSystem.subset (h : QSystem Λ S) : (S : Set Point) ⊆ Λ :=
  h.kind.elim (fun h => h.1) StrictQuarter.subset

theorem QSystem.dist_le (h : QSystem Λ S) (hp : p ∈ S) (hq : q ∈ S) :
    dist p q ≤ Real.sqrt 8 :=
  h.kind.elim (fun h => (h.2 p hp q hq).trans two_t₀_le) fun h => h.dist_le hp hq

/-- The triangles of an anchor and a diagonal have edges of length at most `√8`. -/
theorem anchor_bounds {T : Finset Point} (h : T ∈ (index Λ).anchor) :
    (T : Set Point) ⊆ Λ ∧ ∀ p ∈ T, ∀ q ∈ T, dist p q ≤ Real.sqrt 8 := by
  obtain ⟨a, b, v, S, along, -, ⟨hv, -, -, hva, hvb⟩, rfl⟩ := h
  have ha : a ∈ Λ := along.1 along.2.2.1
  have hb : b ∈ Λ := along.1 along.2.2.2.1
  have hab := along.dist_le along.2.2.1 along.2.2.2.1
  have hva' := hva.trans two_t₀_le
  have hvb' := hvb.trans two_t₀_le
  constructor
  · intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · intro p hp q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | assumption
        | rwa [dist_comm]
        | (rw [dist_self]; exact Real.sqrt_nonneg 8)

end Edges

/-! ### Relabelling

Equality of points is decided classically in this part, as in the definition of the relabelled
indexing sets. -/

section Relabelling
attribute [-instance] WithLp.instDecidableEq

/-- Two points that form a long pair are the ends of a diagonal. -/
theorem long_of_mem {Λ : Set Point} {p q : Point}
    (h : ({p, q} : Finset Point) ∈ (index Λ).long) : Long p q := by
  obtain ⟨r, -, s, -, eq, long⟩ := h
  have ext (z : Point) : z = p ∨ z = q ↔ z = r ∨ z = s := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp eq z
  have hp := (ext p).mp (.inl rfl)
  have hq := (ext q).mp (.inr rfl)
  have hr := (ext r).mpr (.inl rfl)
  have hs := (ext s).mpr (.inr rfl)
  have ne := long.ne
  clear ext eq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd (hs.elim id id).symm ne
  · exact long
  · exact long.symm
  · exact absurd (hr.elim id id) ne

/-- The labelling `e` is injective and reaches all points of `Λ` within `d₀` of `v`. -/
structure Labels {κ : Type*} (Λ : Set Point) (v : Point) (e : κ → Point) : Prop where
  inj : Function.Injective e
  mem : ∀ i, e i ∈ Λ
  near : ∀ w ∈ Λ, dist w v ≤ d₀ → ∃ i, e i = w

namespace Labels
variable {κ : Type*} {Λ : Set Point} {v : Point} {e : κ → Point}

/-- A finite set of points of `Λ` near `v` is a set of labelled vertices. -/
theorem lift (L : Labels Λ v e) {S : Finset Point} (sub : (S : Set Point) ⊆ Λ)
    (h : ∀ w ∈ S, dist w v ≤ d₀) : ∃ S' : Finset κ, S'.image e = S := by
  have : (S : Set Point) ⊆ e '' Set.univ := by
    intro w hw
    obtain ⟨i, hi⟩ := L.near w (sub hw) (h w hw)
    exact ⟨i, trivial, hi⟩
  obtain ⟨S', -, eq⟩ := Finset.subset_set_image_iff.mp this
  exact ⟨S', eq⟩

theorem image_inj (L : Labels Λ v e) : Function.Injective fun S : Finset κ => S.image e :=
  Finset.image_injective L.inj

theorem mem_image (L : Labels Λ v e) {S : Finset κ} {i : κ} : e i ∈ S.image e ↔ i ∈ S :=
  L.inj.mem_finset_image

theorem image_subset (L : Labels Λ v e) {S T : Finset κ} : S.image e ⊆ T.image e ↔ S ⊆ T :=
  Finset.image_subset_image_iff L.inj

/-- A subset of a labelled set is labelled. -/
theorem lift_subset {S' : Finset κ} {T : Finset Point} (h : T ⊆ S'.image e) :
    ∃ T' ⊆ S', T'.image e = T := by
  have : (T : Set Point) ⊆ e '' (S' : Set κ) := by
    rw [← Finset.coe_image]
    exact Finset.coe_subset.mpr h
  obtain ⟨T', sub, eq⟩ := Finset.subset_set_image_iff.mp this
  exact ⟨T', Finset.coe_subset.mp sub, eq⟩

/-! ### The cell -/

theorem barrier_image (L : Labels Λ v e) {T : Finset κ} (h : ((index Λ).comap e).barrier T) :
    (index Λ).barrier (T.image e) := by
  refine ⟨(Finset.card_image_of_injective T L.inj).trans h.1, h.2.imp ?_ ?_⟩
  · intro short p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨L.mem i, fun q hq ne => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have : ({i, j} : Finset κ).image e ∈ (index Λ).short :=
      (short i hi).2 j hj fun eq => ne (by rw [eq])
    rwa [Finset.image_insert, Finset.image_singleton] at this
  · rintro ⟨S, hS, sub⟩
    exact ⟨S.image e, hS, Finset.image_subset_image sub⟩

/-- The vertices of a barrier have distance at most `√8`. -/
theorem _root_.Crystal.Hales.barrier_bounds {T : Finset Point} (h : (index Λ).barrier T) :
    (T : Set Point) ⊆ Λ ∧ ∀ p ∈ T, ∀ q ∈ T, dist p q ≤ Real.sqrt 8 := by
  rcases h.2 with short | ⟨S, hS, sub⟩
  · refine ⟨fun p hp => (short p hp).1, fun p hp q hq => ?_⟩
    by_cases ne : p = q
    · rw [ne, dist_self]
      exact Real.sqrt_nonneg 8
    · obtain ⟨a, -, b, -, -, eq, le⟩ := (short p hp).2 q hq ne
      have ext (z : Point) : z = p ∨ z = q ↔ z = a ∨ z = b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp eq z
      have hp' := (ext p).mp (.inl rfl)
      have hq' := (ext q).mp (.inr rfl)
      have le' := le.trans two_t₀_le
      clear ext eq
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact absurd rfl ne
      · exact le'
      · rwa [dist_comm]
      · exact absurd rfl ne
  · have hS : QSystem Λ S := hS
    exact ⟨fun p hp => hS.subset (sub hp), fun p hp q hq => hS.dist_le (sub hp) (sub hq)⟩

/-- A barrier with a point within `4√3` of `v` is a barrier of labelled vertices. The simplex
that contains it is labelled as well: its fourth vertex is within `√8` of the three vertices of
the barrier, hence of every point of their convex hull. -/
theorem barrier_lift (L : Labels Λ v e) {T : Finset Point} (h : (index Λ).barrier T) {y : Point}
    (hy : y ∈ convexHull ℝ (T : Set Point)) (near : dist y v ≤ 4 * Real.sqrt 3) :
    ∃ T' : Finset κ, ((index Λ).comap e).barrier T' ∧ T'.image e = T := by
  have close {s : Point} (hs : ∀ p ∈ T, dist p s ≤ Real.sqrt 8) : dist s v ≤ d₀ := by
    have := dist_le_of_mem_hull hs hy
    have := dist_triangle_left s v y
    rw [d₀_eq]
    linarith
  obtain ⟨sub, bound⟩ := barrier_bounds h
  obtain ⟨T', rfl⟩ := L.lift sub fun s hs => close fun p hp => bound p hp s hs
  refine ⟨T', ⟨(Finset.card_image_of_injective T' L.inj).symm.trans h.1, h.2.imp ?_ ?_⟩, rfl⟩
  · intro short i hi
    refine ⟨L.mem i, fun j hj ne => ?_⟩
    have := (short (e i) (Finset.mem_image_of_mem e hi)).2 (e j) (Finset.mem_image_of_mem e hj)
      (L.inj.ne ne)
    change ({i, j} : Finset κ).image e ∈ (index Λ).short
    rwa [Finset.image_insert, Finset.image_singleton]
  · rintro ⟨S, hS, sub'⟩
    have hS' : QSystem Λ S := hS
    obtain ⟨S', rfl⟩ := L.lift hS'.subset fun s hs =>
      close fun p hp => hS'.dist_le (sub' hp) hs
    exact ⟨S', hS, L.image_subset.mp sub'⟩

theorem obstructed_iff (L : Labels Λ v e) {x w : Point} (hv : dist x v ≤ 2 * Real.sqrt 3)
    (hw : dist x w ≤ 2 * Real.sqrt 3) :
    ((index Λ).comap e).obstructed e x w ↔ (index Λ).obstructed id x w := by
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T.image e, L.barrier_image hT, ?_⟩
    rwa [Set.image_id, Finset.coe_image]
  · rintro ⟨T, hT, y, seg, int⟩
    rw [Set.image_id] at int
    have hyx : dist y x ≤ 2 * Real.sqrt 3 := by
      have sub : segment ℝ x w ⊆ Metric.closedBall x (2 * Real.sqrt 3) :=
        (convex_closedBall x _).segment_subset (Metric.mem_closedBall_self (by positivity))
          (by rwa [Metric.mem_closedBall, dist_comm])
      exact sub seg
    have near : dist y v ≤ 4 * Real.sqrt 3 := by
      have := dist_triangle y x v
      linarith
    obtain ⟨T', hT', rfl⟩ := L.barrier_lift hT (intrinsicInterior_subset int) near
    refine ⟨T', hT', y, seg, ?_⟩
    rwa [← Finset.coe_image]

/-- A vertex within `2√3` of a point of the cell is labelled. -/
theorem near_of_le (L : Labels Λ v e) {x w : Point} (hv : dist x v ≤ 2 * Real.sqrt 3)
    (hw : w ∈ Λ) (h : dist x w ≤ 2 * Real.sqrt 3) : ∃ i, e i = w := by
  refine L.near w hw ?_
  have := dist_triangle_left w v x
  have := Real.sqrt_nonneg 8
  rw [d₀_eq]
  linarith

theorem generic_iff (L : Labels Λ v e) {x : Point} (hv : dist x v ≤ 2 * Real.sqrt 3) :
    ((index Λ).comap e).generic e x ↔ (index Λ).generic id x := by
  constructor
  · intro h p hp q hq ne hxp hxq
    obtain ⟨i, rfl⟩ := L.near_of_le hv hp hxp
    obtain ⟨j, rfl⟩ := L.near_of_le hv hq hxq
    exact h i (L.mem i) j (L.mem j) (fun eq => ne (by rw [eq])) hxp hxq
  · intro h i hi j hj ne hxi hxj
    exact h (e i) hi (e j) hj (L.inj.ne ne) hxi hxj

theorem visible_iff (L : Labels Λ v e) {x : Point} (hv : dist x v ≤ 2 * Real.sqrt 3) (i : κ) :
    i ∈ ((index Λ).comap e).visible e x ↔ e i ∈ (index Λ).visible id x := by
  refine and_congr Iff.rfl (and_congr_right fun cube => not_congr ?_)
  exact L.obstructed_iff hv (dist_le_of_cube cube)

theorem visible_lift (L : Labels Λ v e) {x w : Point} (hv : dist x v ≤ 2 * Real.sqrt 3)
    (hw : w ∈ (index Λ).visible id x) : ∃ i, e i = w :=
  L.near_of_le hv hw.1 (dist_le_of_cube hw.2.1)

theorem assigned_iff (L : Labels Λ v e) {a : κ} (ha : e a = v) (x : Point) :
    ((index Λ).comap e).assigned e x a ↔ (index Λ).assigned id x v := by
  suffices key : dist x v ≤ 2 * Real.sqrt 3 →
      (((index Λ).comap e).assigned e x a ↔ (index Λ).assigned id x v) by
    constructor
    · intro h
      refine (key ?_).mp h
      rcases h.2 with vis | far
      · exact ha ▸ dist_le_of_cube vis.1.2.1
      · exact ha ▸ far.2.2.1
    · intro h
      refine (key ?_).mpr h
      rcases h.2 with vis | far
      · exact dist_le_of_cube vis.1.2.1
      · exact far.2.2.1
  intro hv
  refine and_congr (L.generic_iff hv) (or_congr ?_ ?_)
  · refine and_congr ((L.visible_iff hv a).trans (by rw [ha])) ?_
    constructor
    · intro h w hw
      obtain ⟨j, rfl⟩ := L.visible_lift hv hw
      exact ha ▸ h j ((L.visible_iff hv j).mpr hw)
    · intro h j hj
      exact ha.symm ▸ h (e j) ((L.visible_iff hv j).mp hj)
  · refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · simp only [Set.eq_empty_iff_forall_notMem]
      constructor
      · intro h w hw
        obtain ⟨j, rfl⟩ := L.visible_lift hv hw
        exact h j ((L.visible_iff hv j).mpr hw)
      · intro h j hj
        exact h (e j) ((L.visible_iff hv j).mp hj)
    · exact ha ▸ Iff.rfl
    · exact ha ▸ Iff.rfl
    · constructor
      · intro h w hw
        by_cases near : dist x w ≤ 2 * Real.sqrt 3
        · obtain ⟨j, rfl⟩ := L.near_of_le hv hw near
          exact ha ▸ h j (L.mem j)
        · exact hv.trans (not_le.mp near).le
      · intro h j hj
        exact ha.symm ▸ h (e j) hj

/-- The V-cell of `v` is determined by the vertices within `d₀` of `v`. -/
theorem cell_eq (L : Labels Λ v e) {a : κ} (ha : e a = v) :
    ((index Λ).comap e).cell e a = (index Λ).cell id v := by
  unfold Index.cell
  simp only [L.assigned_iff ha]

/-! ### The local simplices -/

theorem anchorCount_eq (L : Labels Λ v e) {S : Finset κ}
    (h :∀ w ∈ S.image e, dist w v ≤ Real.sqrt 8) :
    ((index Λ).comap e).anchorCount S = (index Λ).anchorCount (S.image e) := by
  unfold Index.anchorCount
  rw [← Set.ncard_image_of_injective _ L.inj]
  congr 1
  ext w
  constructor
  · rintro ⟨i, ⟨d, long, hd, hi, anchor⟩, rfl⟩
    refine ⟨d.image e, long, Finset.image_subset_image hd, fun h => hi (L.mem_image.mp h), ?_⟩
    have : (insert i d).image e ∈ (index Λ).anchor := anchor
    rwa [Finset.image_insert] at this
  · rintro ⟨d, long, hd, hw, anchor⟩
    obtain ⟨d', hd', rfl⟩ := lift_subset hd
    obtain ⟨p, -, q, -, eq, -⟩ := id long
    have hp : p ∈ d'.image e := by simp [eq]
    obtain ⟨mem, bound⟩ := anchor_bounds anchor
    have hwp := bound w (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
    have hpv := h p (hd hp)
    have near : dist w v ≤ d₀ := by
      have := dist_triangle w p v
      have := two_sqrt_eight_le
      linarith
    obtain ⟨i, rfl⟩ := L.near w (mem (Finset.mem_insert_self _ _)) near
    refine ⟨i, ⟨d', long, hd', fun h => hw (L.mem_image.mpr h), ?_⟩, rfl⟩
    change (insert i d').image e ∈ (index Λ).anchor
    rwa [Finset.image_insert]

theorem quarterCount_eq (L : Labels Λ v e) {S : Finset κ}
    (h : ∀ w ∈ S.image e, dist w v ≤ Real.sqrt 8) :
    ((index Λ).comap e).quarterCount S = (index Λ).quarterCount (S.image e) := by
  unfold Index.quarterCount
  rw [← Set.ncard_image_of_injective _ L.image_inj]
  congr 1
  ext R
  constructor
  · rintro ⟨R, ⟨quarter, d, long, hdS, hdR⟩, rfl⟩
    exact ⟨quarter, d.image e, long, Finset.image_subset_image hdS,
      Finset.image_subset_image hdR⟩
  · rintro ⟨quarter, d, long, hdS, hdR⟩
    have quarter' : StrictQuarter Λ R := quarter
    obtain ⟨d', hd', rfl⟩ := lift_subset hdS
    obtain ⟨p, -, q, -, eq, -⟩ := id long
    have hp : p ∈ d'.image e := by simp [eq]
    obtain ⟨R', rfl⟩ := L.lift quarter'.subset fun w hw => by
      have := quarter'.dist_le hw (hdR hp)
      have := h p (hdS hp)
      have := dist_triangle w p v
      have := two_sqrt_eight_le
      linarith
    exact ⟨R', ⟨quarter, d', long, hd', L.image_subset.mp hdR⟩, rfl⟩

theorem sharpDiagonal_iff (L : Labels Λ v e) (S : Finset κ) :
    ((index Λ).comap e).sharpDiagonal S ↔ (index Λ).sharpDiagonal (S.image e) := by
  constructor
  · rintro h T sub card ⟨d, long, hd⟩
    obtain ⟨T', sub', rfl⟩ := lift_subset sub
    obtain ⟨d', hd', rfl⟩ := lift_subset hd
    exact h T' sub' ((Finset.card_image_of_injective T' L.inj).symm.trans card) ⟨d', long, hd'⟩
  · rintro h T sub card ⟨d, long, hd⟩
    exact h (T.image e) (Finset.image_subset_image sub)
      ((Finset.card_image_of_injective T L.inj).trans card)
      ⟨d.image e, long, Finset.image_subset_image hd⟩

/-- The involution respects the labelling on a quarter, which has only one diagonal. -/
theorem opposite_eq {S : Finset κ} (quarter : StrictQuarter Λ (S.image e))
    {i : κ} (hi : i ∈ S) :
    e (((index Λ).comap e).opposite S i) = (index Λ).opposite (S.image e) (e i) := by
  have image_pair (j : κ) : ({i, j} : Finset κ) ∈ ((index Λ).comap e).long ↔
      ({e i, e j} : Finset Point) ∈ (index Λ).long := by
    change ({i, j} : Finset κ).image e ∈ (index Λ).long ↔ _
    rw [Finset.image_insert, Finset.image_singleton]
  by_cases ex : ∃ j ∈ S, ({i, j} : Finset κ) ∈ ((index Λ).comap e).long
  · have ex' : ∃ q ∈ S.image e, ({e i, q} : Finset Point) ∈ (index Λ).long := by
      obtain ⟨j, hj, long⟩ := ex
      exact ⟨e j, Finset.mem_image_of_mem e hj, (image_pair j).mp long⟩
    have left := ex.choose_spec
    have right := ex'.choose_spec
    unfold Index.opposite
    rw [dite_eq_left ex, dite_eq_left ex']
    exact quarter.unique (Finset.mem_image_of_mem e hi) (Finset.mem_image_of_mem e left.1) right.1
      (long_of_mem ((image_pair _).mp left.2)) (long_of_mem right.2)
  · have ex' : ¬ ∃ q ∈ S.image e, ({e i, q} : Finset Point) ∈ (index Λ).long := by
      rintro ⟨q, hq, long⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact ex ⟨j, hj, (image_pair j).mpr long⟩
    unfold Index.opposite
    rw [dite_eq_right ex, dite_eq_right ex']

theorem simplexScore_eq (L : Labels Λ v e) {S : Finset κ} (system : QSystem Λ (S.image e))
    {a : κ} (ha : e a = v) (mem : a ∈ S) :
    ((index Λ).comap e).simplexScore e S a = (index Λ).simplexScore id (S.image e) v := by
  have hv : v ∈ S.image e := ha ▸ Finset.mem_image_of_mem e mem
  have near : ∀ w ∈ S.image e, dist w v ≤ Real.sqrt 8 := fun w hw => system.dist_le hw hv
  have context (p q : ℕ) :
      ((index Λ).comap e).context S p q ↔ (index Λ).context (S.image e) p q := by
    unfold Index.context
    rw [L.anchorCount_eq near, L.quarterCount_eq near]
  have quarter : S ∈ ((index Λ).comap e).quarter ↔ S.image e ∈ (index Λ).quarter := Iff.rfl
  have small : S ∈ ((index Λ).comap e).small ↔ S.image e ∈ (index Λ).small := Iff.rfl
  by_cases hq : S.image e ∈ (index Λ).quarter
  · have opp := opposite_eq hq mem
    rw [ha] at opp
    simp only [Index.simplexScore, context, quarter, L.sharpDiagonal_iff, Finset.image_id, opp,
      ha, id_eq, ite_eq_left hq]
    congr!
  · simp only [Index.simplexScore, quarter, small, Finset.image_id, ha, id_eq, ite_eq_right hq]
    congr!

theorem simplexCell_eq (L : Labels Λ v e) (S : Finset κ) (i : κ) :
    Index.simplexCell e S i = Index.simplexCell id (S.image e) (e i) := by
  ext x
  refine and_congr ?_ ?_
  · rw [Set.image_id, Finset.coe_image]
  · constructor
    · intro h p hp ne
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      exact h j hj fun eq => ne (by rw [eq])
    · intro h j hj ne
      exact h (e j) (Finset.mem_image_of_mem e hj) (L.inj.ne ne)

theorem transfer_eq (L : Labels Λ v e) {S : Finset κ} (system : QSystem Λ (S.image e))
    {a : κ} (ha : e a = v) (mem : a ∈ S) :
    ((index Λ).comap e).transfer e S a = (index Λ).transfer id (S.image e) v := by
  unfold Index.transfer
  rw [L.simplexScore_eq system ha mem, L.simplexCell_eq, ha, Set.image_id, Finset.coe_image, id]

/-- The score at `v` is determined by the vertices within `d₀` of `v`. -/
theorem score_eq (L : Labels Λ v e) {a : κ} (ha : e a = v) :
    ((index Λ).comap e).score e a = packingScore Λ v := by
  have sum : ∑ᶠ S ∈ {S : Finset κ | S ∈ ((index Λ).comap e).system ∧ a ∈ S},
        ((index Λ).comap e).transfer e S a =
      ∑ᶠ S ∈ {S : Finset Point | S ∈ (index Λ).system ∧ v ∈ S}, (index Λ).transfer id S v := by
    refine finsum_mem_eq_of_bijOn (fun S => S.image e) ⟨?_, L.image_inj.injOn, ?_⟩ ?_
    · rintro S ⟨system, mem⟩
      exact ⟨system, ha ▸ Finset.mem_image_of_mem e mem⟩
    · rintro S ⟨system, mem⟩
      have system' : QSystem Λ S := system
      obtain ⟨S', rfl⟩ := L.lift system'.subset fun w hw =>
        (system'.dist_le hw mem).trans sqrt_eight_le
      exact ⟨S', ⟨system, L.mem_image.mp (ha ▸ mem)⟩, rfl⟩
    · rintro S ⟨system, mem⟩
      exact L.transfer_eq system ha mem
  unfold packingScore
  rw [Index.score_eq, Index.score_eq, L.cell_eq ha, sum]

end Labels
end Relabelling

/-- The score of a labelled star is the score of the packing that it represents. -/
theorem scoreLocal : ScoreLocal := by
  rintro Λ v n f t a ⟨-, -, e, inj, range, ha, hf, rfl⟩
  have L : Labels Λ v e :=
    { inj := inj
      mem := fun i => (range.subset ⟨i, rfl⟩).1
      near := fun w hw near => range.superset ⟨hw, near⟩ }
  have eq : f = fun i => e i - v := funext hf
  rw [eq, Index.score_shift, L.score_eq ha]

end Crystal.Hales
