-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Basic
import Mathlib

/-!
# The ordinary and the modified cells partition space

Almost every point has different distances from all vertices and lies on no frontier of a cube
or of the shadow of a barrier. Near such a point the set of visible vertices is constant, so the
closures in the definition of the modified cells add nothing there.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales Filter Topology
open scoped Classical

/-! ### Null sets and countability -/

theorem Packing.countable {M : Set Point} (h : Packing M) : M.Countable := by
  have : M = ⋃ n : ℕ, {w | w ∈ M ∧ dist w 0 ≤ n} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_and_left]
    exact ⟨fun hw => ⟨hw, exists_nat_ge _⟩, fun hw => hw.1⟩
  rw [this]
  exact Set.countable_iUnion fun n => (h.finite 0 n).countable

theorem ae_dist_ne {a b : Point} (ne : a ≠ b) : ∀ᵐ x : Point, dist x a ≠ dist x b := by
  have null := Measure.addHaar_affineSubspace (volume : Measure Point)
    (AffineSubspace.perpBisector a b) (by rwa [Ne, AffineSubspace.perpBisector_eq_top])
  rw [ae_iff]
  refine measure_mono_null ?_ null
  intro x hx
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (not_not.mp hx)

/-- Almost every point has different distances from all vertices. -/
theorem ae_distinct {M : Set Point} (h : Packing M) :
    ∀ᵐ x : Point, ∀ i ∈ M, ∀ j ∈ M, i ≠ j → dist x i ≠ dist x j := by
  have count := Packing.countable h
  refine (ae_ball_iff count).mpr fun i _ => (ae_ball_iff count).mpr fun j _ => ?_
  by_cases eq : i = j
  · exact Eventually.of_forall fun _ ne => absurd eq ne
  · exact (ae_dist_ne eq).mono fun _ hx _ => hx

theorem ae_double {P : Point → Prop} (h : ∀ᵐ y : Point, P y) :
    ∀ᵐ x : Point, P ((2 : ℝ) • x) := by
  rw [ae_iff] at h ⊢
  have : {x : Point | ¬ P ((2 : ℝ) • x)} = (fun x : Point => (2 : ℝ) • x) ⁻¹' {y | ¬ P y} := rfl
  rw [this, Measure.addHaar_preimage_smul _ (two_ne_zero' ℝ), h, mul_zero]

/-- Off the frontier, membership is locally constant. -/
theorem eventually_mem_iff {C : Set Point} {y : Point} (hy : y ∉ frontier C) :
    ∀ᶠ z in 𝓝 y, (z ∈ C ↔ y ∈ C) := by
  by_cases mem : y ∈ C
  · have : y ∈ interior C := by
      by_contra h
      exact hy ⟨subset_closure mem, h⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp this] with z hz
    exact iff_of_true hz mem
  · have : y ∉ closure C := fun h => hy ⟨h, fun h' => mem (interior_subset h')⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with z hz
    exact iff_of_false (fun h => hz (subset_closure h)) mem

/-! ### Shadows of convex sets -/

/-- The points whose segment to `i` meets `C`. -/
def shadow (C : Set Point) (i : Point) : Set Point := {z | (segment ℝ z i ∩ C).Nonempty}

theorem shadow_convex {C : Set Point} (hC : Convex ℝ C) (i : Point) :
    Convex ℝ (shadow C i) := by
  rintro z ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, hp⟩ w ⟨q, ⟨c, d, hc, hd, hcd, rfl⟩, hq⟩ s t hs ht hst
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith only [hab]
    rw [zero_smul, zero_add, one_smul] at hp
    exact ⟨i, right_mem_segment ℝ _ _, hp⟩
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : d = 1 := by linarith only [hcd]
    rw [zero_smul, zero_add, one_smul] at hq
    exact ⟨i, right_mem_segment ℝ _ _, hq⟩
  have one : 1 ≤ s / a + t / c := by
    have h1 : s ≤ s / a := le_div_self hs ha (by linarith only [hab, hb])
    have h2 : t ≤ t / c := le_div_self ht hc (by linarith only [hcd, hd])
    linarith only [h1, h2, hst]
  have pos : 0 < s / a + t / c := one_pos.trans_le one
  refine ⟨(s / a / (s / a + t / c)) • (a • z + b • i) +
    (t / c / (s / a + t / c)) • (c • w + d • i), ?_, ?_⟩
  · refine ⟨1 / (s / a + t / c), 1 - 1 / (s / a + t / c), by positivity, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one pos]
      exact one
    · obtain rfl : b = 1 - a := by linarith only [hab]
      obtain rfl : d = 1 - c := by linarith only [hcd]
      have e₁ : s / a / (s / a + t / c) * a = s * (1 / (s / a + t / c)) := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ha.ne', mul_one_div]
      have e₂ : t / c / (s / a + t / c) * c = t * (1 / (s / a + t / c)) := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hc.ne', mul_one_div]
      have e₃ : s / a / (s / a + t / c) + t / c / (s / a + t / c) = 1 := by
        rw [← add_div, div_self pos.ne']
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(z k - i k)) * e₁ - (w k - i k) * e₂ - i k * e₃ +
        1 / (s / a + t / c) * i k * hst
  · refine hC hp hq (by positivity) (by positivity) ?_
    rw [← add_div, div_self pos.ne']

/-! ### Barriers -/

theorem barrier_basic {M : Set Point} {T : Finset Point} (h : (index M).barrier T) :
    ↑T ⊆ M ∧ ∀ v ∈ T, ∀ w ∈ T, dist v w ≤ Real.sqrt 8 := by
  obtain ⟨-, h | ⟨S, hS, sub⟩⟩ := h
  · refine ⟨fun v hv => (h v hv).1, fun v hv w hw => ?_⟩
    by_cases eq : v = w
    · rw [eq, dist_self]
      positivity
    · obtain ⟨a, -, b, -, -, pair, d⟩ := (h v hv).2 w hw eq
      have d' := d.trans two_t₀_lt.le
      have hv' : v ∈ ({a, b} : Finset Point) := by simp [← pair]
      have hw' : w ∈ ({a, b} : Finset Point) := by simp [← pair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact absurd rfl eq
      · exact d'
      · rwa [dist_comm]
      · exact absurd rfl eq
  · have b := QSystem.basic hS
    exact ⟨fun v hv => b.1 (sub hv), fun v hv w hw => b.2.2 v (sub hv) w (sub hw)⟩

/-- The relative interior of a barrier. -/
def core (T : Finset Point) : Set Point :=
  intrinsicInterior ℝ (convexHull ℝ (id '' (T : Set Point)))

theorem core_convex (T : Finset Point) : Convex ℝ (core T) :=
  convex_iff_openSegment_subset.mpr fun _ hx _ hy =>
    (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx (subset_intrinsicClosure (intrinsicInterior_subset hy))

theorem core_dist {M : Set Point} {T : Finset Point} (h : (index M).barrier T) {p v : Point}
    (hp : p ∈ core T) (hv : v ∈ T) : dist p v ≤ Real.sqrt 8 := by
  have sub : convexHull ℝ (id '' (T : Set Point)) ⊆ Metric.closedBall v (Real.sqrt 8) := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨w, hw, rfl⟩
    exact (barrier_basic h).2 w hw v hv
  exact sub (intrinsicInterior_subset hp)

theorem obstructed_iff {M : Set Point} {x i : Point} :
    (index M).obstructed id x i ↔ ∃ T, (index M).barrier T ∧ x ∈ shadow (core T) i := Iff.rfl

/-! ### Cubes -/

/-- The cube of side four around `i`. -/
def cube (i : Point) : Set Point := {x | ∀ k, |x k - i k| ≤ 2}

theorem cube_convex (i : Point) : Convex ℝ (cube i) := by
  intro x hx y hy a b ha hb hab k
  have h1 := abs_le.mp (hx k)
  have h2 := abs_le.mp (hy k)
  have eq : (a • x + b • y) k - i k = a * (x k - i k) + b * (y k - i k) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination i k * hab
  rw [eq, abs_le]
  constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, ha, hb, hab]

theorem cube_dist {x i : Point} (h : x ∈ cube i) : dist x i ≤ 2 * Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq, show 2 * Real.sqrt 3 = Real.sqrt 12 by
    rw [show (12:ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_three]
  have (k : Fin 3) : dist (x k) (i k) ^ 2 ≤ 4 := by
    have := h k
    rw [Real.dist_eq]
    nlinarith only [this, abs_nonneg (x k - i k)]
  linarith only [this 0, this 1, this 2]

theorem root_three : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
theorem root_eight : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-! ### Points in general position -/

/-- A point with different distances from all vertices, off the frontiers of all cubes and of
all shadows of barriers. -/
structure Regular (M : Set Point) (y : Point) : Prop where
  distinct : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → dist y i ≠ dist y j
  cubes : ∀ i ∈ M, y ∉ frontier (cube i)
  shadows : ∀ i ∈ M, ∀ T, (index M).barrier T → y ∉ frontier (shadow (core T) i)

theorem barriers_countable {M : Set Point} (h : Packing M) :
    {T | (index M).barrier T}.Countable := by
  have count := Set.countable_ofPred_finite_subset (Packing.countable h)
  refine (count.preimage (f := fun T : Finset Point => (T : Set Point))
    Finset.coe_injective).mono ?_
  intro T hT
  exact ⟨T.finite_toSet, (barrier_basic hT).1⟩

theorem ae_regular {M : Set Point} (h : Packing M) : ∀ᵐ y : Point, Regular M y := by
  have count := Packing.countable h
  have off {C : Set Point} (hC : Convex ℝ C) : ∀ᵐ y : Point, y ∉ frontier C :=
    measure_eq_zero_iff_ae_notMem.mp (hC.addHaar_frontier volume)
  have h2 : ∀ᵐ y : Point, ∀ i ∈ M, y ∉ frontier (cube i) :=
    (ae_ball_iff count).mpr fun i _ => off (cube_convex i)
  have h3 : ∀ᵐ y : Point, ∀ i ∈ M, ∀ T ∈ {T | (index M).barrier T},
      y ∉ frontier (shadow (core T) i) :=
    (ae_ball_iff count).mpr fun i _ => (ae_ball_iff (barriers_countable h)).mpr fun T _ =>
      off (shadow_convex (core_convex T) i)
  filter_upwards [ae_distinct h, h2, h3] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Near a point in general position the visible vertices do not change. -/
theorem visible_eventually {M : Set Point} (h : Packing M) {y : Point} (hy : Regular M y) :
    ∀ᶠ z in 𝓝 y, (index M).visible id z = (index M).visible id y := by
  have fin := h.finite y 8
  have cubes : ∀ᶠ z in 𝓝 y, ∀ i ∈ fin.toFinset, (z ∈ cube i ↔ y ∈ cube i) :=
    (eventually_all_finset _).mpr fun i hi =>
      eventually_mem_iff (hy.cubes i (fin.mem_toFinset.mp hi).1)
  have shadows : ∀ᶠ z in 𝓝 y, ∀ i ∈ fin.toFinset, ∀ T ∈ fin.toFinset.powerset,
      (index M).barrier T → (z ∈ shadow (core T) i ↔ y ∈ shadow (core T) i) := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun T _ => ?_
    by_cases bar : (index M).barrier T
    · exact (eventually_mem_iff (hy.shadows i (fin.mem_toFinset.mp hi).1 T bar)).mono
        fun _ hz _ => hz
    · exact Eventually.of_forall fun _ hT => absurd hT bar
  have r3 := root_three
  have r8 := root_eight
  filter_upwards [cubes, shadows, Metric.ball_mem_nhds y one_pos] with z hc hs hz
  rw [Metric.mem_ball] at hz
  have near {x i : Point} (hx : dist x y < 1) (hi : i ∈ M) (c : x ∈ cube i) :
      i ∈ fin.toFinset := by
    have h1 := cube_dist c
    have h2 := dist_triangle_left i y x
    exact fin.mem_toFinset.mpr ⟨hi, by linarith only [h1, h2, hx, r3]⟩
  have small {x i : Point} (hx : dist x y < 1) (c : x ∈ cube i) {T : Finset Point}
      (bar : (index M).barrier T) (sh : x ∈ shadow (core T) i) :
      T ∈ fin.toFinset.powerset := by
    obtain ⟨p, hp, hT⟩ := sh
    rw [Finset.mem_powerset]
    intro v hv
    refine fin.mem_toFinset.mpr ⟨(barrier_basic bar).1 hv, ?_⟩
    have h1 := core_dist bar hT hv
    have h2 := cube_dist c
    have h3 : dist p x ≤ dist x i := by
      have : segment ℝ x i ⊆ Metric.closedBall x (dist x i) :=
        (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self dist_nonneg)
          (by rw [Metric.mem_closedBall, dist_comm])
      exact this hp
    have h4 := dist_triangle_left v y p
    have h5 := dist_triangle p x y
    linarith only [h1, h2, h3, h4, h5, hx, r3, r8]
  have self : dist y y < 1 := by
    rw [dist_self]
    exact one_pos
  ext i
  constructor
  · rintro ⟨hi, c, clear⟩
    have mem := near hz hi c
    have c' := (hc i mem).mp c
    refine ⟨hi, c', fun ⟨T, bar, sh⟩ => clear ⟨T, bar, ?_⟩⟩
    exact (hs i mem T (small self c' bar sh) bar).mpr sh
  · rintro ⟨hi, c', clear⟩
    have mem := near self hi c'
    have c := (hc i mem).mpr c'
    refine ⟨hi, c, fun ⟨T, bar, sh⟩ => clear ⟨T, bar, ?_⟩⟩
    exact (hs i mem T (small hz c bar sh) bar).mp sh

/-! ### The assigned vertex -/

theorem exists_closest {M : Set Point} (sat : Saturated M) (y : Point) :
    ∃ i ∈ M, dist y i < 2 ∧ ∀ j ∈ M, dist y i ≤ dist y j := by
  obtain ⟨v, hv, near⟩ := sat.2 y
  obtain ⟨i, hi, low⟩ := Set.exists_min_image _ (fun w => dist y w) (sat.1.finite y 2)
    ⟨v, hv, by rw [dist_comm]; exact near.le⟩
  refine ⟨i, hi.1, (low v ⟨hv, by rw [dist_comm]; exact near.le⟩).trans_lt near, fun j hj => ?_⟩
  by_cases d : dist j y ≤ 2
  · exact low j ⟨hj, d⟩
  · have := hi.2
    rw [dist_comm y i, dist_comm y j]
    linarith only [this, d]

theorem exists_assigned {M : Set Point} (sat : Saturated M) {y : Point} (hy : Regular M y) :
    ∃ i ∈ M, (index M).assigned id y i := by
  have gen : (index M).generic id y := fun i hi j hj ne _ _ => hy.distinct i hi j hj ne
  by_cases empty : (index M).visible id y = ∅
  · obtain ⟨i, hi, near, low⟩ := exists_closest sat y
    have : (1:ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    exact ⟨i, hi, gen, Or.inr ⟨empty, hi, by simp only [id]; linarith only [near, this], low⟩⟩
  · have fin : ((index M).visible id y).Finite := by
      refine (sat.1.finite y (2 * Real.sqrt 3)).subset fun i hi => ⟨hi.1, ?_⟩
      rw [dist_comm]
      exact cube_dist hi.2.1
    obtain ⟨i, hi, low⟩ := Set.exists_min_image _ (fun w => dist y w) fin
      (Set.nonempty_iff_ne_empty.mpr empty)
    exact ⟨i, hi.1, gen, Or.inl ⟨hi, low⟩⟩

theorem assigned_unique {M : Set Point} {y i j : Point} (hy : Regular M y)
    (hi : (index M).assigned id y i) (hj : (index M).assigned id y j) : i = j := by
  by_contra ne
  rcases hi.2 with ⟨vi, li⟩ | ⟨ei, vi, -, li⟩ <;> rcases hj.2 with ⟨vj, lj⟩ | ⟨ej, vj, -, lj⟩
  · exact hy.distinct i vi.1 j vj.1 ne (le_antisymm (li j vj) (lj i vi))
  · rw [ej] at vi
    exact vi
  · rw [ei] at vj
    exact vj
  · exact hy.distinct i vi j vj ne (le_antisymm (li j vj) (lj i vi))

/-- At a point in general position the closure of a cell adds nothing. -/
theorem mem_cell_iff {M : Set Point} (sat : Saturated M) {y i : Point} (hy : Regular M y) :
    y ∈ (index M).cell id i ↔ (index M).assigned id y i := by
  refine ⟨fun mem => ?_, fun h => subset_closure h⟩
  have often : ∃ᶠ z in 𝓝 y, (index M).assigned id z i := mem_closure_iff_frequently.mp mem
  have both := often.and_eventually (visible_eventually sat.1 hy)
  have limit {j : Point} (h : ∃ᶠ z in 𝓝 y, dist z i ≤ dist z j) : dist y i ≤ dist y j :=
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).mem_of_frequently_of_tendsto h tendsto_id
  refine ⟨fun a ha b hb ne _ _ => hy.distinct a ha b hb ne, ?_⟩
  by_cases empty : (index M).visible id y = ∅
  · have far : ∃ᶠ z in 𝓝 y, i ∈ M ∧ ∀ j ∈ M, dist z i ≤ dist z j := by
      refine both.mono fun z hz => ?_
      rcases hz.1.2 with ⟨vis, -⟩ | ⟨-, hi, -, low⟩
      · rw [hz.2, empty] at vis
        exact absurd vis (Set.notMem_empty _)
      · exact ⟨hi, low⟩
    have hi := far.exists.choose_spec.1
    have low : ∀ j ∈ M, dist y i ≤ dist y j := fun j hj => limit (far.mono fun z hz => hz.2 j hj)
    obtain ⟨v, hv, near⟩ := sat.2 y
    have h1 := low v hv
    have : (1:ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    exact Or.inr ⟨empty, hi, by simp only [id]; linarith only [near, h1, this], low⟩
  · have close : ∃ᶠ z in 𝓝 y, i ∈ (index M).visible id y ∧
        ∀ j ∈ (index M).visible id y, dist z i ≤ dist z j := by
      refine both.mono fun z hz => ?_
      rcases hz.1.2 with ⟨vis, low⟩ | ⟨none, -⟩
      · rw [hz.2] at vis low
        exact ⟨vis, low⟩
      · rw [hz.2] at none
        exact absurd none empty
    exact Or.inl ⟨close.exists.choose_spec.1,
      fun j hj => limit (close.mono fun z hz => hz.2 j hj)⟩

/-! ### The two partitions -/

section
variable {Λ : Set Point} (sat : Saturated (double Λ))
include sat

/-- Almost every point is assigned to exactly one vertex, and the closures add a null set. -/
theorem modified_partition :
    (∀ᵐ x : Point, ∃! i, i ∈ Λ ∧ x ∈ modified Λ i) ∧
      ∀ i ∈ Λ, NullMeasurableSet (modified Λ i) := by
  constructor
  · filter_upwards [ae_double (ae_regular sat.1)] with x hx
    obtain ⟨_, ⟨i, hi, rfl⟩, as⟩ := exists_assigned sat hx
    refine ⟨i, ⟨hi, (mem_cell_iff sat hx).mpr as⟩, fun j hj => ?_⟩
    exact smul_right_injective Point (two_ne_zero' ℝ)
      (assigned_unique hx ((mem_cell_iff sat hx).mp hj.2) as)
  · intro i _
    have closed : IsClosed (modified Λ i) :=
      isClosed_closure.preimage (continuous_const_smul (2:ℝ))
    exact closed.measurableSet.nullMeasurableSet

/-- The ordinary cells partition space up to a null set, with radius at most one. -/
theorem ordinary_partition :
    (∀ᵐ x : Point, ∃! i, i ∈ Λ ∧ x ∈ ordinary Λ i) ∧
      (∀ i ∈ Λ, MeasurableSet (ordinary Λ i)) ∧
      ∀ i ∈ Λ, ordinary Λ i ⊆ Metric.closedBall i 1 := by
  have scale (x j : Point) : dist ((2:ℝ) • x) ((2:ℝ) • j) = 2 * dist x j := by
    rw [dist_smul₀, Real.norm_ofNat]
  refine ⟨?_, fun i _ => ?_, fun i _ x hx => ?_⟩
  · filter_upwards [ae_double (ae_distinct sat.1)] with x hx
    obtain ⟨_, ⟨i, hi, rfl⟩, -, low⟩ := exists_closest sat ((2:ℝ) • x)
    have mem : x ∈ ordinary Λ i := by
      intro j hj
      have := low _ ⟨j, hj, rfl⟩
      simp only [scale] at this
      linarith only [this]
    refine ⟨i, ⟨hi, mem⟩, fun j hj => ?_⟩
    by_contra ne
    refine hx _ ⟨j, hj.1, rfl⟩ _ ⟨i, hi, rfl⟩
      (fun h => ne (smul_right_injective Point (two_ne_zero' ℝ) h)) ?_
    simp only [scale]
    rw [le_antisymm (hj.2 i hi) (mem j hj.1)]
  · have : ordinary Λ i = ⋂ j ∈ Λ, {x | dist x i ≤ dist x j} := by
      ext x
      simp only [ordinary, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    exact (isClosed_biInter fun j _ => isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  · obtain ⟨_, ⟨k, hk, rfl⟩, d⟩ := sat.2 ((2:ℝ) • x)
    rw [scale] at d
    have := hx k hk
    rw [Metric.mem_closedBall]
    linarith only [this, d]

end

end Crystal.Volume
