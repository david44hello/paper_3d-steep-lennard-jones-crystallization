-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.CellRigid

/-! A point at distance at least one from all vertices of a regular cell stays well outside the
sphere through the vertices. Hence the points of a cell are nearest to one of its vertices. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-! ### Circumscribed spheres -/

/-- The squared distance after expanding around the origin. -/
theorem dist_sq_eq (x y : E3) : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]

/-- The centroid of the model tetrahedron is the origin. -/
theorem sum_tetQ : ∑ i, tetQ i = 0 := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four, tetQ]

/-- The squared circumradius of the model tetrahedron. -/
theorem norm_tetQ_sq (i : Fin 4) : ‖tetQ i‖ ^ 2 = 3 / 8 := by
  have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [tetQ, Fin.sum_univ_three, sq_abs, mul_pow, inv_pow, h3] <;> norm_num

/-- The squared circumradius of the model octahedron. -/
theorem norm_octQ_sq (i : Fin 3 × Bool) : ‖octQ i‖ ^ 2 = 1 / 2 := by
  have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [octQ_eq]
  split_ifs <;> simp [norm_smul, h3]

/-- The gap for the model tetrahedron. -/
theorem tetQ_gap {y : E3} (hy : ∀ i, 1 ≤ dist y (tetQ i)) : 3 / 8 + 1 / 4 ≤ ‖y‖ ^ 2 := by
  have h1 : ∀ i, 1 ≤ ‖y‖ ^ 2 - 2 * ⟪y, tetQ i⟫_ℝ + 3 / 8 := by
    intro i
    rw [← norm_tetQ_sq i, ← dist_sq_eq]
    exact one_le_pow₀ (hy i)
  have h2 : ∑ i, ⟪y, tetQ i⟫_ℝ = 0 := by rw [← inner_sum, sum_tetQ, inner_zero_right]
  rw [Fin.sum_univ_four] at h2
  linarith [h1 0, h1 1, h1 2, h1 3]

/-- The gap for the model octahedron. -/
theorem octQ_gap {y : E3} (hy : ∀ i, 1 ≤ dist y (octQ i)) : 1 / 2 + 1 ≤ ‖y‖ ^ 2 := by
  have h3 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h4 : (0 : ℝ) < √2 := by positivity
  have h1 : ∀ i, 1 ≤ ‖y‖ ^ 2 - 2 * ⟪y, octQ i⟫_ℝ + 1 / 2 := by
    intro i
    rw [← norm_octQ_sq i, ← dist_sq_eq]
    exact one_le_pow₀ (hy i)
  have hin : ∀ i : Fin 3, ⟪y, (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)⟫_ℝ = y i / √2 := by
    intro i
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp; ring
  have h5 : ∀ i : Fin 3, 2 * (y i) ^ 2 ≤ (‖y‖ ^ 2 - 1 / 2) ^ 2 ∧ 0 ≤ ‖y‖ ^ 2 - 1 / 2 := by
    intro i
    have hp := h1 (i, true)
    have hm := h1 (i, false)
    rw [octQ_eq] at hp hm
    simp only [ite_true, Bool.false_eq_true, ite_false, inner_neg_right, hin] at hp hm
    have h6 : y i = √2 * (y i / √2) := by field_simp
    set w := y i / √2 with hw
    have h7 : (y i) ^ 2 = 2 * w ^ 2 := by rw [h6, mul_pow, sq (√2), h3]
    rw [h7]
    constructor
    · nlinarith
    · linarith
  have h6 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h7 := (h5 0).1
  have h8 := (h5 1).1
  have h9 := (h5 2).1
  have h10 := (h5 0).2
  nlinarith

/-- The centroid of a regular tetrahedron is the centre of the sphere of squared radius `3/8`
through its vertices, and points at distance at least one from the vertices stay outside the
sphere by at least one quarter. -/
theorem tet_gap {C : Finset E3} (hC : IsTet C) :
    (∀ x ∈ C, dist x ((1 / 4 : ℝ) • ∑ x ∈ C, x) ^ 2 = 3 / 8) ∧
    ∀ y, (∀ x ∈ C, 1 ≤ dist y x) → 1 / 4 ≤ dist y ((1 / 4 : ℝ) • ∑ x ∈ C, x) ^ 2 - 3 / 8 := by
  classical
  obtain ⟨g, hg⟩ := hC.exists_model
  have hinj : Function.Injective fun i => g (tetQ i) := by
    intro i j hij
    by_contra hne
    have h1 := dist_tetQ hne
    rw [g.injective hij, dist_self] at h1
    exact zero_ne_one h1
  have hCi : C = Finset.univ.image fun i => g (tetQ i) := by
    rw [← Finset.coe_inj, hg, Finset.coe_image, Finset.coe_univ, image_univ]
  have hlin : ∀ x, g x = g.linearIsometryEquiv x + g 0 := by
    intro x
    have h1 := g.map_vadd 0 x
    simpa using h1
  have hc : (1 / 4 : ℝ) • ∑ x ∈ C, x = g 0 := by
    rw [hCi, Finset.sum_image fun i _ j _ h => hinj h]
    have h1 : ∀ i, g (tetQ i) = g.linearIsometryEquiv (tetQ i) + g 0 := fun i => hlin _
    simp only [h1, Finset.sum_add_distrib, ← map_sum, sum_tetQ, map_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have hmem : ∀ i, g (tetQ i) ∈ C := fun i => by
    rw [← Finset.mem_coe, hg]; exact mem_range_self i
  rw [hc]
  constructor
  · intro x hx
    rw [← Finset.mem_coe, hg] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [g.dist_map, dist_zero_right, norm_tetQ_sq]
  · intro y hy
    obtain ⟨y, rfl⟩ := g.surjective y
    rw [g.dist_map, dist_zero_right]
    have h1 := tetQ_gap (y := y) fun i => by
      have h2 := hy _ (hmem i)
      rwa [g.dist_map] at h2
    linarith

/-- Points at distance at least one from the vertices of a regular octahedron stay outside the
sphere through the vertices by at least one. -/
theorem oct_gap {c : E3} {C : Finset E3} (hC : IsOctAt c C) :
    (∀ x ∈ C, dist x c ^ 2 = 1 / 2) ∧
    ∀ y, (∀ x ∈ C, 1 ≤ dist y x) → 1 ≤ dist y c ^ 2 - 1 / 2 := by
  constructor
  · intro x hx
    rw [(hC.2 x hx).1, div_pow, Real.sq_sqrt (by norm_num), one_pow]
  · intro y hy
    obtain ⟨g, rfl, hg⟩ := hC.exists_model
    obtain ⟨y, rfl⟩ := g.surjective y
    rw [g.dist_map, dist_zero_right]
    have h1 := octQ_gap (y := y) fun i => by
      have h2 : g (octQ i) ∈ C := by rw [← Finset.mem_coe, hg]; exact mem_range_self i
      have h3 := hy _ h2
      rwa [g.dist_map] at h3
    linarith

/-- The sphere through the vertices of a cell: `c` is its centre, `r` its squared radius, and
points at distance at least one from the vertices stay outside by at least one quarter. -/
structure IsCircum (C : Finset E3) (c : E3) (r : ℝ) : Prop where
  rad : ∀ x ∈ C, dist x c ^ 2 = r
  le : r ≤ 1 / 2
  gap : ∀ y, (∀ x ∈ C, 1 ≤ dist y x) → 1 / 4 ≤ dist y c ^ 2 - r

theorem IsTet.isCircum {C : Finset E3} (hC : IsTet C) :
    IsCircum C ((1 / 4 : ℝ) • ∑ x ∈ C, x) (3 / 8) :=
  ⟨(tet_gap hC).1, by norm_num, (tet_gap hC).2⟩

theorem IsOctAt.isCircum {c : E3} {C : Finset E3} (hC : IsOctAt c C) : IsCircum C c (1 / 2) :=
  ⟨(oct_gap hC).1, le_rfl, fun y hy => by linarith [(oct_gap hC).2 y hy]⟩

/-- Every cell has a circumscribed sphere with the gap property. -/
theorem exists_isCircum {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) :
    ∃ c r, IsCircum C c r := by
  rcases hC with h | ⟨c, h⟩
  · exact ⟨_, _, h.isCircum⟩
  · exact ⟨_, _, h.isCircum⟩

/-! ### Nearest sites of points in a cell -/

/-- A linear inequality on a set holds on its convex hull. -/
theorem inner_le_of_mem_convexHull {S : Set E3} {v z : E3} {t : ℝ} (h : ∀ x ∈ S, ⟪x, v⟫_ℝ ≤ t)
    (hz : z ∈ convexHull ℝ S) : ⟪z, v⟫_ℝ ≤ t := by
  have h1 : Convex ℝ {x : E3 | ⟪x, v⟫_ℝ ≤ t} :=
    convex_halfSpace_le ⟨fun x y => inner_add_left _ _ _, fun c x => by
      rw [real_inner_smul_left, smul_eq_mul]⟩ t
  exact convexHull_min (fun x hx => h x hx) h1 hz

/-- A point in the hull of points on a sphere is close to one of them. -/
theorem exists_near_vertex {C : Finset E3} {c z : E3} {r : ℝ} (hr : ∀ x ∈ C, dist x c ^ 2 = r)
    (hz : z ∈ convexHull ℝ (C : Set E3)) : ∃ x ∈ C, dist x z ^ 2 ≤ r - dist z c ^ 2 := by
  by_contra! h
  have hexp : ∀ x : E3, dist x c ^ 2 = dist x z ^ 2 + 2 * ⟪x - z, z - c⟫_ℝ + dist z c ^ 2 := by
    intro x
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_add_sq_real, sub_add_sub_cancel]
  have h1 : Convex ℝ {x : E3 | ⟪x, z - c⟫_ℝ < ⟪z, z - c⟫_ℝ} :=
    convex_halfSpace_lt ⟨fun x y => inner_add_left _ _ _, fun c x => by
      rw [real_inner_smul_left, smul_eq_mul]⟩ _
  have h2 : (C : Set E3) ⊆ {x : E3 | ⟪x, z - c⟫_ℝ < ⟪z, z - c⟫_ℝ} := by
    intro x hx
    have h3 := h x hx
    have h4 := hexp x
    rw [hr x hx, inner_sub_left] at h4
    change ⟪x, z - c⟫_ℝ < ⟪z, z - c⟫_ℝ
    linarith
  have h5 : ⟪z, z - c⟫_ℝ < ⟪z, z - c⟫_ℝ := convexHull_min h2 h1 hz
  exact lt_irrefl _ h5

/-- For a point `z` of a cell and a point `y` at distance at least one from all vertices, some
vertex is nearer to `z` than `y`, with a gap of one quarter in the squared distances. -/
theorem nearest_gap {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) {y z : E3}
    (hy : ∀ x ∈ C, 1 ≤ dist y x) (hz : z ∈ convexHull ℝ (C : Set E3)) :
    ∃ x ∈ C, dist x z ^ 2 ≤ 1 / 2 ∧ dist x z ^ 2 + 1 / 4 ≤ dist y z ^ 2 := by
  rcases hC with hC | ⟨c, hC⟩
  · obtain ⟨hr, hgap⟩ := tet_gap hC
    set c := (1 / 4 : ℝ) • ∑ x ∈ C, x
    obtain ⟨x, hx, hxz⟩ := exists_near_vertex hr hz
    have h0 := sq_nonneg (dist z c)
    refine ⟨x, hx, by linarith, ?_⟩
    -- the difference of two squared distances is affine
    have hdiff : ∀ x : E3, dist y x ^ 2 - dist x c ^ 2
        = ‖y‖ ^ 2 - ‖c‖ ^ 2 - 2 * ⟪x, y - c⟫_ℝ := by
      intro x
      rw [dist_sq_eq, dist_sq_eq, inner_sub_right, real_inner_comm x y]
      ring
    have h1 : ⟪z, y - c⟫_ℝ ≤ (‖y‖ ^ 2 - ‖c‖ ^ 2 - 5 / 8) / 2 := by
      refine inner_le_of_mem_convexHull (fun w hw => ?_) hz
      have h2 := hdiff w
      have h3 : 1 ≤ dist y w ^ 2 := one_le_pow₀ (hy w hw)
      rw [hr w hw] at h2
      linarith
    have h4 := hdiff z
    linarith
  · obtain ⟨hr, hgap⟩ := oct_gap hC
    obtain ⟨x, hx, hxz⟩ := exists_near_vertex hr hz
    have h0 := sq_nonneg (dist z c)
    refine ⟨x, hx, by linarith, ?_⟩
    have h1 := hgap y hy
    have h2 := dist_triangle y z c
    have h3 := sq_nonneg (dist x z)
    have h4 : 0 ≤ dist y z := dist_nonneg
    have h5 : 0 ≤ dist z c := dist_nonneg
    have h6 : dist y c ^ 2 ≤ (dist y z + dist z c) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
    -- with `a = |y - z|` and `t = |z - c|` the claim follows from `(a + t)² ≥ 3/2`
    nlinarith [sq_nonneg (dist y z - 3 * dist z c), sq_nonneg (dist y z - dist z c)]

/-- Points of an actual cell are weighted means of the actual vertices. -/
theorem mem_act_iff {φ : E3 → E3} {C : Finset E3} {z : E3} : z ∈ act φ C ↔ ∃ w : E3 → ℝ,
    (∀ y ∈ C, 0 ≤ w y) ∧ ∑ y ∈ C, w y = 1 ∧ ∑ y ∈ C, w y • φ y = z := by
  classical
  constructor
  · intro hz
    refine convexHull_min (t := {z | ∃ w : E3 → ℝ, (∀ y ∈ C, 0 ≤ w y) ∧ ∑ y ∈ C, w y = 1 ∧
      ∑ y ∈ C, w y • φ y = z}) ?_ ?_ hz
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun y => if y = x then 1 else 0, fun y _ => by dsimp only; split_ifs <;> norm_num,
        ?_, ?_⟩
      · rw [Finset.sum_ite_eq' C x, ite_eq_left (Finset.mem_coe.mp hx)]
      · simp only [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' C x, ite_eq_left (Finset.mem_coe.mp hx)]
    · rintro _ ⟨v, hv0, hv1, rfl⟩ _ ⟨w, hw0, hw1, rfl⟩ s t hs ht hst
      refine ⟨fun y => s * v y + t * w y, fun y hy => ?_, ?_, ?_⟩
      · have := hv0 y hy
        have := hw0 y hy
        positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1, mul_one,
          mul_one, hst]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun y hy =>
      subset_convexHull ℝ _ (mem_image_of_mem φ hy)

/-- The gap survives a perturbation: in a cell whose vertices move by at most `1/100`, every point
is strictly nearer to some moved vertex than to a point that comes from outside the cell. -/
theorem nearest_gap_perturbed {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) {φ : E3 → E3}
    {y y' z' : E3} (hφ : ∀ x ∈ C, dist (φ x) x ≤ 1 / 100) (hyy : dist y' y ≤ 1 / 100)
    (hy : ∀ x ∈ C, 1 ≤ dist y x) (hz : z' ∈ act φ C) : ∃ x ∈ C, dist (φ x) z' < dist y' z' := by
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_act_iff.mp hz
  set z' := ∑ y ∈ C, w y • φ y
  set z := ∑ y ∈ C, w y • y with hzdef
  have hzC : z ∈ convexHull ℝ (C : Set E3) := (convex_convexHull ℝ _).sum_mem hw0 hw1
    fun y hy => subset_convexHull ℝ _ hy
  have hzz : dist z z' ≤ 1 / 100 := by
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ y ∈ C, (w y • φ y - w y • y)‖ ≤ ∑ y ∈ C, w y * (1 / 100) := by
          refine norm_sum_le_of_le _ fun y hy => ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 y hy), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hφ y hy) (hw0 y hy)
      _ = 1 / 100 := by rw [← Finset.sum_mul, hw1, one_mul]
  obtain ⟨x, hx, h1, h2⟩ := nearest_gap hC hy hzC
  refine ⟨x, hx, ?_⟩
  have h3 := dist_triangle4 (φ x) x z z'
  have h4 := dist_triangle4 y y' z' z
  have h5 := hφ x hx
  rw [dist_comm] at hyy
  rw [dist_comm z' z] at h4
  have h6 : 0 ≤ dist x z := dist_nonneg
  have h7 : 0 ≤ dist y z := dist_nonneg
  have h8 : dist x z ≤ 1 := by nlinarith
  have h9 : dist x z + 4 / 100 < dist y z := by
    by_contra! h
    nlinarith
  linarith

end Crystal.Cells
