-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.ChartCover

/-! In an accurate chart the Voronoi cell of a site lies in the union of the actual cells at this
site, and every actual cell is divided among its vertices. The actual cells do not depend on the
chart. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3 Bar)
open scoped InnerProductSpace

/-- The part of an actual cell whose points are at least as near to the vertex `i` as to all other
vertices. -/
def share (φ : E3 → E3) (C : Finset E3) (i : E3) : Set E3 :=
  {z ∈ act φ C | ∀ j ∈ C, dist z (φ i) ≤ dist z (φ j)}

/-! ### Shares of one cell -/

theorem isClosed_share (φ : E3 → E3) (C : Finset E3) (i : E3) : IsClosed (share φ C i) := by
  have e : share φ C i = act φ C ∩ ⋂ j ∈ C, {z | dist z (φ i) ≤ dist z (φ j)} := by
    ext z
    simp only [share, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (isCompact_act φ C).isClosed.inter (isClosed_biInter fun j _ =>
    isClosed_le (by fun_prop) (by fun_prop))

theorem share_subset_act (φ : E3 → E3) (C : Finset E3) (i : E3) : share φ C i ⊆ act φ C :=
  fun _ hz => hz.1

theorem volume_act_ne_top (φ : E3 → E3) (C : Finset E3) : volume (act φ C) ≠ ⊤ :=
  (isCompact_act φ C).measure_ne_top

theorem volume_share_ne_top (φ : E3 → E3) (C : Finset E3) (i : E3) : volume (share φ C i) ≠ ⊤ :=
  measure_ne_top_of_subset (share_subset_act φ C i) (volume_act_ne_top φ C)

/-- The shares of the vertices cover a cell. -/
theorem act_eq_iUnion_share (φ : E3 → E3) {C : Finset E3} (hC : C.Nonempty) :
    act φ C = ⋃ i ∈ C, share φ C i := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hz
    obtain ⟨i, hi, hmin⟩ := C.exists_min_image (fun i => dist z (φ i)) hC
    exact ⟨i, hi, hz, hmin⟩
  · rintro ⟨i, -, hz⟩
    exact hz.1

/-- The shares of two vertices with different images overlap in a null set. -/
theorem volume_share_inter (φ : E3 → E3) {C : Finset E3} {i j : E3} (hi : i ∈ C) (hj : j ∈ C)
    (hij : φ i ≠ φ j) : volume (share φ C i ∩ share φ C j) = 0 := by
  have h0 : volume (AffineSubspace.perpBisector (φ i) (φ j) : Set E3) = 0 :=
    Measure.addHaar_affineSubspace _ _ fun h => hij (AffineSubspace.perpBisector_eq_top.1 h)
  refine measure_mono_null ?_ h0
  rintro z ⟨h1, h2⟩
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.2 (le_antisymm (h1.2 j hj) (h2.2 i hi))

/-- The volumes of the shares of a cell add up to the volume of the cell. -/
theorem sum_volume_share {φ : E3 → E3} {C : Finset E3} (hC : C.Nonempty)
    (hφ : InjOn φ (C : Set E3)) :
    ∑ i ∈ C, volume.real (share φ C i) = volume.real (act φ C) := by
  rw [act_eq_iUnion_share φ hC, measureReal_biUnion_finset₀ ?_
    (fun i _ => (isClosed_share φ C i).measurableSet.nullMeasurableSet)
    (fun i _ => volume_share_ne_top φ C i)]
  exact fun i hi j hj hij => volume_share_inter φ hi hj fun h => hij (hφ hi hj h)

/-! ### Distances in a chart -/

section Chart
variable {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3} {D : Set E3}

/-- A chart changes distances by at most twice its tolerance. -/
theorem AChart.abs_dist_sub_le (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {x y : E3}
    (hx : x ∈ D) (hy : y ∈ D) : |dist (φ x) (φ y) - dist x y| ≤ 2 / 100 := by
  have h1 := (h.near x hx).2
  have h2 := (h.near y hy).2
  have h3 := dist_triangle4 (φ x) x y (φ y)
  have h4 := dist_triangle4 x (φ x) (φ y) y
  rw [dist_comm y (φ y)] at h3
  rw [dist_comm x (φ x)] at h4
  rw [abs_le]
  constructor <;> linarith

/-- The map of a chart is injective on its domain. -/
theorem AChart.injOn (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) : InjOn φ D := by
  intro x hx y hy hxy
  by_contra hne
  have h1 : 1 ≤ dist x y := one_le_dist_of_site h.adj (h.sub hx).1 (h.sub hy).1 hne
  have h2 := (abs_le.mp (h.abs_dist_sub_le hε hx hy)).1
  rw [hxy, dist_self] at h2
  linarith

/-- Actual contacts come from ideal contacts. -/
theorem AChart.dist_eq_one (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {x y : E3} (hx : x ∈ D)
    (hy : y ∈ D) (hne : x ≠ y) (hd : dist (φ x) (φ y) < 1.1) : dist x y = 1 := by
  have h1 := (abs_le.mp (h.abs_dist_sub_le hε hx hy)).1
  norm_num at hd
  rcases dist_site_cases h.adj (h.sub hx).1 (h.sub hy).1 hne with h2 | h2 | h2
  · exact h2
  · have h3 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · have h3 : (7 / 5 : ℝ) ≤ √(8 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

/-- Actual pairs at distance about `√2` come from ideal pairs at distance `√2`. -/
theorem AChart.dist_eq_sqrt_two (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {x y : E3}
    (hx : x ∈ D) (hy : y ∈ D) (hd : 1.3 < dist (φ x) (φ y)) (hd' : dist (φ x) (φ y) < 1.5) :
    dist x y = √2 := by
  have h1 := abs_le.mp (h.abs_dist_sub_le hε hx hy)
  norm_num at hd hd'
  have hne : x ≠ y := by
    rintro rfl
    rw [dist_self] at hd
    norm_num at hd
  rcases dist_site_cases h.adj (h.sub hx).1 (h.sub hy).1 hne with h2 | h2 | h2
  · linarith [h1.1, h1.2]
  · exact h2
  · have h3 : (8 / 5 : ℝ) ≤ √(8 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [h1.1, h1.2]

/-- The vertices of a cell inside the chart belong to its domain. -/
theorem AChart.cell_subset_dom (h : AChart X o r ε σ φ D) {C : Finset E3} (hC : C ∈ cells (Bar σ))
    (hCb : (C : Set E3) ⊆ closedBall o (r - 2)) : (C : Set E3) ⊆ D := fun _ hx =>
  h.mem_dom (hC.1 hx) ((mem_closedBall.mp (hCb hx)).trans (by linarith))

/-- The cells at a site near the centre lie inside the chart. -/
theorem cell_subset_closedBall {C : Finset E3} (hC : C ∈ cells (Bar σ)) {y : E3} (hy : y ∈ C)
    (hyo : dist y o ≤ r - 5) : (C : Set E3) ⊆ closedBall o (r - 2) := by
  intro x hx
  have h1 := dist_le_of_mem_cell hC.2 hx hy
  have h2 : (√2 : ℝ) ≤ 142 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 := dist_triangle x y o
  rw [mem_closedBall]
  linarith

/-! ### Cells and Voronoi cells -/

/-- For a point of an actual cell, every point of `X` outside the cell is farther away than some
vertex. -/
theorem exists_nearer_vertex (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {C : Finset E3}
    (hC : C ∈ cells (Bar σ)) (hCb : (C : Set E3) ⊆ closedBall o (r - 2)) {z x' : E3}
    (hz : z ∈ act φ C) (hx' : x' ∈ X) (hx'C : x' ∉ φ '' (C : Set E3)) :
    ∃ v ∈ C, dist z (φ v) < dist z x' := by
  have hCD := h.cell_subset_dom hC hCb
  have hφ : ∀ x ∈ C, dist (φ x) x ≤ 1 / 100 := fun x hx => (h.near x (hCD hx)).2.trans hε
  by_cases hx'o : dist x' o ≤ r
  · obtain ⟨y, hy, rfl⟩ := h.onto ⟨hx', hx'o⟩
    have hyC : y ∉ C := fun h1 => hx'C (mem_image_of_mem φ h1)
    obtain ⟨v, hv, h1⟩ := nearest_gap_perturbed hC.2 hφ ((h.near y hy).2.trans hε)
      (one_le_dist_of_not_mem (one_le_dist_of_site h.adj) hC.1 (h.sub hy).1 hyC) hz
    exact ⟨v, hv, by rwa [dist_comm z, dist_comm z]⟩
  · push Not at hx'o
    obtain ⟨c, s, hc⟩ := exists_isCircum hC.2
    obtain ⟨v, hv⟩ : C.Nonempty := by
      rcases hC.2 with h1 | ⟨_, h1⟩
      · exact Finset.card_pos.mp (by rw [h1.1]; norm_num)
      · exact Finset.card_pos.mp (by rw [h1.1]; norm_num)
    refine ⟨v, hv, ?_⟩
    have h1 := hc.dist_act_le hφ hz
    have h2 := hc.dist_le hv
    have h3 := hφ v hv
    have h4 := dist_triangle4 z c v (φ v)
    rw [dist_comm c v, dist_comm v (φ v)] at h4
    have h5 : dist z o ≤ r - 2 + 1 / 100 := by
      refine mem_closedBall.mp (convexHull_min ?_ (convex_closedBall o (r - 2 + 1 / 100)) hz)
      rintro _ ⟨x, hx, rfl⟩
      have h6 := dist_triangle (φ x) x o
      have h7 := hφ x hx
      have h8 := mem_closedBall.mp (hCb hx)
      rw [mem_closedBall]
      linarith
    have h6 := dist_triangle_left x' o z
    linarith

/-- The part of an actual cell in the Voronoi cell of a vertex is the share of this vertex. -/
theorem act_inter_vor (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {C : Finset E3}
    (hC : C ∈ cells (Bar σ)) (hCb : (C : Set E3) ⊆ closedBall o (r - 2)) (i : E3) :
    act φ C ∩ Vor X (φ i) = share φ C i := by
  have hCD := h.cell_subset_dom hC hCb
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => h2 _ (h.near j (hCD hj)).1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    by_cases hyC : y ∈ φ '' (C : Set E3)
    · obtain ⟨j, hj, rfl⟩ := hyC
      exact h2 j hj
    · obtain ⟨v, hv, h3⟩ := exists_nearer_vertex h hε hC hCb h1 hy hyC
      exact (h2 v hv).trans h3.le

/-- In a chart of radius `r ≥ 6` and tolerance at most `1/100`, the Voronoi cell of a site within
distance `r - 5` of the centre lies in the union of the actual cells at this site. -/
theorem voronoi_in_cells (h : AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) {y : E3}
    (hy : y ∈ Bar σ) (hyo : dist y o ≤ r - 5) :
    Vor X (φ y) ⊆ ⋃ C ∈ {C ∈ cells (Bar σ) | y ∈ C}, act φ C := by
  intro z hz
  have hyD := h.mem_dom hy (hyo.trans (by linarith))
  have hrad := vor_subset_of_contacts h.adj hy (Q := LinearIsometryEquiv.refl ℝ E3) (φ := φ)
    (X := X) (E := 2 / 100) (η := 2 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v hv hvy => by
      have hvD : v ∈ D := h.mem_dom hv (by
        have h1 := dist_triangle v y o
        linarith)
      obtain ⟨h1, h2⟩ := h.near v hvD
      have h3 := (h.near y hyD).2
      refine ⟨h1, ?_, ?_⟩
      · have e : φ v - φ y - (v - y) = (φ v - v) - (φ y - y) := by abel
        rw [dist_eq_norm] at h2 h3
        change ‖φ v - φ y - (v - y)‖ ≤ _
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        linarith
      · have h4 := (abs_le.mp (h.abs_dist_sub_le hε hvD hyD)).2
        rw [hvy] at h4
        linarith) hz
  have hzo : z ∈ closedBall o (r - 4) := by
    have h1 : (1 / √2 : ℝ) ≤ 71 / 100 := by
      have h9 : (141 / 100 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2 := mem_closedBall.mp hrad
    have h3 := (h.near y hyD).2
    have h4 := dist_triangle4 z (φ y) y o
    rw [mem_closedBall]
    linarith
  obtain ⟨C, ⟨hC, hCb⟩, hzC⟩ := mem_iUnion₂.mp (chart_cover h hr hε hzo)
  refine mem_iUnion₂.mpr ⟨C, ⟨hC, ?_⟩, hzC⟩
  by_contra hyC
  have hCD := h.cell_subset_dom hC hCb
  have h1 : φ y ∉ φ '' (C : Set E3) := by
    rintro ⟨x, hx, hxy⟩
    exact hyC (h.injOn hε (hCD hx) hyD hxy ▸ hx)
  obtain ⟨v, hv, h2⟩ := exists_nearer_vertex h hε hC hCb hzC (h.near y hyD).1 h1
  exact absurd (hz _ (h.near v (hCD hv)).1) (not_le.mpr h2)

/-- The Voronoi cell of a site near the centre consists of the shares of this site in its cells. -/
theorem vor_eq_iUnion_share (h : AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) {y : E3}
    (hy : y ∈ Bar σ) (hyo : dist y o ≤ r - 5) :
    Vor X (φ y) = ⋃ C ∈ {C ∈ cells (Bar σ) | y ∈ C}, share φ C y := by
  have key : ∀ C ∈ {C ∈ cells (Bar σ) | y ∈ C}, act φ C ∩ Vor X (φ y) = share φ C y :=
    fun C hC => act_inter_vor h hε hC.1 (cell_subset_closedBall hC.1 hC.2 hyo) y
  refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset fun C hC => ?_)
  · obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.mp (voronoi_in_cells h hr hε hy hyo hz)
    exact mem_iUnion₂.mpr ⟨C, hC, key C hC ▸ ⟨hzC, hz⟩⟩
  · rw [← key C hC]
    exact inter_subset_right

/-- The volume of the Voronoi cell of a site near the centre is the sum of the shares of this site
in its fourteen cells. -/
theorem volume_vor_eq_sum (h : AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) {y : E3}
    (hy : y ∈ Bar σ) (hyo : dist y o ≤ r - 5) : volume.real (Vor X (φ y))
      = ∑ C ∈ (finite_cells_at h.adj hy).toFinset, volume.real (share φ C y) := by
  have hmem : ∀ C, C ∈ (finite_cells_at h.adj hy).toFinset ↔ C ∈ cells (Bar σ) ∧ y ∈ C := fun C =>
    (finite_cells_at h.adj hy).mem_toFinset
  have e : Vor X (φ y) = ⋃ C ∈ (finite_cells_at h.adj hy).toFinset, share φ C y := by
    rw [vor_eq_iUnion_share h hr hε hy hyo]
    ext z
    simp only [mem_iUnion, exists_prop, hmem, mem_ofPred_eq]
  rw [e, measureReal_biUnion_finset₀ ?_
    (fun C _ => (isClosed_share φ C y).measurableSet.nullMeasurableSet)
    (fun C _ => volume_share_ne_top φ C y)]
  intro C hC C' hC' hne
  obtain ⟨h1, h2⟩ := (hmem C).mp hC
  obtain ⟨h3, h4⟩ := (hmem C').mp hC'
  refine measure_mono_null (inter_subset_inter (share_subset_act φ C y) (share_subset_act φ C' y))
    (face_to_face (one_le_dist_of_site h.adj) h1 h3 hne fun x hx => ?_).2
  rcases hx with hx | hx
  · exact (h.near x (h.cell_subset_dom h1 (cell_subset_closedBall h1 h2 hyo) hx)).2.trans hε
  · exact (h.near x (h.cell_subset_dom h3 (cell_subset_closedBall h3 h4 hyo) hx)).2.trans hε

/-! ### Cells without a chart -/

/-- Two pairs of points with all four mixed distances one and both inner distances `√2` have the
same midpoint. -/
theorem add_eq_add_of_diagonals {a a' b b' : E3} (h1 : dist a b = 1) (h2 : dist a b' = 1)
    (h3 : dist a' b = 1) (h4 : dist a' b' = 1) (h5 : dist a a' = √2) (h6 : dist b b' = √2) :
    a + a' = b + b' := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ‖(a + a') - (b + b')‖ ^ 2 = dist a b ^ 2 + dist a b' ^ 2 + dist a' b ^ 2
      + dist a' b' ^ 2 - dist a a' ^ 2 - dist b b' ^ 2 := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right]
    rw [real_inner_comm a a', real_inner_comm b a, real_inner_comm b a', real_inner_comm b' a,
      real_inner_comm b' a', real_inner_comm b b']
    ring
  rw [h1, h2, h3, h4, h5, h6, hs] at e
  norm_num at e
  exact sub_eq_zero.mp e

/-- Six points in three pairs at distance `√2`, with all other distances one, form a regular
octahedron. -/
theorem isOct_of_pairs {C : Finset E3} (hcard : C.card = 6) {P : E3 → E3} (hP : ∀ x ∈ C, P x ∈ C ∧
    P (P x) = x ∧ dist x (P x) = √2 ∧ ∀ y ∈ C, y ≠ x → y ≠ P x → dist x y = 1) :
    ∃ c, IsOctAt c C := by
  obtain ⟨a, ha⟩ : C.Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hP a ha
  obtain ⟨-, -, -, hb4⟩ := hP _ ha1
  rw [ha2] at hb4
  have hsum : ∀ x ∈ C, x + P x = a + P a := by
    intro x hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hP x hx
    by_cases h1 : x = a
    · rw [h1]
    by_cases h2 : x = P a
    · rw [h2, ha2, add_comm]
    have h3 : P x ≠ a := fun h => h2 (by rw [← h, hx2])
    have h4 : P x ≠ P a := fun h => h1 (by rw [← hx2, h, ha2])
    exact (add_eq_add_of_diagonals (ha4 x hx h1 h2) (ha4 _ hx1 h3 h4) (hb4 x hx h2 h1)
      (hb4 _ hx1 h4 h3) ha3 hx3).symm
  refine ⟨(1 / 2 : ℝ) • (a + P a), hcard, fun x hx => ?_⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hP x hx
  have e : (2 : ℝ) • ((1 / 2 : ℝ) • (a + P a)) - x = P x := by
    rw [← hsum x hx, smul_smul]
    norm_num
  rw [e]
  refine ⟨?_, hx1, hx4⟩
  have e2 : x - (1 / 2 : ℝ) • (a + P a) = (1 / 2 : ℝ) • (x - P x) := by
    rw [← hsum x hx]; module
  have h5 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [dist_eq_norm, e2, norm_smul, ← dist_eq_norm, hx3, Real.norm_of_nonneg (by norm_num)]
  field_simp
  linarith

/-- The actual cells near the centre of a chart, described by distances in `X` alone, are exactly
the images of the ideal cells. Hence they do not depend on the chart. -/
theorem isACell_iff (h : AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {K : Finset E3}
    (hK : (K : Set E3) ⊆ closedBall o (r - 3)) : IsACell X K ↔
      ∃ C ∈ cells (Bar σ), (C : Set E3) ⊆ closedBall o (r - 2) ∧ (K : Set E3) = φ '' C := by
  classical
  have hinj := h.injOn hε
  constructor
  · rintro ⟨hKX, hcase⟩
    have h1 : (K : Set E3) ⊆ φ '' D := fun x hx =>
      h.onto ⟨hKX hx, (mem_closedBall.mp (hK hx)).trans (by linarith)⟩
    obtain ⟨C, hCD, rfl⟩ := Finset.subset_set_image_iff.mp h1
    have hinjC : InjOn φ (C : Set E3) := hinj.mono hCD
    rw [Finset.card_image_of_injOn hinjC] at hcase
    have hmem : ∀ x ∈ C, φ x ∈ C.image φ := fun x hx => Finset.mem_image_of_mem φ hx
    refine ⟨C, ⟨fun x hx => (h.sub (hCD hx)).1, ?_⟩, fun x hx => ?_, Finset.coe_image⟩
    · rcases hcase with ⟨hcard, hd⟩ | ⟨hcard, bar, hbar⟩
      · refine Or.inl ⟨hcard, fun x hx y hy hne => ?_⟩
        exact h.dist_eq_one hε (hCD hx) (hCD hy) hne
          (hd (hmem x hx) (hmem y hy) fun h2 => hne (hinjC hx hy h2))
      · refine Or.inr ?_
        have hpart : ∀ x ∈ C, ∃ x' ∈ C, φ x' = bar (φ x) := fun x hx =>
          Finset.mem_image.mp (hbar _ (hmem x hx)).1
        choose! P hPC hP using hpart
        refine isOct_of_pairs hcard (P := P) fun x hx => ?_
        obtain ⟨-, h3, h4, h5, h6⟩ := hbar _ (hmem x hx)
        have hx' := hPC x hx
        rw [← hP x hx] at h3 h4 h5 h6
        refine ⟨hx', hinjC (hPC _ hx') hx (by rw [hP _ hx', h3]),
          h.dist_eq_sqrt_two hε (hCD hx) (hCD hx') h4 h5, fun y hy hn1 hn2 => ?_⟩
        exact h.dist_eq_one hε (hCD hx) (hCD hy) hn1.symm (h6 _ (hmem y hy)
          (fun h7 => hn1 (hinjC hy hx h7)) fun h7 => hn2 (hinjC hy hx' h7))
    · have h2 := (h.near x (hCD hx)).2
      have h3 := mem_closedBall.mp (hK (hmem x hx))
      have h4 := dist_triangle_left x o (φ x)
      rw [mem_closedBall]
      linarith
  · rintro ⟨C, hC, hCb, hKC⟩
    have hCD := h.cell_subset_dom hC hCb
    have hinjC : InjOn φ (C : Set E3) := hinj.mono hCD
    obtain rfl : K = C.image φ := by rw [← Finset.coe_inj, Finset.coe_image, hKC]
    have hshort : ∀ x ∈ C, ∀ y ∈ C, dist x y = 1 → dist (φ x) (φ y) < 1.1 := by
      intro x hx y hy hd
      have h1 := (abs_le.mp (h.abs_dist_sub_le hε (hCD hx) (hCD hy))).2
      rw [hd] at h1
      norm_num
      linarith
    constructor
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact (h.near x (hCD hx)).1
    rw [Finset.card_image_of_injOn hinjC]
    rcases hC.2 with hT | ⟨c, hO⟩
    · refine Or.inl ⟨hT.1, ?_⟩
      intro v hv w hw hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact hshort x hx y hy (hT.2 hx hy fun h1 => hne (by rw [h1]))
    · have hinv : ∀ x ∈ C, Function.invFunOn φ (C : Set E3) (φ x) = x := fun x hx =>
        hinjC.leftInvOn_invFunOn hx
      refine Or.inr ⟨hO.1, fun w => φ ((2 : ℝ) • c - Function.invFunOn φ (C : Set E3) w), ?_⟩
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨-, hx', hd⟩ := hO.2 x hx
      have h1 : dist x ((2 : ℝ) • c - x) = √2 := by
        rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := (2 : ℝ) • c - x)), hO.dist_opposite hx]
      have h2 := abs_le.mp (h.abs_dist_sub_le hε (hCD hx) (hCD hx'))
      have h3 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have h4 : (√2 : ℝ) ≤ 142 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [h1] at h2
      simp only [hinv x hx, hinv _ hx', sub_sub_cancel]
      refine ⟨Finset.mem_image_of_mem φ hx', trivial, ?_, ?_, fun v hv hn1 hn2 => ?_⟩
      · norm_num
        linarith [h2.1]
      · norm_num
        linarith [h2.2]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact hshort x hx y hy (hd y hy (fun h5 => hn1 (by rw [h5])) fun h5 => hn2 (by rw [h5]))

end Chart

end Crystal.Cells
