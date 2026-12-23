-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Quads
public import Crystal.Cells.OuterRadius

/-! The actual cells of an accurate chart cover the interior of the chart. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Bar)
open scoped InnerProductSpace
open Function (update)

/-- The cells with all vertices in a given ball are finite in number. -/
theorem finite_cells_closedBall (σ : ℤ → ZMod 3) (x : E3) (R : ℝ) :
    {C ∈ cells (Bar σ) | (C : Set E3) ⊆ closedBall x R}.Finite := by
  classical
  refine ((finite_site_closedBall σ x R).toFinset.powerset.finite_toSet).subset ?_
  rintro C ⟨hC, hCb⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact fun y hy => (finite_site_closedBall σ x R).mem_toFinset.mpr ⟨hC.1 hy, hCb hy⟩

/-- An actual cell is compact. -/
theorem isCompact_act (φ : E3 → E3) (C : Finset E3) : IsCompact (act φ C) :=
  (C.finite_toSet.image φ).isCompact_convexHull (𝕜 := ℝ)

/-- There is a tetrahedron at every site. -/
theorem exists_tet_at {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    ∃ C ∈ cells (Bar σ), x ∈ C ∧ IsTet C := by
  have h := ncard_tets_at hσ hx
  obtain ⟨C, h1, h2⟩ := nonempty_of_ncard_ne_zero
    (s := {C ∈ cells (Bar σ) | x ∈ C ∧ IsTet C}) (by rw [h]; norm_num)
  exact ⟨C, h1, h2⟩

/-- In a chart of radius `r ≥ 6` and tolerance at most `1/100`, the actual cells whose ideal
vertices lie within distance `r - 2` of the centre cover the ball of radius `r - 4`. -/
theorem chart_cover {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3} {D : Set E3}
    (h : AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) :
    closedBall o (r - 4) ⊆
      ⋃ C ∈ {C ∈ cells (Bar σ) | (C : Set E3) ⊆ closedBall o (r - 2)}, act φ C := by
  classical
  have hσ := h.adj
  have h2 : (√2 : ℝ) ≤ 142 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfin := finite_cells_closedBall σ o (r - 2)
  set U : Set E3 := ⋃ C ∈ {C ∈ cells (Bar σ) | (C : Set E3) ⊆ closedBall o (r - 2)}, act φ C
    with hU
  have hUc : IsClosed U := hfin.isClosed_biUnion fun C _ => (isCompact_act φ C).isClosed
  suffices hopen : ball o (r - 4) ⊆ U by
    rw [← closure_ball o (by linarith : r - 4 ≠ 0)]
    exact closure_minimal hopen hUc
  have hφ : ∀ y ∈ Bar σ, dist y o ≤ r → dist (φ y) y ≤ 1 / 100 := fun y hy hyo =>
    (h.near y (h.mem_dom hy hyo)).2.trans hε
  -- the orientation persists for all cells in the chart
  have hpos : ∀ C ∈ cells (Bar σ), (C : Set E3) ⊆ closedBall o r → ∀ T, Quad C T →
      0 < vol6 T * vol6 (φ ∘ T) := fun C hC hCb T hT =>
    hT.vol6_mul_pos hC.2 fun x hx => hφ x (hC.1 hx) (hCb hx)
  let V : Finset E3 := (finite_site_closedBall σ o (r - 2)).toFinset
  let 𝒬 : Finset (Fin 4 → E3) := (Fintype.piFinset fun _ => V).filter fun T =>
    ∃ C ∈ cells (Bar σ), (C : Set E3) ⊆ closedBall o (r - 2) ∧ Quad C T
  have hmem𝒬 : ∀ T, T ∈ 𝒬 ↔
      ∃ C ∈ cells (Bar σ), (C : Set E3) ⊆ closedBall o (r - 2) ∧ Quad C T := by
    intro T
    refine Finset.mem_filter.trans ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩
    obtain ⟨C, hC, hCb, hT⟩ := h1
    exact Fintype.mem_piFinset.mpr fun i =>
      (finite_site_closedBall σ o (r - 2)).mem_toFinset.mpr ⟨hC.1 (hT.1 i), hCb (hT.1 i)⟩
  have hbig : closedBall o (r - 2) ⊆ closedBall o r := closedBall_subset_closedBall (by linarith)
  let 𝒯 : Finset (Fin 4 → E3) := 𝒬.image fun T => φ ∘ T
  -- a tetrahedron at the centre contains the starting point
  obtain ⟨C₀, hC₀, hoC₀, ht₀⟩ := exists_tet_at hσ h.ctr
  obtain ⟨T₀, -, hr₀, hd₀⟩ := ht₀.exists_labels
  have hT₀C : ∀ i, T₀ i ∈ C₀ := fun i => by
    rw [← Finset.mem_coe, hr₀]; exact mem_range_self i
  have hQ₀ : Quad C₀ T₀ := ⟨hT₀C, Or.inl hd₀⟩
  have hC₀b : (C₀ : Set E3) ⊆ closedBall o (r - 2) := fun y hy => by
    rw [mem_closedBall]
    exact (dist_le_of_mem_cell hC₀.2 hy hoC₀).trans (by linarith)
  have hT₀𝒬 : T₀ ∈ 𝒬 := (hmem𝒬 T₀).mpr ⟨C₀, hC₀, hC₀b, hQ₀⟩
  have hI : ∀ T ∈ 𝒯, AffineIndependent ℝ T := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨C, hC, hCb, hQ⟩ := (hmem𝒬 T).mp hT
    exact affineIndependent_of_vol6 (right_ne_zero_of_mul (hpos C hC (hCb.trans hbig) T hQ).ne')
  have hφT₀ : φ ∘ T₀ ∈ 𝒯 := Finset.mem_image_of_mem _ hT₀𝒬
  set b := Cover.tetBasis (φ ∘ T₀) (hI _ hφT₀) with hb
  set z₀ : E3 := Finset.univ.affineCombination ℝ b (fun _ => (1 / 4 : ℝ)) with hz₀
  have hw : ∑ _i : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num [Finset.sum_const]
  have hz₀int : z₀ ∈ interior (convexHull ℝ (range (φ ∘ T₀))) := by
    rw [Cover.mem_interior_tet_iff _ (hI _ hφT₀)]
    intro i
    rw [hz₀, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    norm_num
  have hz₀K : z₀ ∈ ball o (r - 4) := by
    have h1 : range (φ ∘ T₀) ⊆ ball o (r - 4) := by
      rintro _ ⟨i, rfl⟩
      rw [mem_ball]
      have h3 := dist_le_of_mem_cell hC₀.2 (hT₀C i) hoC₀
      have h4 := hφ _ (hC₀.1 (hT₀C i)) (by linarith)
      have h5 := dist_triangle (φ (T₀ i)) (T₀ i) o
      change dist (φ (T₀ i)) o < r - 4
      linarith
    exact convexHull_min h1 (convex_ball o (r - 4)) (interior_subset hz₀int)
  -- behind each facet that meets the ball there is another simplex
  have hF : ∀ T ∈ 𝒯, ∀ k, (convexHull ℝ (T '' {k}ᶜ) ∩ ball o (r - 4)).Nonempty →
      ∃ T' ∈ 𝒯, ∃ k', T' '' {k'}ᶜ = T '' {k}ᶜ ∧
        (affineSpan ℝ (T '' {k}ᶜ)).SOppSide (T k) (T' k') := by
    intro S hS k hne
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨C, hC, hCb, hQ⟩ := (hmem𝒬 T).mp hT
    obtain ⟨s, hs, hsK⟩ := hne
    obtain ⟨y, C', hC', hQ', hopp⟩ := exists_exchange hσ hC hQ k
    have hTC' : ∀ j, j ≠ k → T j ∈ C' := fun j hj => by
      have h1 := hQ'.1 j
      rwa [Function.update_of_ne hj] at h1
    -- the second cell lies in the chart
    have hC'b : (C' : Set E3) ⊆ closedBall o (r - 2) := by
      intro v hv
      have h1 : (φ ∘ T) '' {k}ᶜ ⊆ closedBall v (√2 + 1 / 100) := by
        rintro _ ⟨j, hj, rfl⟩
        rw [mem_closedBall]
        have h3 := dist_le_of_mem_cell hC'.2 (hTC' j hj) hv
        have h4 := hφ _ (hC.1 (hQ.1 j)) (hbig (hCb (hQ.1 j)))
        have h5 := dist_triangle (φ (T j)) (T j) v
        change dist (φ (T j)) v ≤ _
        linarith
      have h3 : dist s v ≤ √2 + 1 / 100 := convexHull_min h1 (convex_closedBall v _) hs
      have h4 := dist_triangle_left v o s
      rw [mem_ball] at hsK
      rw [mem_closedBall]
      linarith
    have hT' : update T k y ∈ 𝒬 := (hmem𝒬 _).mpr ⟨C', hC', hC'b, hQ'⟩
    refine ⟨φ ∘ update T k y, Finset.mem_image_of_mem _ hT', k, ?_, ?_⟩
    · refine image_congr fun j hj => ?_
      change φ (update T k y j) = φ (T j)
      rw [Function.update_of_ne hj]
    · have e : (φ ∘ update T k y) k = φ y := by
        change φ (update T k y k) = φ y
        rw [Function.update_self]
      rw [e]
      refine sOppSide_of_vol6 ?_
      rw [← Function.comp_update]
      have h1 := hpos C hC (hCb.trans hbig) T hQ
      have h3 := hpos C' hC' (hC'b.trans hbig) _ hQ'
      by_contra! h4
      nlinarith [mul_pos h1 h3, mul_nonneg (neg_nonneg.mpr hopp.le) h4]
  refine (no_holes 𝒯 hI isOpen_ball (convex_ball o (r - 4)) hz₀K ⟨_, hφT₀, hz₀int⟩ hF).trans ?_
  refine iUnion₂_subset fun S hS => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨C, hC, hCb, hQ⟩ := (hmem𝒬 T).mp hT
  refine Subset.trans (convexHull_mono ?_) (subset_biUnion_of_mem (u := fun C => act φ C)
    (show C ∈ {C ∈ cells (Bar σ) | (C : Set E3) ⊆ closedBall o (r - 2)} from ⟨hC, hCb⟩))
  rintro _ ⟨i, rfl⟩
  exact mem_image_of_mem φ (hQ.1 i)

end Crystal.Cells
