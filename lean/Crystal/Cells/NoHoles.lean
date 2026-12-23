-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs

/-! Finitely many tetrahedra whose inner facets are paired leave no gap in a convex open set. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3)

namespace Cover

/-- Four affinely independent points of space form an affine basis. -/
def tetBasis (T : Fin 4 → E3) (hT : AffineIndependent ℝ T) : AffineBasis (Fin 4) ℝ E3 :=
  ⟨T, hT, hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

@[simp] theorem tetBasis_coe (T : Fin 4 → E3) (hT : AffineIndependent ℝ T) :
    ⇑(tetBasis T hT) = T := rfl

/-- A tetrahedron is the set of points with nonnegative barycentric coordinates. -/
theorem mem_tet_iff (T : Fin 4 → E3) (hT : AffineIndependent ℝ T) (x : E3) :
    x ∈ convexHull ℝ (range T) ↔ ∀ i, 0 ≤ (tetBasis T hT).coord i x := by
  have h := (tetBasis T hT).convexHull_eq_nonneg_coord
  rw [tetBasis_coe] at h
  rw [h]; rfl

/-- The interior of a tetrahedron is the set of points with positive barycentric coordinates. -/
theorem mem_interior_tet_iff (T : Fin 4 → E3) (hT : AffineIndependent ℝ T) (x : E3) :
    x ∈ interior (convexHull ℝ (range T)) ↔ ∀ i, 0 < (tetBasis T hT).coord i x := by
  have h := (tetBasis T hT).interior_convexHull
  rw [tetBasis_coe] at h
  rw [h]; rfl

/-- A point with nonnegative coordinates that vanish outside `S` lies in the hull of the
vertices in `S`. -/
theorem mem_face {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ E3) (S : Set ι) {x : E3}
    (h0 : ∀ i, 0 ≤ b.coord i x) (hS : ∀ i ∉ S, b.coord i x = 0) :
    x ∈ convexHull ℝ (b '' S) := by
  classical
  have hs : ∑ i ∈ Finset.univ.filter (· ∈ S), b.coord i x = 1 := by
    rw [Finset.sum_filter_of_ne (fun i _ h => by_contra fun hi => h (hS i hi))]
    exact b.sum_coord_apply_eq_one x
  have hx : ∑ i ∈ Finset.univ.filter (· ∈ S), b.coord i x • b i = x := by
    rw [Finset.sum_filter_of_ne (fun i _ h => by_contra fun hi => h (by rw [hS i hi, zero_smul]))]
    exact b.linear_combination_coord_eq_self x
  rw [← hx]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hs fun i hi => ?_
  exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

/-- The plane through a point and an edge of a tetrahedron is a null set. -/
theorem volume_edge_plane (z₀ : E3) (T : Fin 4 → E3) {i j : Fin 4} (hij : i ≠ j) :
    volume (affineSpan ℝ (insert z₀ (T '' {i, j}ᶜ)) : Set E3) = 0 := by
  classical
  refine Measure.addHaar_affineSubspace _ _ fun htop => ?_
  have h1 : finrank ℝ (vectorSpan ℝ (T '' {i, j}ᶜ)) ≤ 1 := by
    have hc : (({i, j} : Finset (Fin 4))ᶜ).card = 1 + 1 := by
      rw [Finset.card_compl, Finset.card_pair hij]; rfl
    have h := finrank_vectorSpan_image_finset_le ℝ T (({i, j} : Finset (Fin 4))ᶜ) hc
    rwa [Finset.coe_image, Finset.coe_compl, Finset.coe_pair] at h
  have h2 := finrank_vectorSpan_insert_le_set ℝ (T '' {i, j}ᶜ) z₀
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E3 E3 htop, finrank_top] at h2
  have h3 : finrank ℝ E3 = 3 := by simp
  omega

/-- If two tetrahedra lie on opposite sides of a common facet, the coordinates that belong to
this facet are negative multiples of each other. -/
theorem opposite_coord {ι : Type*} [Fintype ι] (b b' : AffineBasis ι ℝ E3) {k k' : ι}
    (hf : b' '' {k'}ᶜ = b '' {k}ᶜ) (hs : (affineSpan ℝ (b '' {k}ᶜ)).SOppSide (b k) (b' k')) :
    ∃ c < 0, ∀ x, b'.coord k' x = c * b.coord k x := by
  classical
  have hz : ∀ p ∈ b '' {k}ᶜ, b'.coord k' p = 0 := by
    rw [← hf]
    rintro _ ⟨j, hj, rfl⟩
    exact b'.coord_apply_ne fun h => hj h.symm
  have h0 : ∀ p ∈ affineSpan ℝ (b '' {k}ᶜ), b'.coord k' p = 0 := by
    intro p hp
    refine affineSpan_induction (p := fun p => b'.coord k' p = 0) hp hz ?_
    intro c u v w hu hv hw
    rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, hu, hv, hw]
    simp
  refine ⟨b'.coord k' (b k), ?_, fun x => ?_⟩
  · obtain ⟨p, hp, ⟨r, hr, rfl⟩, h1, h2⟩ := hs.exists_sbtw
    have h3 := h0 _ hp
    rw [AffineMap.apply_lineMap, b'.coord_apply_eq, AffineMap.lineMap_apply_ring'] at h3
    have hr0 : r ≠ 0 := by rintro rfl; simp at h1
    have hr1 : r ≠ 1 := by rintro rfl; simp at h2
    have h4 : 0 < r := lt_of_le_of_ne hr.1 hr0.symm
    have h5 : r < 1 := lt_of_le_of_ne hr.2 hr1
    nlinarith
  · have hx : x = Finset.univ.affineCombination ℝ b (fun i => b.coord i x) :=
      (b.affineCombination_coord_eq_self x).symm
    conv_lhs => rw [hx, Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x)]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x),
      Finset.sum_eq_single k (fun i _ hi => by simp [hz (b i) ⟨i, hi, rfl⟩]) (by simp)]
    simp [mul_comm]

end Cover

open Cover Filter Topology in
/-- Finitely many tetrahedra cover an open convex set as soon as one of them holds a point of
the set in its interior and each facet that meets the set has a tetrahedron on its other side. -/
theorem no_holes {K : Set E3} {z₀ : E3} (𝒯 : Finset (Fin 4 → E3))
    (hI : ∀ T ∈ 𝒯, AffineIndependent ℝ T) (hK : IsOpen K) (hc : Convex ℝ K) (hz : z₀ ∈ K)
    (h0 : ∃ T ∈ 𝒯, z₀ ∈ interior (convexHull ℝ (range T)))
    (hF : ∀ T ∈ 𝒯, ∀ k, (convexHull ℝ (T '' {k}ᶜ) ∩ K).Nonempty →
      ∃ T' ∈ 𝒯, ∃ k', T' '' {k'}ᶜ = T '' {k}ᶜ ∧
        (affineSpan ℝ (T '' {k}ᶜ)).SOppSide (T k) (T' k')) :
    K ⊆ ⋃ T ∈ 𝒯, convexHull ℝ (range T) := by
  classical
  set U : Set E3 := ⋃ T ∈ 𝒯, convexHull ℝ (range T) with hU
  have hUc : IsClosed U := by
    refine 𝒯.finite_toSet.isClosed_biUnion fun T _ => ?_
    exact ((finite_range T).isCompact_convexHull (𝕜 := ℝ)).isClosed
  -- the points in special position
  set M : Set E3 := ⋃ T ∈ 𝒯, ⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ _ : i ≠ j,
    (affineSpan ℝ (insert z₀ (T '' {i, j}ᶜ)) : Set E3) with hM
  have hMn : volume M = 0 := by
    refine (measure_biUnion_null_iff 𝒯.countable_toSet).2 fun T _ => ?_
    exact measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun h =>
      volume_edge_plane z₀ T h
  have hd : Dense Mᶜ := Measure.dense_of_ae (μ := volume) (measure_eq_zero_iff_ae_notMem.1 hMn)
  suffices hmain : K ∩ Mᶜ ⊆ U from
    (hd.open_subset_closure_inter hK).trans (closure_minimal hmain hUc)
  rintro z ⟨hzK, hzM⟩
  let γ : ℝ → E3 := AffineMap.lineMap z₀ z
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  -- at a positive time at most one coordinate vanishes
  have key : ∀ T (hT : T ∈ 𝒯) (t : ℝ), 0 < t →
      (∀ i, 0 ≤ (tetBasis T (hI T hT)).coord i (γ t)) → ∀ i j, i ≠ j →
      (tetBasis T (hI T hT)).coord i (γ t) = 0 → (tetBasis T (hI T hT)).coord j (γ t) ≠ 0 := by
    intro T hT t ht hn i j hij hi hj
    have h1 : γ t ∈ convexHull ℝ (T '' {i, j}ᶜ) := by
      refine mem_face (tetBasis T (hI T hT)) _ hn fun l hl => ?_
      simp only [mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] at hl
      rcases hl with rfl | rfl <;> assumption
    have h2 : γ t ∈ affineSpan ℝ (insert z₀ (T '' {i, j}ᶜ)) :=
      affineSpan_mono ℝ (subset_insert _ _) (convexHull_subset_affineSpan _ h1)
    have h3 : z₀ ∈ affineSpan ℝ (insert z₀ (T '' {i, j}ᶜ)) :=
      subset_affineSpan ℝ _ (mem_insert _ _)
    have h4 := AffineMap.lineMap_mem t⁻¹ h3 h2
    have h5 : AffineMap.lineMap z₀ (γ t) t⁻¹ = z := by
      simp only [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel]
    rw [h5] at h4
    exact hzM (mem_biUnion hT (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, h4⟩⟩⟩))
  have hin : ∀ T (hT : T ∈ 𝒯) x, (∀ i, 0 ≤ (tetBasis T (hI T hT)).coord i x) → x ∈ U :=
    fun T hT x hx => mem_biUnion hT ((mem_tet_iff T (hI T hT) x).2 hx)
  have hcont : ∀ T (hT : T ∈ 𝒯) i, Continuous fun t => (tetBasis T (hI T hT)).coord i (γ t) :=
    fun T hT i => (continuous_barycentric_coord _ i).comp hγ
  -- positive coordinates stay positive
  have hopen : ∀ T (hT : T ∈ 𝒯) i t, 0 < (tetBasis T (hI T hT)).coord i (γ t) →
      ∀ᶠ s in 𝓝[>] t, 0 ≤ (tetBasis T (hI T hT)).coord i (γ s) := by
    intro T hT i t h
    have h1 : ∀ᶠ s in 𝓝 t, 0 < (tetBasis T (hI T hT)).coord i (γ s) :=
      ((hcont T hT i).tendsto t).eventually (lt_mem_nhds h)
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun _ => le_of_lt
  have step : ∀ t, 0 ≤ t → t < 1 → γ t ∈ U → ∀ᶠ s in 𝓝[>] t, γ s ∈ U := by
    intro t ht0 ht1 htU
    rcases ht0.eq_or_lt with rfl | ht
    · obtain ⟨T, hT, hi⟩ := h0
      have hi' : ∀ i, 0 < (tetBasis T (hI T hT)).coord i (γ 0) := by
        have h1 := (mem_interior_tet_iff T (hI T hT) z₀).1 hi
        have h2 : γ 0 = z₀ := AffineMap.lineMap_apply_zero _ _
        rwa [h2]
      filter_upwards [eventually_all.2 fun i => hopen T hT i 0 (hi' i)] with s hs
      exact hin T hT _ hs
    obtain ⟨T, hT, hx⟩ := mem_iUnion₂.1 htU
    have hx' := (mem_tet_iff T (hI T hT) (γ t)).1 hx
    by_cases hall : ∀ i, 0 < (tetBasis T (hI T hT)).coord i (γ t)
    · filter_upwards [eventually_all.2 fun i => hopen T hT i t (hall i)] with s hs
      exact hin T hT _ hs
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hk0 : (tetBasis T (hI T hT)).coord k (γ t) = 0 := le_antisymm hk (hx' k)
    have hpos : ∀ i, i ≠ k → 0 < (tetBasis T (hI T hT)).coord i (γ t) := fun i hi =>
      lt_of_le_of_ne (hx' i) (key T hT t ht hx' k i hi.symm hk0).symm
    have hfac : γ t ∈ convexHull ℝ (T '' {k}ᶜ) := by
      refine mem_face (tetBasis T (hI T hT)) _ hx' fun l hl => ?_
      simp only [mem_compl_iff, not_not, mem_singleton_iff] at hl
      rwa [hl]
    have hγK : γ t ∈ K := hc.lineMap_mem hz hzK ⟨ht.le, ht1.le⟩
    obtain ⟨T', hT', k', hf, hs⟩ := hF T hT k ⟨γ t, hfac, hγK⟩
    obtain ⟨c, hc0, hcc⟩ := opposite_coord (tetBasis T (hI T hT)) (tetBasis T' (hI T' hT'))
      (k := k) (k' := k') hf hs
    have hy' := (mem_tet_iff T' (hI T' hT') (γ t)).1 <| by
      rw [← hf] at hfac
      exact convexHull_mono (image_subset_range _ _) hfac
    have hk0' : (tetBasis T' (hI T' hT')).coord k' (γ t) = 0 := by rw [hcc, hk0, mul_zero]
    have hpos' : ∀ i, i ≠ k' → 0 < (tetBasis T' (hI T' hT')).coord i (γ t) := fun i hi =>
      lt_of_le_of_ne (hy' i) (key T' hT' t ht hy' k' i hi.symm hk0').symm
    -- the coordinate that vanishes is affine along the segment
    obtain ⟨d, hlin⟩ : ∃ d, ∀ s, (tetBasis T (hI T hT)).coord k (γ s) = (s - t) * d := by
      have h1 : ∀ s, (tetBasis T (hI T hT)).coord k (γ s) =
          s * ((tetBasis T (hI T hT)).coord k z - (tetBasis T (hI T hT)).coord k z₀) +
            (tetBasis T (hI T hT)).coord k z₀ := fun s => by
        simp only [γ, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      refine ⟨(tetBasis T (hI T hT)).coord k z - (tetBasis T (hI T hT)).coord k z₀, fun s => ?_⟩
      have h2 := h1 t
      rw [hk0] at h2
      rw [h1 s]; linarith
    have hgt : ∀ᶠ s in 𝓝[>] t, t < s := eventually_mem_nhdsWithin
    rcases le_or_gt 0 d with h | h
    · have hev : ∀ᶠ s in 𝓝[>] t, ∀ i, i ≠ k → 0 ≤ (tetBasis T (hI T hT)).coord i (γ s) :=
        eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => hopen T hT i t (hpos i hi)
      filter_upwards [hev, hgt] with s h1 h2
      refine hin T hT _ fun i => ?_
      by_cases hi : i = k
      · rw [hi, hlin]; exact mul_nonneg (by linarith) h
      · exact h1 i hi
    · have hev : ∀ᶠ s in 𝓝[>] t, ∀ i, i ≠ k' →
          0 ≤ (tetBasis T' (hI T' hT')).coord i (γ s) :=
        eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
          hopen T' hT' i t (hpos' i hi)
      filter_upwards [hev, hgt] with s h1 h2
      refine hin T' hT' _ fun i => ?_
      by_cases hi : i = k'
      · rw [hi, hcc, hlin]
        exact mul_nonneg_of_nonpos_of_nonpos hc0.le
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le)
      · exact h1 i hi
  have hIcc : Icc (0:ℝ) 1 ⊆ γ ⁻¹' U := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ((hUc.preimage hγ).inter isClosed_Icc) ?_ ?_
    · obtain ⟨T, hT, hi⟩ := h0
      have h1 : γ 0 = z₀ := AffineMap.lineMap_apply_zero _ _
      rw [mem_preimage, h1]
      exact mem_biUnion hT (interior_subset hi)
    · rintro t ⟨htU, ht0, ht1⟩ y hy
      obtain ⟨s, h1, h2⟩ := ((step t ht0 ht1 htU).and (Ioc_mem_nhdsGT hy)).exists
      exact ⟨s, h1, h2⟩
  have h1 : γ 1 ∈ U := hIcc ⟨zero_le_one, le_rfl⟩
  have h2 : γ 1 = z := AffineMap.lineMap_apply_one _ _
  rwa [h2] at h1

end Crystal.Cells
