-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.SupportBound
public import Crystal.Cells.PatchRigidity

/-! The Voronoi cell of a site with twelve almost regular contacts lies in a ball of radius close
to `1/√2`. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos N Site Bar up dn Star)
open scoped InnerProductSpace

/-- A point on the near side of the twelve bisectors is close to the centre. Here `V` is any set of
vectors that contains a vector at an angle of at most 45 degrees to every direction. -/
theorem outer_radius_of_support {V : Set E3} (hV : ∀ n : E3, ∃ v ∈ V, ‖n‖ / √2 ≤ ⟪v, n⟫_ℝ)
    {Q : E3 ≃ₗᵢ[ℝ] E3} {ψ : E3 → E3} {E η : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 1 / 10) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 10) (hψ : ∀ v ∈ V, ‖ψ v - Q v‖ ≤ η ∧ ‖ψ v‖ ≤ 1 + E) {ζ : E3}
    (hζ : ∀ v ∈ V, 2 * ⟪ζ, ψ v⟫_ℝ ≤ ‖ψ v‖ ^ 2) : ‖ζ‖ ≤ 1 / √2 + 2 * (E + η) := by
  obtain ⟨v, hv, h1⟩ := hV (Q.symm ζ)
  obtain ⟨h2, h3⟩ := hψ v hv
  have h4 := hζ v hv
  have h5 : ⟪v, Q.symm ζ⟫_ℝ = ⟪ζ, Q v⟫_ℝ := by
    rw [← Q.inner_map_map, Q.apply_symm_apply, real_inner_comm]
  have h6 : ⟪ζ, ψ v⟫_ℝ = ⟪ζ, Q v⟫_ℝ + ⟪ζ, ψ v - Q v⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  have h7 := neg_le_of_abs_le (abs_real_inner_le_norm ζ (ψ v - Q v))
  have h8 : ‖ζ‖ * ‖ψ v - Q v‖ ≤ ‖ζ‖ * η := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h9 : ‖ψ v‖ ^ 2 ≤ (1 + E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [Q.symm.norm_map, h5, div_eq_mul_one_div] at h1
  set a : ℝ := 1 / √2 with ha
  have ha2 : a ^ 2 = 1 / 2 := by rw [ha, div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have ha0 : 0 ≤ a := by positivity
  have ha1 : 7 / 10 ≤ a := by nlinarith
  have h10 : ‖ζ‖ * (a - η) ≤ (1 + E) ^ 2 / 2 := by
    rw [mul_sub]; linarith
  have h11 : (1 + E) ^ 2 / 2 ≤ (a + 2 * (E + η)) * (a - η) := by
    nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hE), mul_nonneg hη0 (sub_nonneg.mpr hη),
      mul_nonneg hE0 (sub_nonneg.mpr hη), mul_nonneg hE0 (sub_nonneg.mpr ha1),
      mul_nonneg hη0 (sub_nonneg.mpr ha1)]
  exact le_of_mul_le_mul_right (h10.trans h11) (by linarith)

/-- The bound for the twelve contact vectors of a close-packed site. -/
theorem outer_radius {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {Q : E3 ≃ₗᵢ[ℝ] E3} {ψ : E3 → E3} {E η : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 1 / 10) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 10)
    (hψ : ∀ v ∈ pos '' (Star s s' : Set Z3), ‖ψ v - Q v‖ ≤ η ∧ ‖ψ v‖ ≤ 1 + E) {ζ : E3}
    (hζ : ∀ v ∈ pos '' (Star s s' : Set Z3), 2 * ⟪ζ, ψ v⟫_ℝ ≤ ‖ψ v‖ ^ 2) :
    ‖ζ‖ ≤ 1 / √2 + 2 * (E + η) :=
  outer_radius_of_support (support_bound hs hs') hE0 hE hη0 hη hψ hζ

/-- The condition for the near side of a bisector. -/
theorem two_inner_le_of_dist_le {z x y : E3} (h : dist z x ≤ dist z y) :
    2 * ⟪z - x, y - x⟫_ℝ ≤ ‖y - x‖ ^ 2 := by
  have h1 : dist z y ^ 2 = ‖z - x‖ ^ 2 - 2 * ⟪z - x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, dist_eq_norm]
  have h2 : dist z x ^ 2 ≤ dist z y ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  rw [h1, dist_eq_norm] at h2
  linarith

/-- If a point `x` of `X` has twelve neighbours in `X` close to a rigid copy of a contact star, its
Voronoi cell lies in a ball of radius close to `1/√2`. -/
theorem vor_subset_of_star {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {Q : E3 ≃ₗᵢ[ℝ] E3} {ψ : E3 → E3} {E η : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 1 / 10) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 10)
    (hψ : ∀ v ∈ pos '' (Star s s' : Set Z3), ‖ψ v - Q v‖ ≤ η ∧ ‖ψ v‖ ≤ 1 + E) {X : Set E3} {x : E3}
    (hX : ∀ v ∈ pos '' (Star s s' : Set Z3), x + ψ v ∈ X) :
    Vor X x ⊆ closedBall x (1 / √2 + 2 * (E + η)) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  refine outer_radius hs hs' hE0 hE hη0 hη hψ fun v hv => ?_
  have h := two_inner_le_of_dist_le (hz _ (hX v hv))
  rwa [add_sub_cancel_left] at h

/-- The same bound in terms of the contacts of a site `y` of a layer sequence and a map `φ` into
`X`. -/
theorem vor_subset_of_contacts {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {y : E3}
    (hy : y ∈ Bar σ) {Q : E3 ≃ₗᵢ[ℝ] E3} {φ : E3 → E3} {X : Set E3} {E η : ℝ} (hE0 : 0 ≤ E)
    (hE : E ≤ 1 / 10) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (h : ∀ v ∈ Bar σ, dist v y = 1 → φ v ∈ X ∧ ‖φ v - φ y - Q (v - y)‖ ≤ η ∧
      dist (φ v) (φ y) ≤ 1 + E) :
    Vor X (φ y) ⊆ closedBall (φ y) (1 / √2 + 2 * (E + η)) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  refine outer_radius_of_support (V := {v | y + v ∈ Bar σ ∧ ‖v‖ = 1}) (Q := Q)
    (ψ := fun v => φ (y + v) - φ y) (fun n => ?_) hE0 hE hη0 hη ?_ ?_
  · obtain ⟨w, hw, h1, h2⟩ := exists_contact_toward hσ hy n
    exact ⟨w - y, ⟨by rwa [add_sub_cancel], by rwa [← dist_eq_norm]⟩, h2⟩
  · rintro v ⟨hv, hv1⟩
    obtain ⟨-, h2, h3⟩ := h (y + v) hv (by rw [dist_eq_norm, add_sub_cancel_left, hv1])
    rw [add_sub_cancel_left] at h2
    exact ⟨h2, by rwa [← dist_eq_norm]⟩
  · rintro v ⟨hv, hv1⟩
    obtain ⟨h1, -, -⟩ := h (y + v) hv (by rw [dist_eq_norm, add_sub_cancel_left, hv1])
    exact two_inner_le_of_dist_le (hz _ h1)

/-! ### Charts -/

/-- The sites of the layer sequence at distance at most the radius belong to the domain. -/
theorem AChart.mem_dom {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3} {D : Set E3}
    (h : AChart X o r ε σ φ D) {y : E3} (hy : y ∈ Bar σ) (hr : dist y o ≤ r) : y ∈ D :=
  h.all ⟨hy, hr⟩

/-- Two vertices of a cell have distance at most `√2`. -/
theorem dist_le_of_mem_cell {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) {x y : E3}
    (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ √2 := by
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  by_cases hxy : x = y
  · rw [hxy, dist_self]; positivity
  rcases hC with hC | ⟨c, hC⟩
  · have h : dist x y = 1 := hC.2 hx hy hxy
    rw [h]; exact h2
  · have h3 := dist_triangle_right x y c
    rw [(hC.2 x hx).1, (hC.2 y hy).1] at h3
    have h4 : 1 / √2 + 1 / √2 = √2 := by
      have h5 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      nlinarith
    rwa [h4] at h3

/-- The cells of a layer sequence at one site as a finite family. -/
theorem finite_cells_at {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    {C ∈ cells (Bar σ) | x ∈ C}.Finite :=
  finite_of_ncard_ne_zero (by rw [ncard_cells_at hσ hx]; norm_num)

/-- The cells at one site form a face-connected family. -/
theorem faceConnected_star {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    FaceConnected (finite_cells_at hσ hx).toFinset := by
  intro K hK K' hK'
  rw [Finite.mem_toFinset] at hK hK'
  refine (star_connected hσ hx hK.1 hK.2 hK'.1 hK'.2).lift id ?_
  rintro A A' ⟨h1, y, z, h2⟩
  exact ⟨(finite_cells_at hσ hx).mem_toFinset.mpr h1, x, y, z, h2⟩

/-- Every contact of a site lies in a common cell. -/
theorem exists_cell_of_contact {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x y : E3}
    (hx : x ∈ Bar σ) (hy : y ∈ Bar σ) (h : dist y x = 1) :
    ∃ C ∈ cells (Bar σ), x ∈ C ∧ y ∈ C := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨D, rfl⟩ : ∃ D, Q = P + D := ⟨Q - P, (add_sub_cancel P Q).symm⟩
  rw [dist_pos_eq_one_iff, add_sub_cancel_left] at h
  have hD := (contact_iff_star hσ hP).mp ⟨hQ, h⟩
  have key : ∀ {ε ε' : ℤ}, ε = 1 ∨ ε = -1 → ε' = 1 ∨ ε' = -1 → ∀ a ∈ Star ε ε',
      ∃ i, a ∈ starCell ε ε' i := by
    intro ε ε' hε hε'
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel
  obtain ⟨i, hi⟩ := key (up_cases σ P) (dn_cases σ P) D hD
  exact ⟨siteCell σ P i, siteCell_mem_cells hσ hP i, self_mem_siteCell σ P i, mem_siteCell.mpr hi⟩

/-- The Voronoi cell of the centre of an accurate chart lies in a ball of radius `1/√2 + C E`,
where `E` bounds the length errors of the edges of the fourteen cells at the centre. -/
theorem vor_subset_of_chart : ∃ τ > 0, ∃ C > 0, ∀ {X : Set E3} {o : E3} {r ε : ℝ}
    {σ : ℤ → ZMod 3} {φ : E3 → E3} {D : Set E3}, AChart X o r ε σ φ D → 2 ≤ r → ε ≤ τ → ∀ E ≥ 0,
    (∀ K ∈ cells (Bar σ), o ∈ K → ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 →
      |dist (φ x) (φ y) - 1| ≤ E) →
    Vor X (φ o) ⊆ closedBall (φ o) (1 / √2 + C * E) := by
  obtain ⟨τ, hτ, C, hC, hrig⟩ := patch_rigidity 2
  refine ⟨min τ (1 / (80 * (C + 1))), lt_min hτ (by positivity), 4 * C + 2, by positivity, ?_⟩
  intro X o r ε σ φ D h hr hε E hE hedge
  have hσ := h.adj
  have ho := h.ctr
  have hs2 : (√2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hball : ∀ K ∈ cells (Bar σ), o ∈ K → (K : Set E3) ⊆ closedBall o 2 := fun K hK hoK y hy =>
    (dist_le_of_mem_cell hK.2 hy hoK).trans hs2
  have hnear : ∀ y ∈ Bar σ, dist y o ≤ 2 → φ y ∈ X ∧ dist (φ y) y ≤ ε := fun y hy hyo =>
    h.near y (h.mem_dom hy (hyo.trans hr))
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hnear o ho (by rw [dist_self]; norm_num)).2
  -- the length errors are also bounded by twice the tolerance
  have hedge' : ∀ K ∈ cells (Bar σ), o ∈ K → ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 →
      |dist (φ x) (φ y) - 1| ≤ min E (2 * ε) := by
    intro K hK hoK x hx y hy hxy
    refine le_min (hedge K hK hoK x hx y hy hxy) ?_
    have h1 := (hnear x (hK.1 hx) (hball K hK hoK hx)).2
    have h2 := (hnear y (hK.1 hy) (hball K hK hoK hy)).2
    have h3 := dist_triangle4 (φ x) x y (φ y)
    have h4 := dist_triangle4 x (φ x) (φ y) y
    rw [dist_comm y (φ y)] at h3
    rw [dist_comm x (φ x)] at h4
    rw [abs_le]
    constructor <;> linarith
  set E' := min E (2 * ε) with hE'
  have hE'0 : 0 ≤ E' := le_min hE (by linarith)
  have hE'E : E' ≤ E := min_le_left _ _
  have hsmall : 2 * (C + 1) * E' ≤ 1 / 20 := by
    have h1 : E' ≤ 2 * (1 / (80 * (C + 1))) :=
      (min_le_right _ _).trans (by linarith [hε.trans (min_le_right _ _)])
    calc 2 * (C + 1) * E' ≤ 2 * (C + 1) * (2 * (1 / (80 * (C + 1)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 20 := by field_simp; norm_num
  obtain ⟨g, hg⟩ := hrig σ o ho (finite_cells_at hσ ho).toFinset
    (by
      obtain ⟨w, hw, hwo, -⟩ := exists_contact_toward hσ ho 0
      obtain ⟨K, hK, h1, -⟩ := exists_cell_of_contact hσ ho hw hwo
      exact ⟨K, (finite_cells_at hσ ho).mem_toFinset.mpr ⟨hK, h1⟩⟩)
    (fun K hK => by
      rw [Finite.mem_toFinset] at hK
      exact ⟨hK.1, hball K hK.1 hK.2⟩)
    (faceConnected_star hσ ho) φ id
    (fun K hK y hy => by
      rw [Finite.mem_toFinset] at hK
      exact ⟨(hnear y (hK.1.1 hy) (hball K hK.1 hK.2 hy)).2.trans (hε.trans (min_le_left _ _)),
        by simpa using hτ.le⟩) E' hE'0
    (fun K hK y hy y' hy' hd => by
      rw [Finite.mem_toFinset] at hK
      rw [id, id, hd]
      exact hedge' K hK.1 hK.2 y hy y' hy' hd)
  have hlin : ∀ v, g.toRealLinearIsometryEquiv (v - o) = g v - g o := by
    intro v
    simp only [map_sub, IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_sub_sub_cancel_right]
  have hmain := vor_subset_of_contacts hσ ho (Q := g.toRealLinearIsometryEquiv) (φ := φ) (X := X)
    (E := E') (η := 2 * C * E') hE'0 (by nlinarith) (by positivity) (by nlinarith) (by
      intro v hv hvo
      obtain ⟨K, hK, hoK, hvK⟩ := exists_cell_of_contact hσ ho hv hvo
      have hKm := (finite_cells_at hσ ho).mem_toFinset.mpr ⟨hK, hoK⟩
      refine ⟨(hnear v hv (by rw [hvo]; norm_num)).1, ?_, ?_⟩
      · have h1 := hg K hKm v hvK
        have h2 := hg K hKm o hoK
        rw [id, dist_eq_norm] at h1 h2
        have e : φ v - φ o - (g v - g o) = (φ v - g v) - (φ o - g o) := by abel
        rw [hlin, e]
        refine (norm_sub_le _ _).trans ?_
        linarith
      · have h1 := (abs_le.mp (hedge' K hK hoK v hvK o hoK hvo)).2
        linarith)
  refine hmain.trans (closedBall_subset_closedBall ?_)
  nlinarith

end Crystal.Cells
