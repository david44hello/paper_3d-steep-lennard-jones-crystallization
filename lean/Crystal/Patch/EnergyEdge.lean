-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ChartTransfer

/-! Two tetrahedra and two octahedra meet at every contact of a regular site. -/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular

theorem check_edge_tet : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ), ∀ k ∈ star x y,
    (((triples x y).image (insert 0)).filter (k ∈ ·)).card = 2 := by decide +kernel

theorem check_edge_oct : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ), ∀ k ∈ star x y,
    (((six x y).image (octAt x y)).filter (k ∈ ·)).card = 2 := by decide +kernel

variable {a : ℤ → ℤ}

theorem mem_mv (a : ℤ → ℤ) (i k : Ix) (S : Finset Ix) :
    mv a i k ∈ S.map (mv a i).toEmbedding ↔ k ∈ S := by
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Two tetrahedra of an ideal stacking contain a given contact. -/
theorem ideal_edge_tet (ha : IsWord a) {i k : Ix} (hk : q3 a i k = 3) :
    {S : Finset Ix | (idTet a S ∧ i ∈ S) ∧ k ∈ S}.ncard = 2 := by
  have h := isNormal_red ha i
  rw [ncard_mv (mv a i) (((triples (red a i 1) (red a i (-1))).image (insert 0)).filter
    (mv a i k ∈ ·)) _ fun S => ?_]
  · exact check_edge_tet _ h.one _ h.neg _ ((contact_mv_iff ha i k).1 hk)
  · rw [Finset.mem_filter, Finset.mem_image, ← h.tet_iff, idTet_mv, zero_mem_mv, mem_mv]

/-- Two octahedra of an ideal stacking contain a given contact. -/
theorem ideal_edge_oct (ha : IsWord a) {i k : Ix} (hk : q3 a i k = 3) :
    {S : Finset Ix | (idOct a S ∧ i ∈ S) ∧ k ∈ S}.ncard = 2 := by
  have h := isNormal_red ha i
  rw [ncard_mv (mv a i) (((six (red a i 1) (red a i (-1))).image
    (octAt (red a i 1) (red a i (-1)))).filter (mv a i k ∈ ·)) _ fun S => ?_]
  · exact check_edge_oct _ h.one _ h.neg _ ((contact_mv_iff ha i k).1 hk)
  · rw [Finset.mem_filter, Finset.mem_image, ← h.oct_iff, idOct_mv, zero_mem_mv, mem_mv]

variable {Z : Set E3} {x : E3} {r ε : ℝ} {φ : Ix → E3}

/-- Passage from the cells at a site to the cells at a contact. -/
theorem ncard_edge {p : Finset Ix → Prop} {p' : Finset E3 → Prop} (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hb : BijOn (fun T : Finset Ix => T.image φ) {T | p T ∧ 0 ∈ T}
      {S | p' S ∧ φ 0 ∈ S})
    (hd : ∀ T, p T → 0 ∈ T → ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) {k : Ix} (hk : q3 a 0 k = 3) :
    {S | (p' S ∧ x ∈ S) ∧ φ k ∈ S}.ncard = {T | (p T ∧ 0 ∈ T) ∧ k ∈ T}.ncard := by
  have hk' : (q3 a 0 k : ℝ) ≤ 3*r^2 := by rw [hk]; push_cast; nlinarith
  have hi : InjOn (fun T : Finset Ix => T.image φ) {T | (p T ∧ 0 ∈ T) ∧ k ∈ T} :=
    hb.injOn.mono fun T hT => hT.1
  rw [← hi.ncard_image]
  congr 1
  ext S
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [← h.base] at h2
    obtain ⟨T, hT, rfl⟩ := hb.surjOn ⟨h1, h2⟩
    exact ⟨T, ⟨hT, (h.mem_image_iff (hd T hT.1 hT.2) hk').1 h3⟩, rfl⟩
  · rintro ⟨T, ⟨hT, h3⟩, rfl⟩
    have h4 := hb.mapsTo hT
    refine ⟨⟨h4.1, ?_⟩, Finset.mem_image_of_mem φ h3⟩
    rw [← h.base]; exact h4.2

/-- A regular site is a vertex of eight tetrahedra and six octahedra. -/
theorem chart_cells (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) :
    {S | isTet Z S ∧ x ∈ S}.ncard = 8 ∧ {S | isOct Z S ∧ x ∈ S}.ncard = 6 := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-4)^2 := by rw [q3_self]; push_cast; positivity
  have h1 := h.tet_bijOn hr hε h0
  have h2 := h.oct_bijOn hr hε h0
  rw [h.base] at h1 h2
  rw [← h1.image_eq, ← h2.image_eq, h1.injOn.ncard_image, h2.injOn.ncard_image]
  exact ⟨(ideal_tet h.word 0).1, (ideal_oct h.word 0).1⟩

/-- A contact of a regular site belongs to two tetrahedra and two octahedra. -/
theorem chart_edge_cells (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {y : E3}
    (hy : Ct Z x y) : {S | (isTet Z S ∧ x ∈ S) ∧ y ∈ S}.ncard = 2 ∧
      {S | (isOct Z S ∧ x ∈ S) ∧ y ∈ S}.ncard = 2 := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-4)^2 := by rw [q3_self]; push_cast; positivity
  have h0' : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
  have hc := h.contacts_bijOn hr hε h0'
  rw [h.base] at hc
  obtain ⟨k, hk, rfl⟩ := hc.surjOn hy
  constructor
  · rw [ncard_edge h hr (h.tet_bijOn hr hε h0) (fun T hT h1 k' hk' => ?_) hk,
      ideal_edge_tet h.word hk]
    exact dom_mono (by linarith) (by linarith)
      (dom_step (show (0:ℝ) ≤ r-4 by linarith) h0 (idTet_dq hT h1 hk'))
  · rw [ncard_edge h hr (h.oct_bijOn hr hε h0) (fun T hT h1 k' hk' => ?_) hk,
      ideal_edge_oct h.word hk]
    exact dom_mono (by linarith) (by linarith)
      (dom_step (show (0:ℝ) ≤ r-4 by linarith) h0 (idOct_dq h.word hT h1 hk'))

/-- A regular site has twelve contacts and six octahedral partners. -/
theorem chart_counts (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) :
    {y | Ct Z x y}.ncard = 12 ∧ {y | Opp Z x y}.ncard = 6 := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-4)^2 := by rw [q3_self]; push_cast; positivity
  have h0' : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
  have h1 := h.contacts_bijOn hr hε h0'
  have h2 := h.partners_bijOn hr hε h0
  rw [h.base] at h1 h2
  rw [← h1.image_eq, ← h2.image_eq, h1.injOn.ncard_image, h2.injOn.ncard_image]
  exact ⟨ncard_contacts h.word 0, ncard_partners h.word 0⟩

end Crystal.Patch
