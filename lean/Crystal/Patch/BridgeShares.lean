-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.BridgeCounts
public import Crystal.Patch.EnergyShares
import Mathlib.Tactic

/-!
# The volume shares of a cut

At a regular site the tetrahedra and octahedra of the contact graph of a cut are the cells of the
configuration. So the total share of the regular sites is at most their total Voronoi volume, up to
the boundary term.
-/

@[expose] public section
noncomputable section
open Real Metric Set MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

namespace Matched
variable {C : Charts} {X : Periodic} {K : Cut}

/-- A cell of the contact graph that contains `x` lies within distance four of `x`. -/
theorem cell_near (m : Matched C X K) {S : Finset Point} (h : K.cell S) {x y : Point}
    (hx : x ∈ S) (hy : y ∈ S) : dist y x ≤ 4 := by
  have edge : ∀ p ∈ S, ∀ q ∈ K.nbr p, dist p q < 1.1 := fun p hp q hq =>
    (m.contact_of_nbr (h.1 hp) hq).2.2.2
  by_cases e : y = x
  · rw [e, dist_self]; norm_num
  rcases h.2 with ⟨-, h4⟩ | ⟨h6, h7⟩
  · linarith [edge y hy x (h4 y hy x hx e)]
  · by_cases hn : x ∈ K.nbr y
    · linarith [edge y hy x hn]
    · obtain ⟨z, hz, hne⟩ : ∃ z ∈ S, z ∉ ({x, y} : Finset Point) :=
        Finset.exists_mem_notMem_of_card_lt_card (by
          have := Finset.card_le_two (a := x) (b := y); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      obtain ⟨u, -, uniq⟩ := h7 y hy
      have hux := uniq x ⟨hx, Ne.symm e, hn⟩
      have h1 : z ∈ K.nbr y := by
        by_contra h'
        exact hne.1 ((uniq z ⟨hz, hne.2, h'⟩).trans hux.symm)
      have hxy : y ∉ K.nbr x := by
        intro h'
        have h2 := (m.mem_nbr (h.1 hx) y).1 h'
        exact hn ((m.mem_nbr (h.1 hy) x).2 ⟨h.1 hx, e, by rw [dist_comm]; exact h2.2.2⟩)
      obtain ⟨v, -, uniq'⟩ := h7 x hx
      have hvy := uniq' y ⟨hy, e, hxy⟩
      have h3 : z ∈ K.nbr x := by
        by_contra h'
        exact hne.2 ((uniq' z ⟨hz, hne.1, h'⟩).trans hvy.symm)
      have h4 := edge y hy z h1
      have h5 := edge x hx z h3
      rw [dist_comm] at h5
      linarith [dist_triangle y z x]

/-- At a regular site the cells of the contact graph are the cells of the configuration. -/
theorem cell_iff (m : Matched C X K) {x : Point} (hx : x ∈ K.G) {S : Finset Point} (hS : x ∈ S) :
    K.cell S ↔ Cell K.Z.sites S := by
  have key : (∀ y ∈ S, dist y x ≤ 4) → ∀ p ∈ S, p ∈ K.Z.sites → ∀ q,
      (Ct K.Z.sites p q ↔ q ∈ K.nbr p) := fun near p hp hpZ q =>
    m.contact_iff_close hx hpZ ((min_le_left _ _).trans (near p hp))
  constructor
  · intro h
    have near := fun y hy => m.cell_near h hS (y := y) hy
    have con := fun p hp q => key near p hp (h.1 hp) q
    rcases h.2 with ⟨h4, h5⟩ | ⟨h6, h7⟩
    · exact Or.inl ⟨h4, fun p hp q hq hne => (con p hp q).2 (h5 p hp q hq hne)⟩
    · refine Or.inr ⟨h6, h.1, fun p hp => ?_⟩
      simpa only [con p hp] using h7 p hp
  · intro h
    have near : ∀ y ∈ S, dist y x ≤ 4 := fun y hy => (h.dist_le hy hS).trans (by norm_num)
    have sub : (S : Set Point) ⊆ K.Z.sites := fun y hy => h.sub hy
    have con := fun p hp q => key near p hp (sub hp) q
    refine ⟨sub, ?_⟩
    rcases h with ⟨h4, h5⟩ | ⟨h6, -, h7⟩
    · exact Or.inl ⟨h4, fun p hp q hq hne => (con p hp q).1 (h5 p hp q hq hne)⟩
    · refine Or.inr ⟨h6, fun p hp => ?_⟩
      simpa only [con p hp] using h7 p hp

/-- The share of a regular site. -/
theorem share_eq (m : Matched C X K) {x : Point} (hx : x ∈ K.G) :
    ∑ S ∈ cellsAt K.Z.sites x, vol S/S.card = K.share x := by
  have hZ : K.Z.sites.Pairwise fun x y => 0.99 ≤ dist x y := fun p hp q hq h => m.sep hp hq h
  unfold Cut.share
  have h1 : {S | K.cell S ∧ x ∈ S} = ((cellsAt K.Z.sites x : Finset (Finset Point)) :
      Set (Finset Point)) := by
    ext S
    rw [Finset.mem_coe, mem_cellsAt hZ, Set.mem_ofPred_eq]
    exact and_congr_left fun hS => m.cell_iff hx hS
  rw [h1, finsum_mem_coe_finset]
  rfl

end Matched

/-- The shares of the regular sites are at most their Voronoi volumes, up to the boundary term. -/
theorem shares_le : ∃ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ (C : Charts) (X : Periodic) (K : Cut),
    Matched C X K → C.ε ≤ ε → K.shares ≤ K.regularVolume + B*K.boundary C := by
  obtain ⟨ε, hε, -, B, hB, main⟩ := shares_volume
  refine ⟨ε, hε, B, hB, fun C X K m close => ?_⟩
  have h := (abs_le.1 (main _ _ _ _ (m.cfg (r := 8) (ε := ε) (by norm_num)
    (by linarith [m.large]) close))).1
  rw [Finset.sum_sub_distrib, m.boundary_eq] at h
  have h1 : ∑ x ∈ K.Z.reps with x ∈ K.G, ∑ S ∈ cellsAt K.Z.sites x, vol S/S.card = K.shares :=
    Finset.sum_congr rfl fun x hx => m.share_eq (Finset.mem_filter.1 hx).2
  have h2 : ∑ x ∈ K.Z.reps with x ∈ K.G, volume.real (Cells.Vor K.Z.sites x) = K.regularVolume :=
    rfl
  rw [h1, h2] at h
  linarith

end Crystal.Patch
