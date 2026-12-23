-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Classification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Homogeneous crystals and the local form of a matched site -/

@[expose] public section
noncomputable section
namespace Crystal.Limits
open Filter Topology
open scoped Classical

/-- The isometries that preserve the set carry the origin to each of its points. -/
def homogeneous (T : Set Point) : Prop :=
  ∀ x ∈ T, ∃ g : Point ≃ᵢ Point, g 0 = x ∧ g '' T = T

theorem fcc_homogeneous (z : ℝ) : homogeneous (fcc z) := by
  intro x hx
  refine ⟨IsometryEquiv.addRight x, zero_add x, ?_⟩
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    change u + x ∈ fcc z
    simpa using Cubic.closed hu (Cubic.closed (Cubic.origin z) hx)
  · intro hy
    exact ⟨y - x, Cubic.closed hy hx, sub_add_cancel y x⟩

theorem hcp_homogeneous {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : homogeneous (hcp a d) := by
  rw [← Hexagonal.sites ha hd]
  let X := Hexagonal.cell ha hd
  let z := Hexagonal.frame ha hd Hexagonal.offset
  rintro x ⟨y, hy, j, rfl⟩
  have move (v : Tiling.L X) : (fun q => q + v.val) '' X.sites = X.sites := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Tiling.add_shift hu v
    · intro hq
      refine ⟨q + (-v).val, Tiling.add_shift hq (-v), ?_⟩
      exact neg_add_cancel_right q v.val
  let v : Tiling.L X := ⟨X.shift j, (Tiling.shifts X _).mpr ⟨j, rfl⟩⟩
  rcases Finset.mem_insert.mp hy with rfl | h
  · exact ⟨IsometryEquiv.addRight v.val, rfl, move v⟩
  · obtain rfl : y = z := Finset.mem_singleton.mp h
    refine ⟨(IsometryEquiv.subLeft z).trans (IsometryEquiv.addRight v.val), ?_, ?_⟩
    · change z - 0 + X.shift j = _
      rw [sub_zero]
    · have flip : (fun q => z - q) '' X.sites = X.sites := by
        ext q
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact Hexagonal.swap ha hd hu
        · intro hq
          exact ⟨z - q, Hexagonal.swap ha hd hq, sub_sub_cancel z q⟩
      change (fun q => (z - q) + v.val) '' X.sites = X.sites
      conv_rhs => rw [← move v, ← flip, Set.image_image]

theorem hcp_origin (a d : ℝ) : (0 : Point) ∈ hcp a d :=
  ⟨0, 0, 0, 0, Or.inl rfl, by simp, by simp, by simp⟩

/-- After a rigid motion a matched site sits at the origin, and the sites near it are
small displacements of the points of the crystal itself. -/
theorem localForm {S : Finset Point} {x : Point} {T : Set Point} {R ε : ℝ}
    (hom : homogeneous T) (hx : x ∈ S) (hR : 0 ≤ R) (m : matchesAt S x T R ε) :
    ∃ (h : Point ≃ᵢ Point) (g : Point → Point), h 0 = x ∧ g 0 = 0 ∧
      Set.InjOn g {q | h q ∈ S ∧ ‖q‖ ≤ R} ∧
      (∀ q, h q ∈ S → ‖q‖ ≤ R → g q ∈ T ∧ dist q (g q) < ε) ∧
      ∀ p ∈ T, ‖p‖ ≤ R - ε → ∃ q, h q ∈ S ∧ ‖q‖ ≤ R ∧ g q = p := by
  obtain ⟨U, ⟨k, hk⟩, hxU, A, B, hA, hB, left, right, f, bij, fix, small⟩ := m
  obtain ⟨t, ht, rfl⟩ : x ∈ k '' T := hk ▸ hxU
  obtain ⟨i, hi, him⟩ := hom t ht
  let h := i.trans k
  have h0 : h 0 = k t := congrArg k hi
  have hT : h '' T = U := by
    change (fun q => k (i q)) '' T = U
    rw [← Set.image_image, him, hk]
  have rad (q : Point) : dist (h q) (k t) = ‖q‖ := by
    rw [← h0, h.dist_eq, dist_zero_right]
  have inA (q : Point) (hq : h q ∈ S) (hr : ‖q‖ ≤ R) : h q ∈ A :=
    left ⟨hq, Metric.mem_closedBall.mpr ((rad q).trans_le hr)⟩
  have xA : k t ∈ A := by
    have := inA 0 (h0 ▸ hx) (by rwa [norm_zero])
    rwa [h0] at this
  have pos : 0 < ε := by
    have := small _ xA
    rwa [fix, dist_self] at this
  have back (y : Point) : h (h.symm y) = y := h.apply_symm_apply y
  refine ⟨h, fun q => h.symm (f (h q)), h0, ?_, ?_, ?_, ?_⟩
  · change h.symm (f (h 0)) = 0
    rw [h0, fix, ← h0, h.symm_apply_apply]
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ eq
    exact h.injective (bij.injOn (inA p hp hp') (inA q hq hq') (h.symm.injective eq))
  · intro q hq hr
    have mem := inA q hq hr
    constructor
    · have : f (h q) ∈ h '' T := hT ▸ hB (bij.mapsTo mem)
      obtain ⟨p, hp, eq⟩ := this
      change h.symm (f (h q)) ∈ T
      rwa [← eq, h.symm_apply_apply]
    · change dist q (h.symm (f (h q))) < ε
      rw [← h.dist_eq, back]
      exact small _ mem
  · intro p hp hr
    have hpB : h p ∈ B := right ⟨hT ▸ Set.mem_image_of_mem h hp,
      Metric.mem_closedBall.mpr ((rad p).trans_le (by linarith))⟩
    obtain ⟨a, ha, eq⟩ := bij.surjOn hpB
    refine ⟨h.symm a, by rw [back]; exact hA ha, ?_, ?_⟩
    · rw [← rad, back]
      have h1 := small a ha
      have h2 := dist_triangle a (h p) (k t)
      rw [rad] at h2
      rw [eq] at h1
      linarith
    · change h.symm (f (h (h.symm a))) = p
      rw [back, eq, h.symm_apply_apply]

theorem sites_finite (X : Periodic) (r : ℝ) : {p | p ∈ X.sites ∧ ‖p‖ ≤ r}.Finite := by
  have sub : {p | p ∈ X.sites ∧ ‖p‖ ≤ r} ⊆ ⋃ y ∈ X.reps, (y + ·) ''
      (Metric.closedBall 0 (r + ‖y‖) ∩ (Tiling.L X : Set Point)) := by
    rintro p ⟨⟨y, hy, j, rfl⟩, hr⟩
    refine Set.mem_iUnion₂.mpr ⟨y, hy, X.shift j, ⟨?_, (Tiling.shifts X _).mpr ⟨j, rfl⟩⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le (y + X.shift j) y
    rw [add_sub_cancel_left] at this
    linarith
  refine Set.Finite.subset (X.reps.finite_toSet.biUnion fun y _ => ?_) sub
  exact (ZSpan.setFinite_inter (Tiling.basis X) Metric.isBounded_closedBall).image _

/-- The points other than the origin stay away from it. -/
theorem sites_gap (X : Periodic) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ X.sites, p ≠ 0 → δ ≤ ‖p‖ := by
  have fin : ({p | p ∈ X.sites ∧ ‖p‖ ≤ 1} \ {0}).Finite := (sites_finite X 1).sdiff
  obtain ⟨δ, hd, sub⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl 0
    (fun h => h.2 rfl)
  refine ⟨min δ 1, lt_min hd one_pos, fun p hp hne => ?_⟩
  by_contra! lt
  obtain ⟨h1, h2⟩ := lt_min_iff.mp lt
  exact sub (mem_ball_zero_iff.mpr h1) ⟨⟨hp, h2.le⟩, hne⟩

/-- Every point of space has a site within a fixed distance. -/
theorem sites_net (X : Periodic) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Point, ∃ p ∈ X.sites, dist z p ≤ ρ := by
  obtain ⟨a, ha⟩ := X.inhabitedCell
  refine ⟨Propagation.radius X + 1, ?_, fun z => ?_⟩
  · have : 0 ≤ Propagation.radius X := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · obtain ⟨v, per, near⟩ := Propagation.latticeNet X le_rfl a z
    refine ⟨a + v, (per a).mpr (Copies.rep ha), ?_⟩
    rw [dist_comm]
    linarith

end Crystal.Limits
