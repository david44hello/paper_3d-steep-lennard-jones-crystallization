-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Weights
public import Crystal.Proofs.Copies
import Mathlib.Tactic

/-!
# Saturated periodic extensions

The representatives of a separated periodic set lie in a bounded cell, so their number is bounded.
An extension with the largest number of representatives in the same cell is saturated.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace Saturate
open Tiling

/-- Distinct points of `S` have distance at least one. -/
def Separated (S : Set Point) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y

/-- Separated subsets of a bounded set have boundedly many points. -/
theorem card_bound {K : Set Point} (hK : Bornology.IsBounded K) :
    ∃ N : ℕ, ∀ T : Finset Point, (T : Set Point) ⊆ K → Separated (T : Set Point) →
      T.card ≤ N := by
  obtain ⟨t, -, fin, cover⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (1 / 2) (by norm_num)
  refine ⟨fin.toFinset.card, fun T sub sep => ?_⟩
  have near (x : Point) (hx : x ∈ T) : ∃ y ∈ fin.toFinset, dist x y < 1 / 2 := by
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (cover (sub hx))
    exact ⟨y, fin.mem_toFinset.mpr hy, h⟩
  choose! f hf hd using near
  refine Finset.card_le_card_of_injOn f hf fun x hx y hy e => ?_
  by_contra ne
  have h₁ := sep x hx y hy ne
  have h₂ := hd x hx
  have h₃ := hd y hy
  rw [← e] at h₃
  linarith only [h₁, h₂, h₃, dist_triangle_right x y (f x)]

/-- The half-open cell which contains the representatives. -/
def cell (Z : Periodic) : Set Point :=
  {x | ∀ i, (Z.frame.symm (x - Z.origin)) i ∈ Set.Ico (0 : ℝ) 1}

theorem cell_bounded (Z : Periodic) : Bornology.IsBounded (cell Z) := by
  have h := (ZSpan.fundamentalDomain_isBounded (basis Z)).vadd Z.origin
  refine h.subset fun x hx => ⟨x - Z.origin, fun i => ?_, add_sub_cancel _ _⟩
  rw [coord]
  exact hx i

/-- Every point has a translate by a period in the cell. -/
theorem reduce (Z : Periodic) (x : Point) : ∃ v ∈ L Z, x - v ∈ cell Z := by
  refine ⟨ZSpan.floor (basis Z) (x - Z.origin), (ZSpan.floor (basis Z) (x - Z.origin)).2,
    fun i => ?_⟩
  have h := ZSpan.fract_mem_fundamentalDomain (basis Z) (x - Z.origin) i
  rw [coord, ZSpan.fract_apply] at h
  rwa [sub_right_comm]

/-- Translation by a period preserves the sites. -/
theorem sub_period {Z : Periodic} {x v : Point} (hx : x ∈ Z.sites) (hv : v ∈ L Z) :
    x - v ∈ Z.sites := by
  rw [sub_eq_add_neg]
  exact add_shift hx ⟨-v, (L Z).neg_mem hv⟩

/-- The periodic set with one more representative. -/
def extend (Z : Periodic) (x : Point) (hx : x ∈ cell Z) : Periodic where
  origin := Z.origin
  frame := Z.frame
  reps := insert x Z.reps
  inhabitedCell := Finset.insert_nonempty _ _
  inCell := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact Z.inCell y hy

theorem extend_sites (Z : Periodic) {x : Point} (hx : x ∈ cell Z) {y : Point} :
    y ∈ (extend Z x hx).sites ↔ y ∈ Z.sites ∨ y - x ∈ L Z := by
  constructor
  · rintro ⟨z, hz, j, rfl⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · right
      rw [add_sub_cancel_left]
      exact (shifts Z _).mpr ⟨j, rfl⟩
    · exact .inl ⟨z, hz, j, rfl⟩
  · rintro (⟨z, hz, j, rfl⟩ | h)
    · exact ⟨z, Finset.mem_insert_of_mem hz, j, rfl⟩
    · obtain ⟨j, hj⟩ := (shifts Z _).mp h
      exact ⟨x, Finset.mem_insert_self _ _, j, by
        change y = x + Z.shift j
        rw [← hj, add_sub_cancel]⟩

/-- Nonzero periods of a separated set are at least one. -/
theorem period_large {Z : Periodic} (sep : Separated Z.sites) {v : Point} (hv : v ∈ L Z)
    (ne : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨x, hx⟩ := Z.inhabitedCell
  have h := sep x (Copies.rep hx) (x - v) (sub_period (Copies.rep hx) hv) fun e =>
    ne (sub_eq_self.mp e.symm)
  rwa [dist_eq_norm, sub_sub_cancel] at h

/-- A point at distance at least one from all sites can be added with its translates. -/
theorem extend_separated {Z : Periodic} (sep : Separated Z.sites) {x : Point} (hx : x ∈ cell Z)
    (free : ∀ y ∈ Z.sites, 1 ≤ dist x y) : Separated (extend Z x hx).sites := by
  have mixed (y : Point) (hy : y ∈ Z.sites) (z : Point) (hz : z - x ∈ L Z) : 1 ≤ dist z y := by
    have h := free _ (sub_period hy hz)
    rwa [show dist x (y - (z - x)) = dist z y by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel] at h
  intro y hy z hz ne
  rcases (extend_sites Z hx).mp hy with hy | hy <;> rcases (extend_sites Z hx).mp hz with hz | hz
  · exact sep y hy z hz ne
  · rw [dist_comm]
    exact mixed y hy z hz
  · exact mixed z hz y hy
  · rw [dist_eq_norm]
    refine period_large sep ?_ (sub_ne_zero.mpr ne)
    have h := (L Z).sub_mem hy hz
    rwa [sub_sub_sub_cancel_right] at h

/-- Extensions of `Z` with the same periods. -/
structure Extends (Z U : Periodic) : Prop where
  origin : U.origin = Z.origin
  frame : U.frame = Z.frame
  sub : Z.reps ⊆ U.reps
  separated : Separated U.sites

/-- An extension with the largest number of representatives. -/
theorem exists_max {Z : Periodic} (sep : Separated Z.sites) :
    ∃ U, Extends Z U ∧ ∀ V, Extends Z V → V.n ≤ U.n := by
  obtain ⟨N, bound⟩ := card_bound (cell_bounded Z)
  let P : ℕ → Prop := fun k => ∃ U, Extends Z U ∧ U.n = k
  have upper (k : ℕ) (h : P k) : k ≤ N := by
    obtain ⟨U, e, rfl⟩ := h
    refine bound U.reps (fun x hx i => ?_) fun x hx y hy =>
      e.separated x (Copies.rep hx) y (Copies.rep hy)
    have := U.inCell x hx i
    rwa [e.origin, e.frame] at this
  have start : P Z.n := ⟨Z, ⟨rfl, rfl, Finset.Subset.refl _, sep⟩, rfl⟩
  obtain ⟨U, e, h⟩ := Nat.findGreatest_spec (upper _ start) start
  refine ⟨U, e, fun V hV => ?_⟩
  rw [h]
  exact Nat.le_findGreatest (upper _ ⟨V, hV, rfl⟩) ⟨V, hV, rfl⟩

/-- A largest extension leaves no hole of radius one. -/
theorem no_hole {Z U : Periodic} (e : Extends Z U) (most : ∀ V, Extends Z V → V.n ≤ U.n)
    (x : Point) : ∃ y ∈ U.sites, dist x y < 1 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv, hc⟩ := reduce U x
  have free (y : Point) (hy : y ∈ U.sites) : 1 ≤ dist (x - v) y := by
    have := h _ (add_shift hy ⟨v, hv⟩)
    rwa [show dist x (y + v) = dist (x - v) y by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel] at this
  have fresh : x - v ∉ U.reps := by
    intro hx
    have := free _ (Copies.rep hx)
    rw [dist_self] at this
    linarith only [this]
  have := most (extend U (x - v) hc) ⟨e.origin, e.frame,
    e.sub.trans (Finset.subset_insert _ _), extend_separated e.separated hc free⟩
  have card : (extend U (x - v) hc).n = U.n + 1 := Finset.card_insert_of_notMem fresh
  omega

/-- Separation one and holes smaller than one mean saturation after doubling. -/
theorem saturated_double {S : Set Point} (sep : Separated S)
    (hole : ∀ x, ∃ y ∈ S, dist x y < 1) : Hales.Saturated (Hales.double S) := by
  have scale (x y : Point) : dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
    rw [dist_smul₀, Real.norm_ofNat]
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h' : dist ((2 : ℝ) • x) ((2 : ℝ) • y) < 2 := h
    rw [scale] at h'
    by_contra ne
    have := sep x hx y hy fun e => ne (congrArg _ e)
    linarith only [h', this]
  · intro x
    obtain ⟨y, hy, h⟩ := hole ((2 : ℝ)⁻¹ • x)
    refine ⟨(2 : ℝ) • y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← smul_inv_smul₀ (two_ne_zero' ℝ) x, scale]
    linarith only [h]

end Saturate

/-- A separated periodic set has a saturated periodic extension in the same period cell. -/
theorem saturate_cell (Z : Periodic)
    (sep : ∀ x ∈ Z.sites, ∀ y ∈ Z.sites, x ≠ y → 1 ≤ dist x y) :
    ∃ U : Periodic, U.frame = Z.frame ∧ U.origin = Z.origin ∧ Z.reps ⊆ U.reps ∧
      (∀ x ∈ U.sites, ∀ y ∈ U.sites, x ≠ y → 1 ≤ dist x y) ∧
      (∀ x, ∃ y ∈ U.sites, dist x y < 1) := by
  obtain ⟨U, e, most⟩ := Saturate.exists_max sep
  exact ⟨U, e.frame, e.origin, e.sub, e.separated, Saturate.no_hole e most⟩

/-- A separated periodic set has a saturated periodic extension with a multiple of its period. -/
theorem saturate (Z : Periodic) (sep : ∀ x ∈ Z.sites, ∀ y ∈ Z.sites, x ≠ y → 1 ≤ dist x y) :
    ∃ U : Periodic, Z.sites ⊆ U.sites ∧ Hales.Saturated (Hales.double U.sites) ∧
      (∀ j, ∃ i, U.shift j = Z.shift i) := by
  obtain ⟨U, frame, -, sub, sep', hole⟩ := saturate_cell Z sep
  have shift (j : Fin 3 → ℤ) : U.shift j = Z.shift j := by
    rw [Periodic.shift, Periodic.shift, frame]
  refine ⟨U, ?_, Saturate.saturated_double sep' hole, fun j => ⟨j, shift j⟩⟩
  rintro x ⟨y, hy, j, rfl⟩
  exact ⟨y, sub hy, j, by rw [shift]⟩

end Crystal.Defect
