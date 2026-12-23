-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Basic
public import Crystal.Geo.Defs

/-! # Accurate patches of a packing, their contacts and the excess lengths -/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The packing has a chart of radius `r` and tolerance `ε` at `i`. -/
def accurate (Λ : Set Point) (i : Point) (r ε : ℝ) : Prop :=
  ∃ σ g A f, Geo.IsChart Λ i r ε σ g A f

/-- The contacts at `i`. -/
def spokes (Λ : Set Point) (i : Point) : Set Point := {j | j ∈ Λ ∧ j ≠ i ∧ dist j i ≤ 11 / 10}

/-- The sum of the excess lengths of the contacts within distance `r` of `i`, each counted
in both directions. -/
def excess (Λ : Set Point) (i : Point) (r : ℝ) : ℝ :=
  ∑ᶠ x ∈ {x | x ∈ Λ ∧ dist x i ≤ r}, ∑ᶠ y ∈ spokes Λ x, (dist y x - 1)

end Crystal.Volume
