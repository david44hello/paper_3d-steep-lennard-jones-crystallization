-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Defs

/-! Wall contacts, strains and boundary terms per period. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

/-- The number of contacts between regular sites of different type. -/
def Mcount (Z G : Set E3) (D : Finset E3) : ℝ :=
  1/2*∑ x ∈ D with x ∈ G, ({y | y ∈ G ∧ Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)}.ncard : ℝ)
/-- The squared strains of the contacts with a regular end point. -/
def Qct (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (D : Finset E3) : ℝ :=
  1/2*∑ x ∈ D, ∑ᶠ y ∈ {y | Ct Z x y ∧ (x ∈ G ∨ y ∈ G)}, (dist x y - refLen Z G L₀ zF zH x y)^2
/-- The squared strains of the contacts between exceptional sites in a cell that contains a
regular site. -/
def Qext (Z G : Set E3) (D : Finset E3) : ℝ :=
  1/2*∑ x ∈ D with x ∉ G, ∑ᶠ y ∈ {y | Ct Z x y ∧ y ∉ G ∧
    ∃ S, (isTet Z S ∨ isOct Z S) ∧ x ∈ S ∧ y ∈ S ∧ ∃ w ∈ S, w ∈ G}, (dist x y - 1)^2
/-- The total length error of the contacts that are close both to a regular and to an exceptional
site. -/
def Bdry (Z G : Set E3) (L : ℝ) (D : Finset E3) : ℝ :=
  1/2*∑ x ∈ D, ∑ᶠ y ∈ {y | Ct Z x y ∧ (∃ w ∈ G, min (dist x w) (dist y w) ≤ L) ∧
    ∃ w ∈ Z \ G, min (dist x w) (dist y w) ≤ L}, |dist x y - 1|

end Crystal.Regular
