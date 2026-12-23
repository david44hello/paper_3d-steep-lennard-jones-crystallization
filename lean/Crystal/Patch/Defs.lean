-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Counts
public import Crystal.Tail.Defs
public import Crystal.Cells.Defs

/-! # The energy of the unit crystal and the relaxed enthalpy at a site -/

@[expose] public section
noncomputable section
open Real Metric Set MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

/-- Half the energy and the pressure term of the unit crystal without its far tail. -/
def H0 (W : ℝ → ℝ) (P : ℝ) : ℝ := 6*W 1 + 3*W √2 + P/√2
/-- The relaxed enthalpy that belongs to the type of a site. -/
def gType (W : ℝ → ℝ) (P : ℝ) (Z : Set E3) (zF : ℝ) (zH : ℝ × ℝ) (x : E3) : ℝ :=
  if isH Z x then H2 .H W P zH else H2 .F W P (zF,zF)

end Crystal.Patch
