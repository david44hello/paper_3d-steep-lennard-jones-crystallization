-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All
public import Crystal.Hales.Facts

/-! # Triangular standard regions -/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open MeasureTheory
open scoped Classical

namespace Index
variable {ι : Type*} (t : Index ι) (f : ι → Point) (a : ι)

/-- The region is bounded by three arcs. -/
def triangular (R : Set Sphere) : Prop :=
  ∃ i j k, t.joined a i j ∧ t.joined a j k ∧ t.joined a k i ∧
    frontier R = arc (f i - f a) (f j - f a) ∪ arc (f j - f a) (f k - f a) ∪
      arc (f k - f a) (f i - f a)

end Index

end Crystal.Hales
