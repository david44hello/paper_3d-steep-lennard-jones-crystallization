-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Relaxation
public import Crystal.Proofs.Consequences

/-!
# Normalized models along the pressure

The normalized model that belongs to a physical pressure, with minimizing spacings.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Filter Topology Deductions
open scoped Classical

/-- The normalized model that belongs to a physical pressure, with minimizing spacings in the
box of radius `box / s`. -/
structure Normal (b s p box : ℝ) (D : Branches) (T : PathData) : Prop where
  ratio : (T.model p).b = b
  exponent : (T.model p).s = s
  family : (T.model p).gaussian = false
  allowed : (T.model p).allowed
  relaxed : (T.model p).relaxed box
  unit_pos : 0 < T.unitLength p
  weight : (T.model p).u = b * (T.unitLength p) ^ ((b-1)*s)
  pressure : p = (T.model p).P * T.dilation b s p
  spacings : D.f p = T.unitLength p * (T.model p).zF ∧
    D.a p = T.unitLength p * (T.model p).z₁ ∧
    D.d p = T.unitLength p * Model.layer (T.model p).z₁ (T.model p).z₂

end Crystal.Main
