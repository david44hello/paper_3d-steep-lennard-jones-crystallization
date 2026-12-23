-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All

/-! The enthalpy of an ideal crystal from its first two shells. -/

@[expose] public section
noncomputable section
namespace Crystal
open scoped Classical

namespace Model

def ref (A : Model) := 6*A.W 1 + 3*A.W (Real.sqrt 2) + A.P * vCell

end Model

end Crystal
