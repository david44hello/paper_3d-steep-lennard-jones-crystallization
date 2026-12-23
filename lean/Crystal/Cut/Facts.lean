-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All
public import Crystal.Volume.Balance
public import Crystal.Volume.TransferBalance
public import Crystal.Volume.SolidAngleProof
public import Crystal.Hales.Local

/-! # Facts about the score that are proved and not cited -/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Hales

/-- The score of a vertex is determined by its star. This is proved, not cited. -/
theorem ScoreFacts.star (_ : ScoreFacts) : ScoreLocal := scoreLocal

/-- The transfers of a simplex add up to zero. This is proved, not cited. -/
theorem ScoreFacts.balance (_ : ScoreFacts) : TransferBalance := Volume.transferBalance

/-- The formula for the solid angle of a simplex. This is proved, not cited. -/
theorem ScoreFacts.angle (_ : ScoreFacts) : Volume.SolidAngle := Volume.solidAngle

end Crystal.Defect
