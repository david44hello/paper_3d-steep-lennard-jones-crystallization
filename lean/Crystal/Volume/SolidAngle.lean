-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All

/-! # The formula for the solid angle of a simplex -/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales

/-- Sphere packings I, Lemma 8.4.2, with the edges numbered as in Diagram 8.1.2. It is proved as
`solidAngle`, for all nondegenerate simplices. -/
def SolidAngle : Prop :=
  ∀ v p q r : Point, 0 < Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2)
      (dist p r ^ 2) (dist p q ^ 2) →
    sol (convexHull ℝ {v, p, q, r}) v = 2 * (Real.pi / 2 - Real.arctan
      (2 * (dist v p * dist v q * dist v r +
          dist v p * (dist v q ^ 2 + dist v r ^ 2 - dist q r ^ 2) / 2 +
          dist v q * (dist v p ^ 2 + dist v r ^ 2 - dist p r ^ 2) / 2 +
          dist v r * (dist v p ^ 2 + dist v q ^ 2 - dist p q ^ 2) / 2) /
        Real.sqrt (Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2)
          (dist p r ^ 2) (dist p q ^ 2))))

end Crystal.Volume
