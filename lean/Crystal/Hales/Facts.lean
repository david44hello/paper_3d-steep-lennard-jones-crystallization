-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All

/-!
# Facts about the score that are proved here

They are not hypotheses of the main theorems.
-/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open scoped Classical

/-- The score of a vertex is determined by its star. The source uses this without stating it. It is
proved as `scoreLocal`. -/
def ScoreLocal : Prop :=
  ∀ (Λ : Set Point) (v : Point) (n : ℕ) (f : Fin n → Point) (t : Index (Fin n)) (a : Fin n),
    Represents Λ v f t a → t.score f a = packingScore Λ v

/-- Lemma 5.10, with the Q-system in place of the misprinted S-system. It is proved as
`Volume.transferBalance`. -/
def TransferBalance : Prop :=
  ∀ Λ, Saturated Λ → ∀ S, QSystem Λ S → ∑ v ∈ S, (index Λ).transfer id S v = 0

end Crystal.Hales
