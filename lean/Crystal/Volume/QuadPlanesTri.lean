-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuadSigns
import Crystal.Volume.QuadPlanes
import Mathlib

/-!
# Planes between triangles and contacts

In the ideal stars every triangle of contacts is separated from every contact by a plane through
the center and two contacts, and all signs involved are stable.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Geo

/-- A plane separates a triangle from a contact. -/
theorem tri_separate : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', N (a - b) = 9 → ∀ c ∈ Star ε ε', IsTri a b c →
      ∀ p ∈ Star ε ε', ∀ q ∈ Star ε ε', N (p - q) = 9 →
        ∃ r ∈ Star ε ε', ∃ s ∈ Star ε ε', Above r s a ∧ Above r s b ∧ Above r s c ∧
          Below r s p ∧ Below r s q ∧ (0 < idet r s a ∨ 0 < idet r s b ∨ 0 < idet r s c) := by
  decide +kernel

end Crystal.Volume
