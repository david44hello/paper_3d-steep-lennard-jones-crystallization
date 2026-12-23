-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialSigns
import Mathlib

/-!
# Signs of determinants at the faces of the two stars

The faces of the ideal stars are triangles and squares of contacts. Every oriented contact is the
first side of a face on its left, and all corners of a face have positive determinants.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Geo

/-- Three mutual contacts in positive order. -/
def IsTri (a b c : Z3) : Prop :=
  N (a - b) = 9 ∧ N (b - c) = 9 ∧ N (c - a) = 9 ∧ 0 < idet a b c

/-- Four contacts around a square in positive order. -/
def IsQuad (a b c d : Z3) : Prop :=
  N (a - b) = 9 ∧ N (b - c) = 9 ∧ N (c - d) = 9 ∧ N (d - a) = 9 ∧ N (a - c) = 18 ∧
    N (b - d) = 18 ∧ 0 < idet a b c

instance (a b c : Z3) : Decidable (IsTri a b c) := by unfold IsTri; infer_instance
instance (a b c d : Z3) : Decidable (IsQuad a b c d) := by unfold IsQuad; infer_instance

/-- The site `p` lies on the axis through `r`, `s` or strictly on the positive side. -/
def Above (r s p : Z3) : Prop := p = r ∨ p = s ∨ 0 < idet r s p

/-- The site `p` lies on the axis through `r`, `s` or strictly on the negative side. -/
def Below (r s p : Z3) : Prop := p = r ∨ p = s ∨ idet r s p < 0

instance (r s p : Z3) : Decidable (Above r s p) := by unfold Above; infer_instance
instance (r s p : Z3) : Decidable (Below r s p) := by unfold Below; infer_instance

/-- Every oriented contact is the first side of a triangle or of a square. -/
theorem exists_face : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', N (a - b) = 9 →
      (∃ c ∈ Star ε ε', IsTri a b c) ∨
        ∃ c ∈ Star ε ε', N (b - c) = 9 ∧ ∃ d ∈ Star ε ε', IsQuad a b c d := by decide +kernel

/-- Every contact has a contact. -/
theorem exists_contact : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∃ b ∈ Star ε ε', N (a - b) = 9 := by decide +kernel

/-- All corners of a square are positive. -/
theorem quad_signs : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', N (a - b) = 9 → ∀ c ∈ Star ε ε', N (b - c) = 9 →
      ∀ d ∈ Star ε ε', IsQuad a b c d →
        0 < idet b c d ∧ 0 < idet c d a ∧ 0 < idet d a b := by decide +kernel

end Crystal.Volume
