-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! The exact inequality between a change of length and its first variation. -/

@[expose] public section
noncomputable section
namespace Crystal.Geo
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first variation never exceeds the change of length. -/
theorem first_variation_le {a : V} (ha : a ≠ 0) (h : V) :
    ⟪a, h⟫_ℝ / ‖a‖ ≤ ‖a + h‖ - ‖a‖ := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcs := real_inner_le_norm a (a + h)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hcs
  rw [div_le_iff₀ hpos]
  nlinarith

/-- For `a ≠ 0` and every `h`, the length of `a + h` exceeds its linearization at `a`
by at least `0` and by at most `‖h‖² / (2‖a‖)`. -/
theorem dist_second_order {a : V} (ha : a ≠ 0) (h : V) :
    0 ≤ ‖a + h‖ - ‖a‖ - ⟪a, h⟫_ℝ / ‖a‖ ∧
      ‖a + h‖ - ‖a‖ - ⟪a, h⟫_ℝ / ‖a‖ ≤ ‖h‖ ^ 2 / (2 * ‖a‖) := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨sub_nonneg.mpr (first_variation_le ha h), ?_⟩
  have hsq := norm_add_sq_real a h
  have key : ‖h‖ ^ 2 / (2 * ‖a‖) - (‖a + h‖ - ‖a‖ - ⟪a, h⟫_ℝ / ‖a‖)
      = (‖a + h‖ - ‖a‖) ^ 2 / (2 * ‖a‖) := by
    field_simp
    nlinarith
  have hnn : 0 ≤ (‖a + h‖ - ‖a‖) ^ 2 / (2 * ‖a‖) := by positivity
  linarith

end Crystal.Geo
