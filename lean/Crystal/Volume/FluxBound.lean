-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Balance
public import Crystal.Volume.FluxBoundOf
import Mathlib

/-!
# The bound for the transfers in Lemma 5.2

Two forms of (5.4). In the first the weights are taken in a ball well inside the chart, where
(5.3) gives their sign. In the second they are taken in the whole chart, and the sign near its
boundary comes from the main theorem on the score.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The bound (5.4) with the weights of a ball of radius `ρ`, inside any chart of radius at
least `R` and tolerance at most `ε`. -/
theorem flux_bound_inner (ang : SolidAngle) (bal : TransferBalance) (sum : RegionSum)
    (quad : QuadBound) (inside : SimplexCells) (quarter : QuarterBound) :
    ∃ ρ R ε C : ℝ, 0 < ρ ∧ ρ ≤ R ∧ 0 < ε ∧ 0 ≤ C ∧ ∀ r η : ℝ, R ≤ r → η ≤ ε →
      ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r η →
        (∀ z ∈ Λ, dist z i ≤ ρ → 0 ≤ weight Λ z) ∧
          ∑ᶠ h ∈ Λ, |flux Λ i h| ≤ C * ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z :=
  flux_bound_of (radial_bound ang bal sum quad inside) (share_bound ang bal quarter)
    reassigned_bound

/-- The weights in a ball have a smaller sum than those in a larger ball. -/
theorem sum_weights_mono (bound : ScoreBound) (loc : ScoreLocal) {Λ : Set Point}
    (sat : Saturated (double Λ)) (i : Point) {ρ R : ℝ} (le : ρ ≤ R) :
    ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z ≤
      ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ R}, weight Λ z := by
  have inner := ball_finite sat.1 i ρ
  have outer := ball_finite sat.1 i R
  rw [finsum_mem_eq_finite_toFinset_sum _ inner, finsum_mem_eq_finite_toFinset_sum _ outer]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ =>
    weight_nonneg bound loc sat (outer.mem_toFinset.mp hx).1
  intro x hx
  have hx' := inner.mem_toFinset.mp hx
  exact outer.mem_toFinset.mpr ⟨hx'.1, hx'.2.trans le⟩

/-- The bound (5.4) of Lemma 5.2. The averaging step of the paper is not needed, because all
constructions commute with translations. -/
theorem flux_bound (bound : ScoreBound) (loc : ScoreLocal) (ang : SolidAngle)
    (bal : TransferBalance) (sum : RegionSum) (quad : QuadBound)
    (inside : SimplexCells) (quarter : QuarterBound) :
    ∃ ρ ε C : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i ρ ε →
      ∑ᶠ h ∈ Λ, |flux Λ i h| ≤ C * ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z := by
  obtain ⟨ρ, R, ε, C, hρ, le, hε, hC, main⟩ :=
    flux_bound_inner ang bal sum quad inside quarter
  exact ⟨R, ε, C, hρ.trans_le le, hε, fun Λ sat i hi acc =>
    (main R ε le_rfl le_rfl Λ sat i hi acc).2.trans
      (mul_le_mul_of_nonneg_left (sum_weights_mono bound loc sat i le) hC)⟩

end Crystal.Volume
