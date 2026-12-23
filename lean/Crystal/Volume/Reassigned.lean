-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.ReassignedCrossing
public import Crystal.Volume.ReassignedRadius
import Mathlib

/-!
# Volume reassigned to other vertices

The points of an ordinary cell that belong to another modified cell lie in a thin spherical
shell, whose thickness is bounded by the excess lengths of the patch.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The volume of a spherical shell. -/
theorem shell_volume (i : Point) {s R : ℝ} (hs : 0 ≤ s) (le : s ≤ R) :
    volume.real (Metric.closedBall i R \ Metric.ball i s) =
      (R ^ 3 - s ^ 3) * volume.real (Metric.ball (0 : Point) 1) := by
  rw [measureReal_sdiff ((Metric.ball_subset_ball le).trans Metric.ball_subset_closedBall)
      Metric.isOpen_ball.measurableSet measure_closedBall_lt_top.ne,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume i s,
    Measure.addHaar_real_closedBall volume i (hs.trans le),
    Measure.addHaar_real_closedBall volume i hs, finrank_euclideanSpace_fin]
  ring

/-- Item (2) before Lemma 5.2: volume reassigned to other vertices. -/
theorem reassigned_bound :
    ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ h ∈ Λ, h ≠ i → reassigned Λ i h ≤ C * excess Λ i r := by
  obtain ⟨τ, hτ, C, hC, radius⟩ := ordinary_radius
  set V := volume.real (Metric.ball (0 : Point) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨3, min τ (1 / 100), (3 * (C + 2) * (1 + C) ^ 2 + 4) * V, by norm_num,
    lt_min hτ (by norm_num), fun Λ sat i hi acc h hh ne => ?_⟩
  set E := excess Λ i 3 with hE
  have hE0 : 0 ≤ E := excess_nonneg sat.1 i 3
  have generic : ∀ᵐ x : Point, x ∈ ordinary Λ i ∩ modified Λ h → 1 / 2 - E ≤ dist x i ^ 2 := by
    filter_upwards [ae_double (ae_regular sat.1), ae_double (ae_off_barriers sat.1)]
      with x reg off mem
    exact reassigned_far sat le_rfl (min_le_right _ _) acc reg off hi hh ne mem.1 mem.2
  by_cases small : E ≤ 1 / 4
  · set a := 1 / Real.sqrt 2 with ha
    have ha2 : a ^ 2 = 1 / 2 := by rw [ha, div_pow, Real.sq_sqrt (by norm_num), one_pow]
    have ha0 : 0 ≤ a := by positivity
    have ha1 : 7 / 10 ≤ a := by nlinarith only [ha2, ha0]
    have ha3 : a ≤ 3 / 4 := by nlinarith only [ha2, ha0]
    have inner : 0 ≤ a - 2 * E := by linarith only [ha1, small]
    have order : a - 2 * E ≤ a + C * E := by nlinarith only [mul_nonneg hC.le hE0, hE0]
    have shell : ordinary Λ i ∩ modified Λ h ≤ᵐ[volume]
        (Metric.closedBall i (a + C * E) \ Metric.ball i (a - 2 * E) : Set Point) := by
      filter_upwards [generic] with x far mem
      refine ⟨Metric.mem_closedBall.mpr
        (radius 3 _ (by norm_num) (min_le_left _ _) Λ sat.1 i hi acc x mem.1), fun close => ?_⟩
      have lt := pow_lt_pow_left₀ (Metric.mem_ball.mp close) dist_nonneg two_ne_zero
      have := far mem
      nlinarith only [lt, this, ha2, ha1, hE0, small]
    have finite : volume (Metric.closedBall i (a + C * E) \ Metric.ball i (a - 2 * E)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset)
    have bound : reassigned Λ i h ≤ ((a + C * E) ^ 3 - (a - 2 * E) ^ 3) * V := by
      rw [← shell_volume i inner order]
      exact ENNReal.toReal_mono finite (measure_mono_ae shell)
    have cube : (a + C * E) ^ 3 - (a - 2 * E) ^ 3 ≤ (3 * (C + 2) * (1 + C) ^ 2 + 4) * E := by
      have outer : a + C * E ≤ 1 + C := by nlinarith only [ha3, small, hC]
      have outer0 : 0 ≤ a + C * E := inner.trans order
      have factor : (a + C * E) ^ 3 - (a - 2 * E) ^ 3 = (C + 2) * E *
          ((a + C * E) ^ 2 + (a + C * E) * (a - 2 * E) + (a - 2 * E) ^ 2) := by ring
      have h₁ : (a + C * E) ^ 2 ≤ (1 + C) ^ 2 := pow_le_pow_left₀ outer0 outer 2
      have h₂ : (a + C * E) * (a - 2 * E) ≤ (a + C * E) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left order outer0
      have h₃ : (a - 2 * E) ^ 2 ≤ (a + C * E) ^ 2 := pow_le_pow_left₀ inner order 2
      have weight : 0 ≤ (C + 2) * E := by positivity
      rw [factor]
      have := mul_le_mul_of_nonneg_left
        (show (a + C * E) ^ 2 + (a + C * E) * (a - 2 * E) + (a - 2 * E) ^ 2 ≤ 3 * (1 + C) ^ 2 by
          linarith only [h₁, h₂, h₃]) weight
      linarith only [this, hE0]
    calc reassigned Λ i h ≤ ((a + C * E) ^ 3 - (a - 2 * E) ^ 3) * V := bound
      _ ≤ (3 * (C + 2) * (1 + C) ^ 2 + 4) * E * V := mul_le_mul_of_nonneg_right cube hV0
      _ = (3 * (C + 2) * (1 + C) ^ 2 + 4) * V * E := by ring
  · have ball : reassigned Λ i h ≤ V := by
      have := measureReal_mono (μ := (volume : Measure Point))
        (Set.inter_subset_left.trans ((ordinary_partition sat).2.2 i hi) :
          ordinary Λ i ∩ modified Λ h ⊆ Metric.closedBall i 1)
        measure_closedBall_lt_top.ne
      rwa [Measure.addHaar_real_closedBall volume i zero_le_one, one_pow, one_mul] at this
    have large : V ≤ 4 * V * E := by nlinarith only [not_le.mp small, hV0]
    have extra : 0 ≤ 3 * (C + 2) * (1 + C) ^ 2 * V * E := by positivity
    linarith only [ball, large, extra]

end Crystal.Volume
