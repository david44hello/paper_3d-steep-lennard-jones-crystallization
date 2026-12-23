-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.BandLimits
public import Crystal.Branch.EnvelopeDecay

/-! Off the critical band the energy gap of the two crystals is not small. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Crystal.Regular
open Crystal.Branch

/-- The value of the power interaction at `√(8/3)` and its envelope there. -/
theorem Wpow_T0 (b s u : ℝ) :
    Wpow b s u T0 = T0^(-s)*(T0^(-((b-1)*s)) - u) ∧
      Apow b s u T0 = T0^(-s)*(T0^(-((b-1)*s)) + u) := by
  have h : T0^(-(b*s)) = T0^(-s)*T0^(-((b-1)*s)) := by
    rw [← rpow_add T0_pos]; congr 1; ring
  unfold Wpow Apow
  rw [h]
  constructor <;> ring

/-- Off the critical band the interaction at `√(8/3)` is at least a third of its envelope. -/
theorem off_band_value {b s u : ℝ}
    (h : u ≤ T0^(-((b-1)*s))/2 ∨ 2*T0^(-((b-1)*s)) ≤ u) :
    Apow b s u T0/3 ≤ |Wpow b s u T0| := by
  obtain ⟨h1, h2⟩ := Wpow_T0 b s u
  have h3 : 0 < T0^(-s) := rpow_pos_of_pos T0_pos _
  have h4 : 0 < T0^(-((b-1)*s)) := rpow_pos_of_pos T0_pos _
  rw [h1, h2, abs_mul, abs_of_pos h3, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h3.le
  rcases h with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- If the interaction at `√(8/3)` is at least a third of its envelope and `Δ` is close to
`-W(√(8/3))`, then `Δ` is at least a quarter of the envelope. -/
theorem gap_of_value {b : ℝ} (hb : 1 < b) (C : ℝ) : ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
    Adm b s W A P → A T0/3 ≤ |W T0| → ∀ Δ : ℝ, |Δ + W T0| ≤ C*(A √3 + A T0^2) →
      A T0/4 ≤ |Δ| := by
  have hT : T0 < √3 := by unfold T0; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hT1 : 1 < T0 := by linarith [T0_lower]
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 (eventually_rpow_le (decayFactor_pos T0 √3)
    (decayFactor_lt_one T0_pos hT) |C| (show (0:ℝ) < 1/24 by norm_num))
  obtain ⟨s₂, h2, h₂⟩ := env_small hb hT1 0 (show (0:ℝ) < 1/(24*(|C|+1)) by positivity)
  refine ⟨max s₁ s₂, lt_max_of_lt_right h2, fun s hs W A P h hW Δ hΔ => ?_⟩
  have hs0 : 0 < s := h2.trans_le ((le_max_right _ _).trans hs)
  have hB : 0 < A T0 := env_pos h T0_pos
  have h3 := h₁ s ((le_max_left _ _).trans hs)
  have h4 := h₂ s ((le_max_right _ _).trans hs) W A P h
  have h5 : A √3 ≤ (decayFactor T0 √3)^s * A T0 := env_ratio hb hs0 h T0_pos hT.le
  have h6 : |C| * A √3 ≤ A T0/24 := by
    calc |C| * A √3 ≤ |C| * ((decayFactor T0 √3)^s * A T0) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = |C| * (decayFactor T0 √3)^s * A T0 := by ring
      _ ≤ 1/24 * A T0 := mul_le_mul_of_nonneg_right h3 hB.le
      _ = _ := by ring
  have h7 : |C| * A T0^2 ≤ A T0/24 := by
    rw [pow_zero, one_mul, le_div_iff₀ (by positivity)] at h4
    nlinarith [abs_nonneg C]
  have h8 : C * (A √3 + A T0^2) ≤ |C| * (A √3 + A T0^2) :=
    mul_le_mul_of_nonneg_right (le_abs_self C)
      (add_nonneg (env_pos h (by positivity)).le (sq_nonneg _))
  have h9 : |W T0| ≤ |Δ + W T0| + |Δ| := by
    have := abs_sub (Δ + W T0) Δ
    rwa [add_sub_cancel_left] at this
  linarith

/-- For steep interactions outside the critical band, a number `Δ` that agrees with `-W(√(8/3))` up
to the next terms of the expansion is at least a quarter of the envelope at `√(8/3)`. The first
part concerns the powers, the second part the Gaussian. -/
theorem off_band_gap {b : ℝ} (hb : 1 < b) (C : ℝ) : ∃ s₀ > 0, ∀ s ≥ s₀,
    (∀ u Δ : ℝ, 0 ≤ u → u ≤ umax b s → (u ≤ T0^(-((b-1)*s))/2 ∨ 2*T0^(-((b-1)*s)) ≤ u) →
      |Δ + Wpow b s u T0| ≤ C*(Apow b s u √3 + Apow b s u T0^2) → Apow b s u T0/4 ≤ |Δ|) ∧
    ∀ Δ : ℝ, |Δ + Wg s T0| ≤ C*(Wg s √3 + Wg s T0^2) → Wg s T0/4 ≤ |Δ| := by
  obtain ⟨s₀, h0, h⟩ := gap_of_value hb C
  refine ⟨s₀, h0, fun s hs => ⟨fun u Δ hu hu1 ho hΔ => ?_, fun Δ hΔ => ?_⟩⟩
  · exact h s hs _ _ _ (.pow u hu hu1) (off_band_value ho) Δ hΔ
  · refine h s hs _ _ _ .gauss ?_ Δ hΔ
    have : 0 < Wg s T0 := exp_pos _
    rw [abs_of_pos this]
    linarith

end Crystal.Regular
