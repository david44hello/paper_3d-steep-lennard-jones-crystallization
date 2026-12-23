-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.BandRatios

/-! Limits of the envelope ratios for steep interactions. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Crystal.Regular
open Crystal.Branch

/-- An exponential with base below `1` beats every power. -/
theorem tendsto_pow_mul_rpow {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ k * q ^ s) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (-log q) (by linarith [log_neg h0 h1])
  refine h.congr fun s => ?_
  rw [rpow_natCast, rpow_def_of_pos h0, neg_neg]

theorem eventually_pow_mul_rpow_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) (C : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ s : ℝ in atTop, C * (s ^ k * q ^ s) ≤ η := by
  have h := (tendsto_pow_mul_rpow h0 h1 k).const_mul C
  rw [mul_zero] at h
  exact h.eventually_le_const hη

theorem eventually_rpow_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (C : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ s : ℝ in atTop, C * q ^ s ≤ η := by
  simpa using eventually_pow_mul_rpow_le h0 h1 0 C hη

/-- In the critical band, for steep interactions, `-W(√6)` is the envelope at `√6` up to a small
relative error, and powers of `s` times the squared envelope near `√(8/3)` are negligible. -/
theorem band_small {b : ℝ} (hb : 1 < b) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ ε ∈ Icc (0:ℝ) (1/16), ∀ u : ℝ,
      T0 ^ (-((b - 1) * s)) / 2 ≤ u → u ≤ 2 * T0 ^ (-((b - 1) * s)) →
      |Wpow b s u √6 + Apow b s u √6| ≤ η * Apow b s u √6 ∧
      s ^ k * Apow b s u (T0 - ε) ^ 2 ≤ η * Apow b s u √6 := by
  have q0 : (0:ℝ) < (2 / 3) ^ (b - 1) := by positivity
  have q1 : (2 / 3 : ℝ) ^ (b - 1) < 1 := rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 ((eventually_rpow_le q0 q1 4 hη).and
    (eventually_pow_mul_rpow_le q0 q1 k 18 hη))
  refine ⟨max s₁ 1, by positivity, fun s hs ε hε u h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := h₁ s ((le_max_left _ _).trans hs)
  have hs0 : 0 < s := one_pos.trans_le ((le_max_right _ _).trans hs)
  rw [← rpow_mul (by norm_num)] at h3 h4
  have hu : 0 ≤ u := by
    have : 0 < T0 ^ (-((b - 1) * s)) := rpow_pos_of_pos T0_pos _
    linarith
  have hJ : 0 < Apow b s u √6 := Apow_pos hu (by positivity)
  obtain ⟨n1, n2, n3⟩ := near_center hε.1 hε.2
  constructor
  · have h5 := band_value h1
    rw [show -Wpow b s u √6 - Apow b s u √6 = -(Wpow b s u √6 + Apow b s u √6) by ring,
      abs_neg] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right h3 hJ.le)
  · have h5 := mul_le_mul_of_nonneg_left (band_sq_near hb hs0 n1 n2 n3 h1 h2) (pow_pos hs0 k).le
    refine h5.trans ?_
    calc _ = 18 * (s ^ k * (2 / 3) ^ ((b - 1) * s)) * Apow b s u √6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hJ.le

/-- For steep interactions the envelope at `√6` and powers of `s` times the squared envelope near
`√(8/3)` are negligible against the envelope at `√(8/3)`. -/
theorem off_band_small {b : ℝ} (hb : 1 < b) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ ε ∈ Icc (0:ℝ) (1/16), ∀ W A P, Adm b s W A P →
      A √6 ≤ η * A T0 ∧ s ^ k * A (T0 - ε) ^ 2 ≤ η * A T0 := by
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 ((eventually_rpow_le (show (0:ℝ) < 2 / 3 by norm_num)
    (by norm_num) 1 hη).and
    (eventually_pow_mul_rpow_le (show (0:ℝ) < 2 / 3 by norm_num) (by norm_num) k (2 * b) hη))
  refine ⟨max s₁ 1, by positivity, fun s hs ε hε W A P h => ?_⟩
  obtain ⟨h3, h4⟩ := h₁ s ((le_max_left _ _).trans hs)
  have hs0 : 0 < s := one_pos.trans_le ((le_max_right _ _).trans hs)
  have hB : 0 < A T0 := by
    cases h with
    | pow u h0 h1 => exact Apow_pos h0 T0_pos
    | gauss => exact exp_pos _
  obtain ⟨n1, n2, n3⟩ := near_center hε.1 hε.2
  obtain ⟨h5, h6⟩ := all_sq hb hs0 h n1 n3
  constructor
  · rw [one_mul] at h3
    exact h5.trans (mul_le_mul_of_nonneg_right h3 hB.le)
  · refine (mul_le_mul_of_nonneg_left h6 (pow_pos hs0 k).le).trans ?_
    calc _ = 2 * b * (s ^ k * (2 / 3) ^ s) * A T0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hB.le

end Crystal.Regular
