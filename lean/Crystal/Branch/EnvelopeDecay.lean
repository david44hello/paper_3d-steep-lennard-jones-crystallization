-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.ContactCurvature

/-! The envelope of an admissible interaction and its decay. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The envelope is positive at every positive distance. -/
theorem env_pos {b s r P : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (hr : 0 < r) : 0 < A r := by
  cases h with
  | pow u h0 h1 =>
    have e1 : 0 < r^(-(b*s)) := rpow_pos_of_pos hr _
    have e2 : 0 < r^(-s) := rpow_pos_of_pos hr _
    unfold Apow
    positivity
  | gauss => exact exp_pos _

/-- The envelope dominates the interaction. -/
theorem abs_le_env {b s t P : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (ht : 0 < t) :
    |W t| ≤ A t := by
  cases h with
  | pow u h0 h1 =>
    have e1 : 0 < t^(-(b*s)) := rpow_pos_of_pos ht _
    have e2 : 0 < t^(-s) := rpow_pos_of_pos ht _
    have e3 : 0 ≤ u*t^(-s) := by positivity
    unfold Wpow Apow
    rw [abs_le]
    constructor <;> linarith
  | gauss => exact (abs_of_pos (exp_pos _)).le

/-- The decay factor of the envelope between two distances. It depends on the distances only. -/
def decayFactor (r r' : ℝ) : ℝ := max (r/r') (exp (-(r'^2-r^2)))

theorem decayFactor_pos (r r' : ℝ) : 0 < decayFactor r r' :=
  lt_max_of_lt_right (exp_pos _)

/-- The decay factor is below one when the second distance is larger. -/
theorem decayFactor_lt_one {r r' : ℝ} (hr : 0 < r) (hrr : r < r') : decayFactor r r' < 1 := by
  refine max_lt ((div_lt_one (hr.trans hrr)).2 hrr) ?_
  rw [exp_lt_one_iff]
  nlinarith

/-- Between two distances the envelope shrinks at least by the `s`-th power of the decay
factor. -/
theorem env_ratio {b s r r' P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P)
    (hr : 0 < r) (hrr : r ≤ r') : A r' ≤ (max (r/r') (exp (-(r'^2-r^2))))^s * A r := by
  have hr' : 0 < r' := hr.trans_le hrr
  cases h with
  | pow u h0 h1 =>
    have key (x : ℝ) (hx : s ≤ x) :
        r'^(-x) ≤ (max (r/r') (exp (-(r'^2-r^2))))^s * r^(-x) := by
      have q0 : 0 < r/r' := div_pos hr hr'
      have e1 : r'^(-x) = (r/r')^x * r^(-x) := by
        rw [div_rpow hr.le hr'.le, rpow_neg hr.le, rpow_neg hr'.le]
        have := (rpow_pos_of_pos hr x).ne'
        field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hr.le _)
      calc (r/r')^x ≤ (r/r')^s :=
            rpow_le_rpow_of_exponent_ge q0 ((div_le_one hr').2 hrr) hx
        _ ≤ _ := rpow_le_rpow q0.le (le_max_left _ _) hs.le
    have k1 := key (b*s) (by nlinarith)
    have k2 := mul_le_mul_of_nonneg_left (key s le_rfl) h0
    unfold Apow
    linarith
  | gauss =>
    have e1 : Wg s r' = (exp (-(r'^2-r^2)))^s * Wg s r := by
      rw [Wg, Wg, ← exp_mul, ← exp_add]
      congr 1
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    exact rpow_le_rpow (exp_pos _).le (le_max_right _ _) hs.le

/-- For distances at least one the envelope is at most `(1+b) r^(-s)`. -/
theorem env_le {b s r P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P)
    (hr : 1 ≤ r) : A r ≤ (1+b)*r^(-s) := by
  have hr0 : 0 < r := by linarith
  have e2 : 0 < r^(-s) := rpow_pos_of_pos hr0 _
  cases h with
  | pow u h0 h1 =>
    have hu : u ≤ b := h1.trans (umax_lt hb hs).le
    have k1 : r^(-(b*s)) ≤ r^(-s) := rpow_le_rpow_of_exponent_le hr (by nlinarith)
    have k2 : u*r^(-s) ≤ b*r^(-s) := by gcongr
    unfold Apow
    linarith
  | gauss =>
    have k1 : log r ≤ r^2-1 := by
      have := log_le_sub_one_of_pos hr0
      nlinarith
    have k2 : Wg s r ≤ r^(-s) := by
      rw [Wg, rpow_def_of_pos hr0]
      apply exp_le_exp.2
      nlinarith
    have k3 : 0 < b*r^(-s) := by positivity
    linarith

/-- At a fixed distance larger than one the envelope beats every power of `s`, uniformly over the
admissible interactions. -/
theorem env_small {b r ε : ℝ} (hb : 1 < b) (hr : 1 < r) (k : ℕ) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → s^k * A r ≤ ε := by
  have hr0 : 0 < r := by linarith
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (log r) (log_pos hr)).const_mul
    (1+b)
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  refine ⟨max N 1, by positivity, fun s hs W A P h ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hs)
  have h2 := hN s ((le_max_left _ _).trans hs)
  rw [rpow_natCast] at h2
  have h3 : r^(-s) = exp (-log r*s) := by
    rw [rpow_def_of_pos hr0]
    congr 1
    ring
  calc s^k*A r ≤ s^k*((1+b)*r^(-s)) :=
        mul_le_mul_of_nonneg_left (env_le hb hs0 h hr.le) (by positivity)
    _ = (1+b)*(s^k*exp (-log r*s)) := by rw [h3]; ring
    _ ≤ ε := h2

end Crystal.Branch
