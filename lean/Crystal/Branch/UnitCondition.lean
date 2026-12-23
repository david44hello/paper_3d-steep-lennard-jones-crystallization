-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.ContactCurvature
public import Crystal.Branch.VolumeDerivatives

/-! The normalized pressure in terms of the first derivatives at the two shortest distances. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The derivative of the power interaction. -/
theorem deriv_Wpow (b s u : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (Wpow b s u) t = -(b*s)*t^(-(b*s)-1) + u*s*t^(-s-1) := by
  rw [(Wpow_deriv b s u t ht).1, show -(b*s+1) = -(b*s)-1 by ring, show -(s+1) = -s-1 by ring]

/-- The derivative of the Gaussian interaction. -/
theorem deriv_Wg (s : ℝ) {t : ℝ} (ht : 0 < t) : deriv (Wg s) t = -(2*s*t)*Wg s t :=
  (Wg_deriv s t ht).1

/-- The two contact terms of the power interaction, for every real parameter. -/
theorem contact_pow (b s u : ℝ) :
    -6*deriv (Wpow b s u) 1 - 3*√2*deriv (Wpow b s u) √2
      = 3*s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s))) := by
  have h2 : 0 < √2 := by positivity
  have e (x : ℝ) : √2*√2^(-x-1) = √2^(-x) := by
    rw [rpow_sub h2, rpow_one]
    field_simp
  rw [deriv_Wpow b s u one_pos, deriv_Wpow b s u h2]
  simp only [one_rpow]
  linear_combination 3*(b*s)*e (b*s) - 3*(u*s)*e s

/-- The two contact terms of the Gaussian interaction. -/
theorem contact_gauss (s : ℝ) :
    -6*deriv (Wg s) 1 - 3*√2*deriv (Wg s) √2 = 12*s*(1+exp (-s)) := by
  have h2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  rw [deriv_Wg s one_pos, deriv_Wg s (by positivity)]
  have e1 : Wg s 1 = 1 := by simp [Wg]
  have e2 : Wg s √2 = exp (-s) := by
    rw [Wg, sq, h2]
    congr 1
    ring
  rw [e1, e2]
  linear_combination 6*s*exp (-s)*h2

/-- The pressure of the power interaction is a positive multiple of the distance of the parameter
to its largest value. -/
theorem Ppow_eq (b s u : ℝ) : Ppow b s u = √2*s*(2+√2^(-s))*(umax b s - u) := by
  have h : 2+√2^(-s) ≠ 0 := by positivity
  rw [Ppow, umax]
  field_simp

/-- The pressure vanishes exactly at the largest parameter. -/
theorem Ppow_eq_zero_iff {b s u : ℝ} (hs : 0 < s) : Ppow b s u = 0 ↔ u = umax b s := by
  have h : √2*s*(2+√2^(-s)) ≠ 0 := by positivity
  rw [Ppow_eq, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm]

/-- The pressure is nonnegative exactly for parameters up to the largest one. -/
theorem Ppow_nonneg_iff {b s u : ℝ} (hs : 0 < s) : 0 ≤ Ppow b s u ↔ u ≤ umax b s := by
  have h : 0 < √2*s*(2+√2^(-s)) := by positivity
  rw [Ppow_eq, mul_nonneg_iff_of_pos_left h, sub_nonneg]

/-- Every admissible interaction satisfies the unit condition, and its pressure is nonnegative and
at most `(5b+12)s`. -/
theorem unit_condition {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    3*(1/√2)*P = -6*deriv W 1 - 3*√2*deriv W √2 ∧ 0 ≤ P ∧ P ≤ (5*b+12)*s := by
  have h2 : 0 < √2 := by positivity
  have h3 : √2 ≤ 3/2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hb0 : 0 < b := by linarith
  have hbs : 0 < b*s := by positivity
  cases h with
  | pow u h0 h1 =>
    refine ⟨?_, (Ppow_nonneg_iff hs).2 h1, ?_⟩
    · rw [contact_pow, Ppow]
      field_simp
    · have h4 : √2^(-(b*s)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by rw [one_le_sqrt]; norm_num) (by linarith)
      have h5 : 0 ≤ u*(2+√2^(-s)) := by positivity
      calc Ppow b s u ≤ √2*s*(b*(2+1)) := by
            unfold Ppow
            gcongr
            have : b*(2+√2^(-(b*s))) ≤ b*(2+1) := by gcongr
            linarith
        _ = √2*(3*(b*s)) := by ring
        _ ≤ 3/2*(3*(b*s)) := by gcongr
        _ ≤ _ := by linarith
  | gauss =>
    refine ⟨?_, ?_, ?_⟩
    · rw [contact_gauss, Pg]
      field_simp
      ring
    · unfold Pg
      positivity
    · have h4 : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
      calc Pg s ≤ 4*(3/2)*s*(1+1) := by
            unfold Pg
            gcongr
        _ ≤ _ := by linarith

/-- At parameter zero the interaction is a single inverse power. -/
theorem Wpow_zero (b s t : ℝ) : Wpow b s 0 t = t^(-(b*s)) := by
  simp [Wpow]

/-- Every inverse power `t^(-k)` is the interaction with parameter zero and `s = k/b`. -/
theorem single_power {b : ℝ} (hb : b ≠ 0) (k : ℝ) :
    (∀ t, Wpow b (k/b) 0 t = t^(-k)) ∧ Ppow b (k/b) 0 = √2*k*(2+√2^(-k)) := by
  have e : b*(k/b) = k := by field_simp
  constructor
  · intro t
    rw [Wpow_zero, e]
  · rw [Ppow, e]
    linear_combination √2*(2+√2^(-k))*e

/-- The pressure times a second partial derivative of the volume is at most of order `s`. -/
theorem pressure_hessian_le {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/8) :
    |P*hV11 z| ≤ 9*P ∧ |P*hV12 z| ≤ 9*P ∧ |P*hV22 z| ≤ 9*P ∧ 9*P ≤ 9*(5*b+12)*s := by
  obtain ⟨-, h1, h2⟩ := unit_condition hb hs h
  obtain ⟨-, -, -, h3, h4, h5⟩ := hcpVol_C2 hz
  have key (x : ℝ) (hx : |x| ≤ 9) : |P*x| ≤ 9*P := by
    rw [abs_mul, abs_of_nonneg h1, mul_comm]
    gcongr
  exact ⟨key _ h3, key _ h4, key _ h5, by linarith⟩

end Crystal.Branch
