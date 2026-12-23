-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Coercive
public import Crystal.Regular.SiteTail
public import Crystal.Regular.BandLimits

/-! The slope of the interaction at the contact distance is balanced by the pressure and by the
slope at the second shell, and the second shell is negligible for steep interactions. -/

@[expose] public section
noncomputable section
open Real Filter Topology Set
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular

/-- The pressure is chosen so that the unit crystal is stationary. -/
theorem slope_balance {b s P : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) :
    deriv W 1 = -(√2*P/4) - √2*deriv W √2/2 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have hs : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  cases h with
  | pow u hu0 hu1 =>
    have e1 : √2 * √2^(-(b*s)-1) = √2^(-(b*s)) := by
      rw [mul_comm, ← rpow_add_one h2.ne']; congr 1; ring
    have e2 : √2 * √2^(-s-1) = √2^(-s) := by
      rw [mul_comm, ← rpow_add_one h2.ne']; congr 1; ring
    rw [deriv_Wpow one_pos, deriv_Wpow h2, one_rpow, one_rpow]
    have e3 : √2*(-(b*s)*√2^(-(b*s)-1) + u*s*√2^(-s-1)) = -(b*s)*√2^(-(b*s)) + u*s*√2^(-s) := by
      rw [← e1, ← e2]; ring
    have e4 : √2*Ppow b s u = 2*s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s))) := by
      unfold Ppow
      calc √2*(√2*s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s))))
          = (√2*√2)*(s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s)))) := by ring
        _ = _ := by rw [hs]; ring
    rw [e3, e4]; ring
  | gauss =>
    rw [deriv_Wg, deriv_Wg]
    have e1 : Wg s 1 = 1 := by unfold Wg; norm_num
    have e2 : Wg s √2 = exp (-s) := by
      unfold Wg; rw [sq_sqrt (by norm_num)]; congr 1; ring
    have e3 : √2*Pg s = 8*s*(1+exp (-s)) := by
      unfold Pg
      calc √2*(4*√2*s*(1+exp (-s))) = (√2*√2)*(4*s*(1+exp (-s))) := by ring
        _ = _ := by rw [hs]; ring
    have e4 : √2*(-2*s*√2*exp (-s)) = -4*s*exp (-s) := by
      calc √2*(-2*s*√2*exp (-s)) = (√2*√2)*(-2*s*exp (-s)) := by ring
        _ = _ := by rw [hs]; ring
    rw [e1, e2, e3, e4]; ring

/-- The pressure is nonnegative. -/
theorem adm_pressure_nonneg {b s P : ℝ} {W A : ℝ → ℝ} (hs : 0 ≤ s) (h : Adm b s W A P) : 0 ≤ P := by
  cases h with
  | pow u hu0 hu1 =>
    have h1 := umax_mul hu1
    unfold Ppow
    exact mul_nonneg (by positivity) (by linarith)
  | gauss => unfold Pg; positivity

/-- For steep interactions the slope at the second shell and all values beyond `1.3` are small. -/
theorem second_shell_small {b : ℝ} (hb : 1 < b) {ω : ℝ} (hω : 0 < ω) :
    ∃ s₀ ≥ (4:ℝ), ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      |deriv W √2| ≤ ω ∧ ∀ t ≥ (1.3:ℝ), |W t| ≤ ω := by
  have h2 : (0:ℝ) < √2 := by positivity
  have hs : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  have h13 : (1.3:ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have q0 : (0:ℝ) < 1.3⁻¹ := by norm_num
  have q1 : (1.3:ℝ)⁻¹ < 1 := by norm_num
  have p0 : (0:ℝ) < exp (-(0.69)) := exp_pos _
  have p1 : exp (-(0.69:ℝ)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 (((eventually_pow_mul_rpow_le q0 q1 1 (2*b) hω).and
    (eventually_rpow_le q0 q1 (1+b) hω)).and ((eventually_pow_mul_rpow_le p0 p1 1 4 hω).and
    (eventually_rpow_le p0 p1 1 hω)))
  refine ⟨max s₁ 4, le_max_right _ _, fun s hs' W A P h => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h₁ s ((le_max_left _ _).trans hs')
  have hs4 : 4 ≤ s := (le_max_right _ _).trans hs'
  have hs0 : 0 < s := by linarith
  have hA : ∀ t ≥ (1.3:ℝ), |W t| ≤ A 1.3 := by
    intro t ht
    refine (abs_le_decay hb hs4 h (by norm_num) ht).trans ?_
    have h7 := env_nonneg h (r := 1.3) (by norm_num)
    have h8 : (1.3/t)^4 ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by linarith)]; exact ht
    nlinarith
  cases h with
  | pow u hu0 hu1 =>
    have hub : u ≤ b := hu1.trans (umax_le hb hs0)
    have e0 : (1.3:ℝ)⁻¹^s = 1.3^(-s) := by
      rw [inv_rpow (by norm_num), rpow_neg (by norm_num)]
    rw [e0] at h3 h4
    have e1 : (1.3:ℝ)^(-(b*s)) ≤ 1.3^(-s) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have e2 : √2^(-s) ≤ 1.3^(-s) := rpow_le_rpow_of_nonpos (by norm_num) h13.le (by linarith)
    have e3 : √2^(-(b*s)) ≤ √2^(-s) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have e4 : 0 < √2^(-(b*s)) := by positivity
    have e5 : 0 < √2^(-s) := by positivity
    have e6 : (0:ℝ) < 1.3^(-s) := by positivity
    constructor
    · rw [deriv_Wpow h2]
      have f1 : √2^(-(b*s)-1) ≤ √2^(-(b*s)) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have f2 : √2^(-s-1) ≤ √2^(-s) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have f3 : 0 < √2^(-(b*s)-1) := by positivity
      have f4 : 0 < √2^(-s-1) := by positivity
      have g1 : b*s*√2^(-(b*s)-1) ≤ b*s*1.3^(-s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have g2 : u*s*√2^(-s-1) ≤ b*s*1.3^(-s) := by
        refine mul_le_mul (by nlinarith) (by linarith) f4.le (by positivity)
      have g3 : 0 ≤ b*s*√2^(-(b*s)-1) := by positivity
      have g4 : 0 ≤ u*s*√2^(-s-1) := by positivity
      have g5 : 2*b*(s^1*1.3^(-s)) = 2*(b*s*1.3^(-s)) := by ring
      rw [g5] at h3
      rw [abs_le]; constructor <;> linarith
    · intro t ht
      refine (hA t ht).trans (le_trans ?_ h4)
      unfold Apow
      nlinarith
  | gauss =>
    have e1 : exp (-(0.69:ℝ))^s = Wg s 1.3 := by
      unfold Wg; rw [← exp_mul]; congr 1; ring
    have e2 : Wg s √2 ≤ Wg s 1.3 := by
      unfold Wg
      refine exp_le_exp.2 ?_
      rw [sq_sqrt (by norm_num)]; nlinarith
    rw [e1] at h5 h6
    have e3 : 0 < Wg s √2 := exp_pos _
    constructor
    · rw [deriv_Wg]
      have e4 : √2 ≤ 2 := by nlinarith
      have e5 : 2*s*√2*Wg s √2 ≤ 4*s*Wg s 1.3 :=
        mul_le_mul (by nlinarith) e2 e3.le (by positivity)
      have e6 : -2*s*√2*Wg s √2 = -(2*s*√2*Wg s √2) := by ring
      rw [e6, abs_neg, abs_of_nonneg (by positivity)]
      rw [pow_one] at h5
      linarith
    · intro t ht
      exact (hA t ht).trans (by linarith)

end Crystal.Patch
