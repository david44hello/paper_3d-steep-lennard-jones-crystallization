-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Defs

/-! Ratios of the envelope at the distances `√(8/3)` and `√6`, in and off the critical band. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Regular
open Crystal.Branch

theorem T0_pos : 0 < T0 := by unfold T0; positivity

theorem T0_sq : T0 ^ 2 = 8 / 3 := by unfold T0; exact sq_sqrt (by norm_num)

theorem T0_lower : 1.6325 < T0 := by unfold T0; exact lt_sqrt_of_sq_lt (by norm_num)

theorem T0_upper : T0 < 1.6331 := by
  unfold T0; rw [sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_six_eq : √6 = T0 * (3 / 2) := by
  unfold T0
  rw [show (6:ℝ) = 8 / 3 * (3 / 2) ^ 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

theorem log_sqrt_six : log √6 = log T0 - log (2 / 3) := by
  rw [sqrt_six_eq, log_mul T0_pos.ne' (by norm_num), show (3:ℝ) / 2 = (2 / 3)⁻¹ by norm_num, log_inv]
  ring

theorem log_two_thirds_lower : -(1 / 2) ≤ log (2 / 3) := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 3 / 2 by norm_num)
  rw [show (2:ℝ) / 3 = (3 / 2)⁻¹ by norm_num, log_inv]
  linarith

theorem log_two_thirds_neg : log (2 / 3) < 0 := log_neg (by norm_num) (by norm_num)

/-- The largest admissible ratio is at most `b`. -/
theorem umax_le {b s : ℝ} (hb : 1 < b) (hs : 0 < s) : umax b s ≤ b := by
  unfold umax
  have h2 : (1:ℝ) ≤ √2 := one_le_sqrt.2 (by norm_num)
  have h3 : √2 ^ (-(b * s)) ≤ √2 ^ (-s) := rpow_le_rpow_of_exponent_le h2 (by nlinarith)
  have h4 : 0 < √2 ^ (-s) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem Apow_pos {b s u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) : 0 < Apow b s u r := by
  unfold Apow; positivity

theorem two_thirds_mul (x : ℝ) : √6 ^ (-x) = (2 / 3) ^ x * T0 ^ (-x) := by
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by norm_num), rpow_def_of_pos T0_pos,
    ← exp_add, log_sqrt_six]
  congr 1; ring

/-- In the critical band `-W(√6)` agrees with the envelope at `√6` up to an exponentially small
relative error. -/
theorem band_value {b s u : ℝ} (h1 : T0 ^ (-((b - 1) * s)) / 2 ≤ u) :
    |-Wpow b s u √6 - Apow b s u √6| ≤ 4 * (2 / 3) ^ ((b - 1) * s) * Apow b s u √6 := by
  have h6 : (0:ℝ) < √6 := by positivity
  have h2 : -Wpow b s u √6 - Apow b s u √6 = -(2 * √6 ^ (-(b * s))) := by
    unfold Wpow Apow; ring
  have h3 : √6 ^ (-(b * s)) = (2 / 3) ^ ((b - 1) * s) * T0 ^ (-((b - 1) * s)) * √6 ^ (-s) := by
    rw [← two_thirds_mul, ← rpow_add h6]; congr 1; ring
  have h4 : 0 < √6 ^ (-(b * s)) := by positivity
  have h5 : 0 < √6 ^ (-s) := by positivity
  have h7 : (0:ℝ) < (2 / 3) ^ ((b - 1) * s) := by positivity
  rw [h2, abs_neg, abs_of_pos (by linarith)]
  unfold Apow
  have h8 : T0 ^ (-((b - 1) * s)) / 2 * √6 ^ (-s) ≤ u * √6 ^ (-s) :=
    mul_le_mul_of_nonneg_right h1 h5.le
  have h9 := mul_le_mul_of_nonneg_left h8 h7.le
  have h10 := mul_pos h7 h4
  nlinarith

/-- In the critical band the squared envelope near `√(8/3)` is controlled by the envelope at
`√6`. -/
theorem band_sq {b s u ρ : ℝ} (hb : 1 < b) (hs : 0 < s) (hρ : 0 < ρ) (hT : ρ ≤ T0)
    (h1 : T0 ^ (-((b - 1) * s)) / 2 ≤ u) (h2 : u ≤ 2 * T0 ^ (-((b - 1) * s))) :
    Apow b s u ρ ^ 2 ≤ 18 * (T0 ^ (b - 1) * √6 / ρ ^ (2 * b)) ^ s * Apow b s u √6 := by
  have hT0 := T0_pos
  have h6 : (0:ℝ) < √6 := by positivity
  have h3 : T0 ^ (-((b - 1) * s)) ≤ ρ ^ (-((b - 1) * s)) :=
    rpow_le_rpow_of_nonpos hρ hT (by nlinarith)
  have h4 : ρ ^ (-((b - 1) * s)) * ρ ^ (-s) = ρ ^ (-(b * s)) := by
    rw [← rpow_add hρ]; congr 1; ring
  have h5 : 0 < ρ ^ (-s) := by positivity
  have h7 : 0 < ρ ^ (-(b * s)) := by positivity
  have hl : 0 < T0 ^ (-((b - 1) * s)) := by positivity
  have h8 : Apow b s u ρ ≤ 3 * ρ ^ (-(b * s)) := by
    unfold Apow
    nlinarith [mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 two_pos.le)) h5.le]
  have h9 : (T0 ^ (b - 1) * √6 / ρ ^ (2 * b)) ^ s * (T0 ^ (-((b - 1) * s)) * √6 ^ (-s))
      = (ρ ^ (-(b * s))) ^ 2 := by
    rw [div_rpow (by positivity) (by positivity), mul_rpow (by positivity) h6.le,
      ← rpow_mul hT0.le, ← rpow_mul hρ.le, rpow_neg hT0.le, rpow_neg h6.le, rpow_neg hρ.le,
      show 2 * b * s = b * s + b * s by ring, rpow_add hρ]
    have e1 : T0 ^ ((b - 1) * s) ≠ 0 := by positivity
    have e2 : √6 ^ s ≠ 0 := by positivity
    have e3 : ρ ^ (b * s) ≠ 0 := by positivity
    field_simp
  have hb0 : 0 < (T0 ^ (b - 1) * √6 / ρ ^ (2 * b)) ^ s := by positivity
  have h10 : T0 ^ (-((b - 1) * s)) / 2 * √6 ^ (-s) ≤ Apow b s u √6 := by
    unfold Apow
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ √6 ^ (-s) by positivity)
    have h11 : 0 < √6 ^ (-(b * s)) := by positivity
    linarith
  have h12 : Apow b s u ρ ^ 2 ≤ (3 * ρ ^ (-(b * s))) ^ 2 :=
    pow_le_pow_left₀ (Apow_pos (by linarith) hρ).le h8 2
  calc Apow b s u ρ ^ 2 ≤ 9 * (ρ ^ (-(b * s))) ^ 2 := by linarith
    _ = 18 * (T0 ^ (b - 1) * √6 / ρ ^ (2 * b)) ^ s
        * (T0 ^ (-((b - 1) * s)) / 2 * √6 ^ (-s)) := by rw [← h9]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)

/-- The base of the exponential bound at `√(8/3)` is less than `1`. -/
theorem band_base_lt_one {b : ℝ} (hb : 1 < b) : √6 / T0 ^ (b + 1) < 1 := by
  have hT0 := T0_pos
  have h1 : T0 ^ (2:ℝ) ≤ T0 ^ (b + 1) :=
    rpow_le_rpow_of_exponent_le (by linarith [T0_lower]) (by linarith)
  rw [rpow_two, T0_sq] at h1
  rw [div_lt_one (by positivity)]
  have h2 : √6 < 2.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- In the critical band the square of the envelope at `√(8/3)` is exponentially small against the
envelope at `√6`. -/
theorem band_sq_center {b s u : ℝ} (hb : 1 < b) (hs : 0 < s)
    (h1 : T0 ^ (-((b - 1) * s)) / 2 ≤ u) (h2 : u ≤ 2 * T0 ^ (-((b - 1) * s))) :
    Apow b s u T0 ^ 2 ≤ 18 * (√6 / T0 ^ (b + 1)) ^ s * Apow b s u √6 := by
  have hT0 := T0_pos
  have h := band_sq hb hs hT0 le_rfl h1 h2
  have h3 : T0 ^ (b - 1) * √6 / T0 ^ (2 * b) = √6 / T0 ^ (b + 1) := by
    rw [show 2 * b = (b - 1) + (b + 1) by ring, rpow_add hT0]
    field_simp
  rwa [h3] at h

theorem sqrt_six_le_sq {ρ : ℝ} (h6 : 6 ≤ ρ ^ 4) : √6 ≤ ρ ^ 2 := by
  rw [sqrt_le_left (by positivity)]; linarith [show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring]

/-- The bound in the critical band for all distances `ρ` with `ρ⁴ ≥ 6`. -/
theorem band_sq_near {b s u ρ : ℝ} (hb : 1 < b) (hs : 0 < s) (hρ : 0 < ρ) (hT : ρ ≤ T0)
    (h6 : 6 ≤ ρ ^ 4) (h1 : T0 ^ (-((b - 1) * s)) / 2 ≤ u) (h2 : u ≤ 2 * T0 ^ (-((b - 1) * s))) :
    Apow b s u ρ ^ 2 ≤ 18 * (2 / 3) ^ ((b - 1) * s) * Apow b s u √6 := by
  have hT0 := T0_pos
  have h60 : (0:ℝ) < √6 := by positivity
  have hu : 0 ≤ u := by
    have : 0 < T0 ^ (-((b - 1) * s)) := by positivity
    linarith
  refine (band_sq hb hs hρ hT h1 h2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Apow_pos hu h60).le
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [rpow_mul (show (0:ℝ) ≤ 2 / 3 by norm_num)]
  refine rpow_le_rpow (by positivity) ?_ hs.le
  have h3 : √6 ^ b ≤ ρ ^ (2 * b) := by
    rw [rpow_mul hρ.le, rpow_two]
    exact rpow_le_rpow h60.le (sqrt_six_le_sq h6) (by linarith)
  have h4 : (2 / 3 : ℝ) ^ (b - 1) * √6 ^ b = T0 ^ (b - 1) * √6 := by
    have e1 : √6 ^ b = √6 ^ (b - 1) * √6 := by
      rw [← rpow_add_one h60.ne']; congr 1; ring
    rw [e1, ← mul_assoc, ← mul_rpow (by norm_num) h60.le, sqrt_six_eq]
    congr 2; ring
  rw [div_le_iff₀ (by positivity), ← h4]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For every admissible interaction the envelope at `√6` and the squared envelope near `√(8/3)`
are exponentially small against the envelope at `√(8/3)`. -/
theorem all_sq {b s P ρ : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P)
    (hρ : 0 < ρ) (h6 : 6 ≤ ρ ^ 4) :
    A √6 ≤ (2 / 3) ^ s * A T0 ∧ A ρ ^ 2 ≤ 2 * b * (2 / 3) ^ s * A T0 := by
  have hT0 := T0_pos
  have h60 : (0:ℝ) < √6 := by positivity
  have hq : √6 ≤ ρ ^ 2 := sqrt_six_le_sq h6
  have h23 : (0:ℝ) < (2 / 3) ^ s := by positivity
  cases h with
  | pow u h0 h1 =>
    have hub : u ≤ b := h1.trans (umax_le hb hs)
    have hbs : (2 / 3 : ℝ) ^ (b * s) ≤ (2 / 3) ^ s :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by nlinarith)
    have hTb : 0 < T0 ^ (-(b * s)) := by positivity
    have hTs : 0 < T0 ^ (-s) := by positivity
    have e1 : √6 ^ (-(b * s)) ≤ (2 / 3) ^ s * T0 ^ (-(b * s)) := by
      rw [two_thirds_mul]; exact mul_le_mul_of_nonneg_right hbs hTb.le
    have sqle : ∀ x : ℝ, 0 ≤ x → (ρ ^ (-x)) ^ 2 ≤ √6 ^ (-x) := by
      intro x hx
      rw [← rpow_natCast, ← rpow_mul hρ.le, show -x * ((2:ℕ):ℝ) = ((2:ℕ):ℝ) * -x by ring,
        rpow_mul hρ.le, rpow_natCast]
      exact rpow_le_rpow_of_nonpos h60 hq (by linarith)
    constructor
    · unfold Apow
      rw [two_thirds_mul s]
      nlinarith
    · unfold Apow
      have e2 := (sqle (b * s) (by nlinarith)).trans e1
      have e3 := sqle s hs.le
      rw [two_thirds_mul s] at e3
      have e4 : (ρ ^ (-(b * s)) + u * ρ ^ (-s)) ^ 2
          ≤ 2 * (ρ ^ (-(b * s))) ^ 2 + 2 * u ^ 2 * (ρ ^ (-s)) ^ 2 := by
        nlinarith [sq_nonneg (ρ ^ (-(b * s)) - u * ρ ^ (-s))]
      have e5 : u ^ 2 * (ρ ^ (-s)) ^ 2 ≤ u * b * ((2 / 3) ^ s * T0 ^ (-s)) :=
        mul_le_mul (by nlinarith) e3 (by positivity) (by positivity)
      have e6 : (2 / 3) ^ s * T0 ^ (-(b * s)) ≤ b * ((2 / 3) ^ s * T0 ^ (-(b * s))) :=
        le_mul_of_one_le_left (by positivity) hb.le
      calc _ ≤ _ := e4
        _ ≤ 2 * (b * ((2 / 3) ^ s * T0 ^ (-(b * s)))) + 2 * (u * b * ((2 / 3) ^ s * T0 ^ (-s))) := by
            linarith
        _ = _ := by ring
  | gauss =>
    have hlog := log_two_thirds_lower
    have e0 : (2 / 3 : ℝ) ^ s = exp (log (2 / 3) * s) := rpow_def_of_pos (by norm_num) _
    have e1 : (√6) ^ 2 = 6 := sq_sqrt (by norm_num)
    have h245 : (2.4:ℝ) < √6 := lt_sqrt_of_sq_lt (by norm_num)
    constructor
    · unfold Wg
      rw [e0, ← exp_add, e1, T0_sq]
      apply exp_le_exp.2
      nlinarith
    · unfold Wg
      rw [e0, T0_sq]
      have e2 : exp (-s * (ρ ^ 2 - 1)) ^ 2 ≤ exp (log (2 / 3) * s) * exp (-s * (8 / 3 - 1)) := by
        rw [← exp_nat_mul, ← exp_add]
        apply exp_le_exp.2
        push_cast
        nlinarith
      have e3 : 0 < exp (log (2 / 3) * s) * exp (-s * (8 / 3 - 1)) := by positivity
      nlinarith

/-- Distances slightly below `√(8/3)` satisfy the hypotheses of the bounds above. -/
theorem near_center {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) :
    0 < T0 - ε ∧ T0 - ε ≤ T0 ∧ 6 ≤ (T0 - ε) ^ 4 := by
  have h2 := T0_lower
  have h3 : (1.57:ℝ) ≤ T0 - ε := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  calc (6:ℝ) ≤ 1.57 ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3 4

end Crystal.Regular
