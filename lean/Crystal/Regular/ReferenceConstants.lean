-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.BandLimits

/-! Constants of the interactions at reference lengths close to `1`. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Crystal.Regular
open Crystal.Branch

theorem sqrt_two_rpow_facts {b s : ℝ} (hb : 1 < b) (hs : 2 ≤ (b - 1) * s) :
    0 < √2 ^ (-s) ∧ √2 ^ (-s) ≤ 1 ∧ 0 < √2 ^ (-(b * s)) ∧ √2 ^ (-(b * s)) ≤ √2 ^ (-s) / 2 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have h1 : (1:ℝ) ≤ √2 := one_le_sqrt.2 (by norm_num)
  have hs0 : 0 < s := by
    by_contra h
    nlinarith
  refine ⟨by positivity, rpow_le_one_of_one_le_of_nonpos h1 (by linarith), by positivity, ?_⟩
  have h3 : √2 ^ (-(b * s)) = √2 ^ (-s) * √2 ^ (-((b - 1) * s)) := by
    rw [← rpow_add h2]; congr 1; ring
  have h4 : √2 ^ (-((b - 1) * s)) ≤ √2 ^ (-2:ℝ) := rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h5 : √2 ^ (-2:ℝ) = 1 / 2 := by
    rw [rpow_neg h2.le, rpow_two, sq_sqrt (by norm_num)]; norm_num
  rw [h3]
  rw [h5] at h4
  have h6 : 0 < √2 ^ (-s) := by positivity
  nlinarith

theorem umax_mul {b s u : ℝ} (h1 : u ≤ umax b s) :
    u * (2 + √2 ^ (-s)) ≤ b * (2 + √2 ^ (-(b * s))) := by
  unfold umax at h1
  rwa [le_div_iff₀ (by positivity)] at h1

/-- The attraction parameter stays below `b` by an explicit exponentially small amount. -/
theorem gap_lower {b s u : ℝ} (hb : 1 < b) (hs : 2 ≤ (b - 1) * s) (h1 : u ≤ umax b s) :
    b / 6 * √2 ^ (-s) ≤ b - u := by
  obtain ⟨a1, a2, a3, a4⟩ := sqrt_two_rpow_facts hb hs
  have h2 := umax_mul h1
  by_contra h
  push Not at h
  have h3 : (b - u) * (2 + √2 ^ (-s)) < b / 6 * √2 ^ (-s) * (2 + √2 ^ (-s)) :=
    mul_lt_mul_of_pos_right h (by linarith)
  have h4 : b / 6 * √2 ^ (-s) * (2 + √2 ^ (-s)) ≤ b / 6 * √2 ^ (-s) * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : b * √2 ^ (-(b * s)) ≤ b * (√2 ^ (-s) / 2) :=
    mul_le_mul_of_nonneg_left a4 (by linarith)
  linarith

/-- The pressure is nonnegative and at most `5 s (b - u)`. -/
theorem pressure_bounds {b s u : ℝ} (hb : 1 < b) (hs : 2 ≤ (b - 1) * s) (h1 : u ≤ umax b s) :
    0 ≤ Ppow b s u ∧ Ppow b s u ≤ 5 * s * (b - u) := by
  obtain ⟨a1, a2, a3, a4⟩ := sqrt_two_rpow_facts hb hs
  have h2 := umax_mul h1
  have h3 := gap_lower hb hs h1
  have hs0 : 0 < s := by
    by_contra h
    nlinarith
  have hbu : 0 ≤ b - u := le_trans (by positivity) h3
  have h4 : √2 ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h5 : (0:ℝ) < √2 := by positivity
  unfold Ppow
  refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
  have h6 : b * (2 + √2 ^ (-(b * s))) - u * (2 + √2 ^ (-s)) ≤ 3 * (b - u) := by
    have h7 : b * √2 ^ (-(b * s)) ≤ b * √2 ^ (-s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h8 : (b - u) * (2 + √2 ^ (-s)) ≤ (b - u) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) hbu
    linarith
  calc √2 * s * _ ≤ √2 * s * (3 * (b - u)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 1.5 * s * (3 * (b - u)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hs0.le hbu]

theorem rpow_le_exp_mul {ℓ δ x : ℝ} (h0 : 0 < ℓ) (h1 : ℓ - 1 ≤ δ) (hx : 0 ≤ x) :
    ℓ ^ x ≤ exp (δ * x) := by
  rw [exp_mul]
  exact rpow_le_rpow h0.le (by linarith [add_one_le_exp δ]) hx

theorem exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : exp t ≤ 1 + 2 * t := by
  refine (exp_bound_div_one_sub_of_interval h0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem Apow_T0_le {b s u : ℝ} (hb : 1 < b) (hs : 0 < s) (h1 : u ≤ umax b s) :
    Apow b s u T0 ≤ (1 + b) * T0 ^ (-s) := by
  have h2 : T0 ^ (-(b * s)) ≤ T0 ^ (-s) :=
    rpow_le_rpow_of_exponent_le (by linarith [T0_lower]) (by nlinarith)
  have h3 : 0 < T0 ^ (-s) := rpow_pos_of_pos T0_pos _
  have h4 := mul_le_mul_of_nonneg_right (h1.trans (umax_le hb hs)) h3.le
  unfold Apow
  linarith

/-- For steep power interactions all reference lengths `ℓ` near `1` satisfy uniform bounds. -/
theorem ref_const {b C₁ : ℝ} (hb : 1 < b) (hC : 0 ≤ C₁) :
    ∃ s₀ ≥ 1, ∀ s ≥ s₀, ∀ u ∈ Icc 0 (umax b s), ∀ ℓ : ℝ, |ℓ - 1| ≤ C₁ * Apow b s u T0 / s →
      3/4 ≤ ℓ ∧ ℓ ≤ 5/4 ∧ 1/2 ≤ ℓ ^ (-(b * s)) ∧ (b - u)/2 ≤ b - u * ℓ ^ ((b - 1) * s) ∧
      Ppow b s u ≤ 5 * s * (b - u) ∧ b/6 * √2 ^ (-s) ≤ b - u := by
  have hT := T0_pos
  have hT1 := T0_lower
  have r2 : (0:ℝ) < √2 := by positivity
  have r3 : √2 < T0 := by unfold T0; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have q0 : 0 < T0⁻¹ := inv_pos.2 hT
  have q1 : T0⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have p0 : 0 < √2 / T0 := by positivity
  have p1 : √2 / T0 < 1 := (div_lt_one hT).2 r3
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 ((((eventually_rpow_le q0 q1 (4 * (C₁ * (1 + b))) one_pos).and
    (eventually_rpow_le q0 q1 (2 * b * (C₁ * (1 + b))) one_pos)).and
    (eventually_rpow_le p0 p1 (24 * (b - 1) * (C₁ * (1 + b))) one_pos)).and
    (eventually_ge_atTop (2 / (b - 1))))
  refine ⟨max s₁ 1, le_max_right _ _, fun s hs u hu ℓ hℓ => ?_⟩
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h₁ s ((le_max_left _ _).trans hs)
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have h7 : 2 ≤ (b - 1) * s := by
    rw [div_le_iff₀ (by linarith)] at h6; linarith
  have hg := gap_lower hb h7 hu.2
  have hB := Apow_T0_le hb hs0 hu.2
  have hBp := Apow_pos (b := b) (s := s) hu.1 hT
  rw [rpow_neg hT.le, ← inv_rpow hT.le] at hB
  set Q : ℝ := T0⁻¹ ^ s with hQ
  have hQ0 : 0 < Q := rpow_pos_of_pos q0 _
  obtain ⟨m, hm⟩ : ∃ m, m = C₁ * (1 + b) * Q := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hm1 : 4 * m ≤ 1 := by rw [hm]; linarith
  have hm2 : 2 * b * m ≤ 1 := by rw [hm]; linarith
  have hm3 : 24 * (b - 1) * m ≤ √2 ^ (-s) := by
    have e1 : Q = √2 ^ (-s) * (√2 / T0) ^ s := by
      rw [hQ, div_eq_mul_inv, mul_rpow r2.le q0.le, ← mul_assoc, ← rpow_add r2]; simp
    have e2 : 0 < √2 ^ (-s) := by positivity
    calc 24 * (b - 1) * m = √2 ^ (-s) * (24 * (b - 1) * (C₁ * (1 + b)) * (√2 / T0) ^ s) := by
          rw [hm, e1]; ring
      _ ≤ √2 ^ (-s) * 1 := mul_le_mul_of_nonneg_left h5 e2.le
      _ = _ := mul_one _
  have hℓ1 : |ℓ - 1| ≤ m / s := by
    refine hℓ.trans (div_le_div_of_nonneg_right ?_ hs0.le)
    rw [hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hC
  have hℓ2 : m / s ≤ m := div_le_self hm0 hs1
  obtain ⟨l1, l2⟩ := abs_le.1 (hℓ1.trans hℓ2)
  have l3 : ℓ - 1 ≤ m / s := (le_abs_self _).trans hℓ1
  have l0 : 0 < ℓ := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_, (pressure_bounds hb h7 hu.2).2, hg⟩
  · have e1 := rpow_le_exp_mul l0 l3 (x := b * s) (by positivity)
    have e2 : m / s * (b * s) = b * m := by field_simp
    rw [e2] at e1
    have e3 := exp_le_one_add_two_mul (t := b * m) (by positivity) (by linarith)
    rw [rpow_neg l0.le, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  · have hb1 : 0 ≤ b - 1 := by linarith
    have e1 := rpow_le_exp_mul l0 l3 (x := (b - 1) * s) (by positivity)
    have e2 : m / s * ((b - 1) * s) = (b - 1) * m := by field_simp
    rw [e2] at e1
    have e3 := exp_le_one_add_two_mul (t := (b - 1) * m) (by positivity) (by nlinarith)
    have e4 : u * ℓ ^ ((b - 1) * s) ≤ u * (1 + 2 * ((b - 1) * m)) :=
      mul_le_mul_of_nonneg_left (e1.trans e3) hu.1
    have e5 : u * ((b - 1) * m) ≤ b * ((b - 1) * m) :=
      mul_le_mul_of_nonneg_right (hu.2.trans (umax_le hb hs0)) (by positivity)
    have e6 := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ b / 6 by positivity)
    nlinarith

/-- For steep Gaussian interactions the reference lengths near `1` satisfy uniform bounds. -/
theorem ref_const_gauss {C₁ : ℝ} (hC : 0 ≤ C₁) :
    ∃ s₀ ≥ 1, ∀ s ≥ s₀, ∀ ℓ : ℝ, |ℓ - 1| ≤ C₁ * Wg s T0 / s →
      3/4 ≤ ℓ ∧ ℓ ≤ 5/4 ∧ 1/2 ≤ Wg s ℓ := by
  have q1 : exp (-(5 / 3)) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  obtain ⟨s₁, h₁⟩ := eventually_atTop.1 (eventually_rpow_le (exp_pos (-(5 / 3))) q1 (5 * C₁) one_pos)
  refine ⟨max s₁ 1, le_max_right _ _, fun s hs ℓ hℓ => ?_⟩
  have h3 := h₁ s ((le_max_left _ _).trans hs)
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have h4 : Wg s T0 = exp (-(5 / 3)) ^ s := by
    unfold Wg; rw [← exp_mul, T0_sq]; congr 1; ring
  rw [h4] at hℓ
  obtain ⟨m, hm⟩ : ∃ m, m = C₁ * exp (-(5 / 3)) ^ s := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hm1 : 5 * m ≤ 1 := by rw [hm]; linarith
  rw [← hm] at hℓ
  obtain ⟨l1, l2⟩ := abs_le.1 (hℓ.trans (div_le_self hm0 hs1))
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : s * (ℓ - 1) ≤ m := by
    have := (le_abs_self _).trans hℓ
    rw [le_div_iff₀ hs0] at this
    linarith
  have e2 : s * (ℓ - 1) * (ℓ + 1) ≤ m * (ℓ + 1) := mul_le_mul_of_nonneg_right e1 (by linarith)
  have e3 : m * (ℓ + 1) ≤ m * (9 / 4) := mul_le_mul_of_nonneg_left (by linarith) hm0
  unfold Wg
  have e4 := add_one_le_exp (-s * (ℓ ^ 2 - 1))
  linarith [show s * (ℓ - 1) * (ℓ + 1) = s * (ℓ ^ 2 - 1) by ring]

end Crystal.Regular
