-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Common

/-! Elementary numerical facts on the envelopes, the balancing pressure and `umax`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (√x)^r = x^(r/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring

theorem TT_rpow (r : ℝ) : TT^r = (8/3:ℝ)^(r/2) := sqrt_rpow (by norm_num) r

theorem TT_pos : 0 < TT := Real.sqrt_pos.2 (by norm_num)

theorem one_lt_TT : 1 < TT := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem th_pos : 0 < th := Real.sqrt_pos.2 (by norm_num)

/-- The length `√3` is the length `TT` divided by the ratio `th`. -/
theorem sqrt3_rpow (s : ℝ) : √3^(-s) = th^s*TT^(-s) := by
  rw [sqrt_rpow (by norm_num), TT_rpow, th, sqrt_rpow (by norm_num),
    show (8/9:ℝ)^(s/2) = (9/8:ℝ)^(-s/2) by
      rw [neg_div, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num,
    ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

theorem TT_inv_le_th {s : ℝ} (hs : 0 ≤ s) : TT^(-s) ≤ th^s := by
  rw [Real.rpow_neg TT_pos.le, ← Real.inv_rpow TT_pos.le]
  apply Real.rpow_le_rpow (inv_nonneg.2 TT_pos.le) _ hs
  rw [TT, th, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem th_le_one {s : ℝ} (hs : 0 ≤ s) : th^s ≤ 1 :=
  Real.rpow_le_one th_pos.le (Real.sqrt_le_one.2 (by norm_num)) hs

theorem BB_pos {b s u : ℝ} (hu : 0 ≤ u) : 0 < BB b s u :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos TT_pos _)
    (mul_nonneg hu (Real.rpow_nonneg TT_pos.le _))

/-- The envelope at `√3` is smaller than the envelope at `TT` by a fixed exponential factor. -/
theorem envelope_ratio {b s u : ℝ} (hb : 1 < b) (hs : 0 ≤ s) :
    √3^(-(b*s)) + u*√3^(-s) ≤ th^s*BB b s u := by
  rw [sqrt3_rpow, sqrt3_rpow, BB]
  have h1 : th^(b*s) ≤ th^s := Real.rpow_le_rpow_of_exponent_ge th_pos
    (Real.sqrt_le_one.2 (by norm_num)) (by nlinarith)
  have h2 : 0 ≤ TT^(-(b*s)) := Real.rpow_nonneg TT_pos.le _
  nlinarith

theorem BB_le {b s u : ℝ} (hb : 1 < b) (hs : 0 ≤ s) (hub : u ≤ b) :
    BB b s u ≤ (1+b)*TT^(-s) := by
  have h1 : TT^(-(b*s)) ≤ TT^(-s) :=
    Real.rpow_le_rpow_of_exponent_le one_lt_TT.le (by nlinarith)
  have h2 : 0 ≤ TT^(-s) := Real.rpow_nonneg TT_pos.le _
  unfold BB; nlinarith

theorem BB_sq_le {b s u : ℝ} (hb : 1 < b) (hs : 0 ≤ s) (hu : 0 ≤ u) (hub : u ≤ b) :
    BB b s u^2 ≤ (1+b)*th^s*BB b s u := by
  have h1 := BB_le hb hs hub
  have h2 := TT_inv_le_th hs
  have h3 := BB_pos (b := b) (s := s) hu
  have h4 : BB b s u ≤ (1+b)*th^s := h1.trans (by gcongr)
  nlinarith

theorem TT_sq_le {s : ℝ} (hs : 0 ≤ s) : TT^(-(2*s)) ≤ 3^(-s/2) := by
  rw [TT_rpow, show -(2*s)/2 = 2*(-s/2) by ring, Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_nonpos (by norm_num) _ (by linarith)
  rw [Real.rpow_two]; norm_num

/-- A linear factor is absorbed by an exponential one. -/
theorem linear_absorbed {x s : ℝ} (hx : 1 < x) (hs : 0 ≤ s) : s*x^(-s/2) ≤ x/(x-1) := by
  have hx0 : 0 < x := by linarith
  have hlog : (x-1)/x ≤ Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos hx0
    calc (x-1)/x = 1 - x⁻¹ := by field_simp
      _ ≤ _ := this
  set y := s*Real.log x/2
  have hy : 0 ≤ y := by have := Real.log_nonneg hx.le; positivity
  have h1 : 2*y ≤ Real.exp y := by
    have := Real.quadratic_le_exp_of_nonneg hy
    nlinarith [sq_nonneg (y-1)]
  have h2 : x^(-s/2) = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; simp only [y]; ring
  have h3 : 2*y*Real.exp (-y) ≤ 1 := by
    calc 2*y*Real.exp (-y) ≤ Real.exp y*Real.exp (-y) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 ≤ s*Real.exp (-y) := by positivity
  rw [h2, le_div_iff₀ (by linarith)]
  have h5 : s*Real.exp (-y)*((x-1)/x) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlog h4).trans (le_trans (le_of_eq (by simp only [y]; ring)) h3)
  rw [mul_div_assoc', div_le_one hx0] at h5
  exact h5

theorem s_two {s : ℝ} (hs : 0 ≤ s) : s*2^(-s/2) ≤ 3 :=
  (linear_absorbed (by norm_num) hs).trans (by norm_num)

theorem s_sqrt_two {s : ℝ} (hs : 0 ≤ s) : s*√2^(-s) ≤ 3 := by
  rw [sqrt_rpow (by norm_num)]; exact s_two hs

theorem s_TT {s : ℝ} (hs : 0 ≤ s) : s*TT^(-s) ≤ 3 := by
  rw [TT_rpow]; exact (linear_absorbed (by norm_num) hs).trans (by norm_num)

theorem s_th {s : ℝ} (hs : 0 ≤ s) : s*th^s ≤ 17 := by
  have h : th^s = (9/8:ℝ)^(-s/2) := by
    rw [th, sqrt_rpow (by norm_num), neg_div, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num)]
    norm_num
  rw [h]; exact (linear_absorbed (by norm_num) hs).trans (by norm_num)

theorem one_lt_sqrt_two : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem sqrt_two_rpow_pos (r : ℝ) : 0 < √2^r := Real.rpow_pos_of_pos (by positivity) _

theorem sqrt_two_rpow_le_one {r : ℝ} (hr : r ≤ 0) : √2^r ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_lt_sqrt_two.le hr

theorem umax_lt {b s : ℝ} (hb : 1 < b) (hs : 0 < s) : umax b s < b := by
  have h1 : √2^(-(b*s)) < √2^(-s) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_sqrt_two (by nlinarith)
  have h2 := sqrt_two_rpow_pos (-s)
  rw [umax, div_lt_iff₀ (by linarith)]
  nlinarith

theorem umax_ge {b s : ℝ} (hb : 1 < b) (hs : 0 ≤ s) : 2*b/3 ≤ umax b s := by
  have h1 := sqrt_two_rpow_pos (-(b*s))
  have h2 := sqrt_two_rpow_pos (-s)
  have h3 : √2^(-s) ≤ 1 := sqrt_two_rpow_le_one (by linarith)
  rw [umax, div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

theorem umax_pos {b s : ℝ} (hb : 1 < b) (hs : 0 ≤ s) : 0 < umax b s :=
  lt_of_lt_of_le (by linarith) (umax_ge hb hs)

theorem Pn_nonneg {b s u : ℝ} (hs : 0 ≤ s) (hu : u ≤ umax b s) : 0 ≤ Pn b s u := by
  have h2 := sqrt_two_rpow_pos (-s)
  rw [umax, le_div_iff₀ (by linarith)] at hu
  exact mul_nonneg (by positivity) (by linarith)

theorem Pn_umax (b s : ℝ) : Pn b s (umax b s) = 0 := by
  have h2 := sqrt_two_rpow_pos (-s)
  have h3 : 2 + √2^(-s) ≠ 0 := by linarith
  rw [Pn, umax, div_mul_cancel₀ _ h3, sub_self, mul_zero]

theorem Pn_le {b s u : ℝ} (hb : 1 < b) (hs : 0 ≤ s) (hu : 0 ≤ u) : Pn b s u ≤ 3*√2*(b*s) := by
  have h1 : √2^(-(b*s)) ≤ 1 := sqrt_two_rpow_le_one (by nlinarith)
  have h2 := sqrt_two_rpow_pos (-s)
  have h3 : b*(2+√2^(-(b*s))) - u*(2+√2^(-s)) ≤ 3*b := by nlinarith
  calc Pn b s u ≤ √2*s*(3*b) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem abs_dP_le {s : ℝ} (hs : 0 ≤ s) : |dP s| ≤ 3*√2*s := by
  have h1 := sqrt_two_rpow_pos (-s)
  have h2 : √2^(-s) ≤ 1 := sqrt_two_rpow_le_one (by linarith)
  rw [dP, abs_neg, abs_of_nonneg (by positivity)]
  calc √2*s*(2+√2^(-s)) ≤ √2*s*3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem curvature_gap {b s u : ℝ} (hb : 1 < b) (hs : 0 < s) (hu : u ≤ umax b s) :
    b^2 - b ≤ b^2 - u ∧ 0 < b^2 - b :=
  ⟨by linarith [umax_lt hb hs], by nlinarith⟩

theorem two_lam_le {b s : ℝ} (hb : 1 < b) (hs : 0 ≤ s)
    (h : Real.log 3 ≤ (b-1)*s*Real.log TT) : 2*lam b s ≤ umax b s := by
  have h1 : lam b s ≤ 1/3 := by
    rw [lam, Real.rpow_def_of_pos TT_pos,
      show (1/3:ℝ) = Real.exp (-Real.log 3) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := umax_ge hb hs
  linarith

/-- All numerical facts in one statement. -/
theorem numbers {b s : ℝ} (hb : 1 < b) (hs : 3 ≤ s) :
    (∀ u, √3^(-(b*s)) + u*√3^(-s) ≤ th^s*BB b s u) ∧
    (∀ u, 0 ≤ u → u ≤ b → BB b s u ≤ (1+b)*TT^(-s) ∧ BB b s u^2 ≤ (1+b)*th^s*BB b s u) ∧
    TT^(-(2*s)) ≤ 3^(-s/2) ∧ s*2^(-s/2) ≤ 3 ∧ s*TT^(-s) ≤ 3 ∧ s*th^s ≤ 17 ∧
    2*b/3 ≤ umax b s ∧ umax b s < b ∧
    (∀ u ∈ Icc 0 (umax b s), 0 ≤ Pn b s u ∧ Pn b s u ≤ 3*√2*(b*s) ∧ |dP s| ≤ 3*√2*s ∧
      b^2 - b ≤ b^2 - u ∧ 0 < b^2 - b) ∧
    (Real.log 3 ≤ (b-1)*s*Real.log TT → 2*lam b s ≤ umax b s) := by
  have h0 : 0 ≤ s := by linarith
  have h0' : 0 < s := by linarith
  exact ⟨fun u => envelope_ratio hb h0,
    fun u hu hub => ⟨BB_le hb h0 hub, BB_sq_le hb h0 hu hub⟩, TT_sq_le h0, s_two h0, s_TT h0,
    s_th h0, umax_ge hb h0, umax_lt hb h0',
    fun u hu => ⟨Pn_nonneg h0 hu.2, Pn_le hb h0 hu.1, abs_dP_le h0, curvature_gap hb h0' hu.2⟩,
    two_lam_le hb h0⟩

end Crystal.Pure
