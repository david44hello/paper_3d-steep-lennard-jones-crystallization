-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Numbers

/-! Leading behaviour of the pressure and of the contact length when `u` is of the order of `lam`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

theorem base_tendsto {a k : ℝ} (ha : 1 < a) (hk : 0 < k) :
    Tendsto (fun s : ℝ => a^(-(k*s))) atTop (𝓝 0) := by
  have h1 : (fun s : ℝ => a^(-(k*s))) = fun s => Real.exp (-(k*Real.log a*s)) := by
    funext s; rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  rw [h1]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos hk (Real.log_pos ha)))

section
variable {b ξ : ℝ} {u : ℝ → ℝ}

/-- The parameter `u` tends to zero. -/
theorem u_tendsto (hb : 1 < b)
    (hx : Tendsto (fun s => u s*TT^((b-1)*s)) atTop (𝓝 ξ)) : Tendsto u atTop (𝓝 0) := by
  have h := hx.mul (base_tendsto one_lt_TT (k := b-1) (by linarith))
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  rw [mul_assoc, ← Real.rpow_add TT_pos]; simp

/-- The balancing pressure is asymptotic to `2√2·b·s`. -/
theorem Pn_asymp (hb : 1 < b)
    (hx : Tendsto (fun s => u s*TT^((b-1)*s)) atTop (𝓝 ξ)) :
    Tendsto (fun s => Pn b s (u s)/(2*√2*b*s)) atTop (𝓝 1) := by
  have h1 := base_tendsto one_lt_sqrt_two (k := b) (by linarith)
  have h2 := base_tendsto one_lt_sqrt_two (k := 1) (by norm_num)
  have h3 := u_tendsto hb hx
  have h4 : Tendsto (fun s : ℝ => (b*(2+√2^(-(b*s))) - u s*(2+√2^(-(1*s))))/(2*b)) atTop
      (𝓝 ((b*(2+0) - 0*(2+0))/(2*b))) :=
    (((h1.const_add 2).const_mul b).sub (h3.mul (h2.const_add 2))).div_const _
  rw [show (b*(2+0) - 0*(2+0))/(2*b) = 1 by field_simp; ring] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have : √2 ≠ 0 := by positivity
  rw [Pn, one_mul]; field_simp

theorem exponent_tendsto (hb : 1 < b) :
    Tendsto (fun s => (b*s+3)/((b-1)*s)) atTop (𝓝 (b/(b-1))) := by
  have hb' : b-1 ≠ 0 := by linarith
  have h : Tendsto (fun s : ℝ => (b + 3*s⁻¹)/(b-1)) atTop (𝓝 ((b+3*0)/(b-1))) :=
    ((tendsto_inv_atTop_zero.const_mul 3).const_add b).div_const _
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp

/-- The power of the contact length in the pressure, with its exponential factor separated. -/
theorem aa_power {s v : ℝ} (hb : 1 < b) (hs : 0 < s) (hv : 0 < v) :
    (aa b s v)^(-(b*s)-3) =
      TT^(b*s+3)*(b/(v*TT^((b-1)*s)))^((b*s+3)/((b-1)*s)) := by
  have hb0 : 0 < b := by linarith
  have hd : (b-1)*s ≠ 0 := (mul_pos (by linarith) hs).ne'
  have hT : 0 < TT^((b-1)*s) := Real.rpow_pos_of_pos TT_pos _
  rw [aa, ← Real.rpow_mul (by positivity),
    show 1/((b-1)*s)*(-(b*s)-3) = -((b*s+3)/((b-1)*s)) by field_simp; ring,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
    show b/v = TT^((b-1)*s)*(b/(v*TT^((b-1)*s))) by field_simp,
    Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul TT_pos.le,
    show (b-1)*s*((b*s+3)/((b-1)*s)) = b*s+3 by field_simp]

/-- The physical pressure has the leading form `2√2·b·s·TT^(bs+3)·(b/ξ)^(b/(b-1))`. -/
theorem p_asymp (hb : 1 < b) (hξ : 0 < ξ) (hu : ∀ᶠ s in atTop, 0 < u s)
    (hx : Tendsto (fun s => u s*TT^((b-1)*s)) atTop (𝓝 ξ)) :
    Tendsto (fun s => pp b s (u s)/(2*√2*b*s*TT^(b*s+3))) atTop (𝓝 ((b/ξ)^(b/(b-1)))) := by
  have hb0 : 0 < b := by linarith
  have h1 : Tendsto (fun s => (b/(u s*TT^((b-1)*s)))^((b*s+3)/((b-1)*s))) atTop
      (𝓝 ((b/ξ)^(b/(b-1)))) :=
    (tendsto_const_nhds.div hx hξ.ne').rpow (exponent_tendsto hb) (Or.inl (by positivity))
  have h2 := (Pn_asymp hb hx).mul h1
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hu, eventually_gt_atTop 0] with s hus hs
  have hT : 0 < TT^(b*s+3) := Real.rpow_pos_of_pos TT_pos _
  have h3 : √2 ≠ 0 := by positivity
  rw [pp, aa_power hb hs hus]
  field_simp

/-- For `ξ = 1` the contact length is `TT⁻¹·b^(-1/((b-1)s))` up to a relative error `o(1/s)`. -/
theorem aa_asymp (hb : 1 < b) (hu : ∀ᶠ s in atTop, 0 < u s)
    (hx : Tendsto (fun s => u s*TT^((b-1)*s)) atTop (𝓝 1)) :
    Tendsto (fun s => s*(aa b s (u s)*TT*b^(1/((b-1)*s)) - 1)) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b-1 := by linarith
  set w := fun s => Real.log (u s*TT^((b-1)*s))/(b-1)
  have hw : Tendsto w atTop (𝓝 0) := by
    have := (hx.log one_ne_zero).div_const (b-1)
    simpa using this
  have hbound : Tendsto (fun s => 2*|w s|) atTop (𝓝 0) := by
    simpa using hw.abs.const_mul 2
  have hsmall : ∀ᶠ s in atTop, |w s| < 1 := by
    have := hw.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hu, eventually_ge_atTop 1, hsmall] with s hus hs hws
  have hs0 : 0 < s := by linarith
  have hT : 0 < TT^((b-1)*s) := Real.rpow_pos_of_pos TT_pos _
  have hd : (b-1)*s ≠ 0 := (mul_pos hb1 hs0).ne'
  have e1 : aa b s (u s)*TT*b^(1/((b-1)*s)) = Real.exp (w s/s) := by
    have e2 : TT = (TT^((b-1)*s))^(1/((b-1)*s)) := by
      rw [← Real.rpow_mul TT_pos.le, mul_one_div_cancel hd, Real.rpow_one]
    calc aa b s (u s)*TT*b^(1/((b-1)*s))
        = (u s/b)^(1/((b-1)*s))*(TT^((b-1)*s))^(1/((b-1)*s))*b^(1/((b-1)*s)) := by
          rw [← e2, aa]
      _ = (u s*TT^((b-1)*s))^(1/((b-1)*s)) := by
          rw [← Real.mul_rpow (by positivity) hT.le, ← Real.mul_rpow (by positivity) hb0.le]
          congr 1; field_simp
      _ = Real.exp (w s/s) := by
          rw [Real.rpow_def_of_pos (by positivity)]; congr 1; simp only [w]; field_simp
  have h1 : |w s/s| ≤ |w s| := by
    rw [abs_div, abs_of_pos hs0]; exact div_le_self (abs_nonneg _) hs
  rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  calc s*|Real.exp (w s/s) - 1| ≤ s*(2*|w s/s|) := by
        gcongr; exact Real.abs_exp_sub_one_le (h1.trans hws.le)
    _ = 2*|w s| := by rw [abs_div, abs_of_pos hs0]; field_simp

end

end Crystal.Pure
