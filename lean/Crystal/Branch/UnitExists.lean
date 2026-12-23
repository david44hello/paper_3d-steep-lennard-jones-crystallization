-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.UnitCondition

/-! Exactly one unit of length for each pressure, and the pressure as a function of the
parameter. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The unit of length belonging to the parameter `u`. -/
def aOf (b s u : ℝ) : ℝ := (u/b)^(1/((b-1)*s))

/-- The pressure belonging to the parameter `u`. -/
def pOf (b s u : ℝ) : ℝ := Ppow b s u * aOf b s u ^ (-(b*s+3))

/-- The right-hand side of the unit condition, as a function of the unit. -/
def unitRhs (b s a : ℝ) : ℝ :=
  3*s*(b*(2+√2^(-(b*s))) - b*a^((b-1)*s)*(2+√2^(-s)))

/-! ### Both sides of the unit condition -/

/-- The right-hand side strictly decreases in the unit. -/
theorem unitRhs_strictAntiOn {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    StrictAntiOn (unitRhs b s) (Ioi 0) := by
  intro x hx y _ hxy
  have h1 : x^((b-1)*s) < y^((b-1)*s) :=
    rpow_lt_rpow (le_of_lt hx) hxy (mul_pos (by linarith) hs)
  have h2 : b*x^((b-1)*s)*(2+√2^(-s)) < b*y^((b-1)*s)*(2+√2^(-s)) := by gcongr
  unfold unitRhs
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- The right-hand side has a positive limit as the unit tends to zero. -/
theorem unitRhs_tendsto_zero {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    Tendsto (unitRhs b s) (𝓝[>] 0) (𝓝 (3*s*(b*(2+√2^(-(b*s)))))) ∧
      0 < 3*s*(b*(2+√2^(-(b*s)))) := by
  have hy : 0 < (b-1)*s := mul_pos (by linarith) hs
  refine ⟨?_, by positivity⟩
  have h1 : ContinuousAt (fun a : ℝ ↦ a^((b-1)*s)) 0 :=
    continuousAt_rpow_const _ _ (Or.inr hy.le)
  have h2 : ContinuousAt (unitRhs b s) 0 := by
    unfold unitRhs
    fun_prop
  have h3 : unitRhs b s 0 = 3*s*(b*(2+√2^(-(b*s)))) := by
    rw [unitRhs, zero_rpow hy.ne']
    ring
  rw [← h3]
  exact h2.tendsto.mono_left nhdsWithin_le_nhds

/-- The right-hand side tends to minus infinity as the unit grows. -/
theorem unitRhs_tendsto_atTop {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    Tendsto (unitRhs b s) atTop atBot := by
  have hy : 0 < (b-1)*s := mul_pos (by linarith) hs
  have h1 := (tendsto_rpow_atTop hy).const_mul_atTop
    (show 0 < 3*s*b*(2+√2^(-s)) by positivity)
  have h2 := tendsto_atBot_add_const_left atTop (3*s*(b*(2+√2^(-(b*s)))))
    (tendsto_neg_atTop_atBot.comp h1)
  refine h2.congr fun a ↦ ?_
  simp only [Function.comp, unitRhs]
  ring

/-- The left-hand side is nonnegative and nondecreasing in the unit. -/
theorem unitLhs_mono {b s p : ℝ} (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) :
    (∀ a > 0, 0 ≤ 3*(1/√2)*p*a^(b*s+3)) ∧
      MonotoneOn (fun a : ℝ ↦ 3*(1/√2)*p*a^(b*s+3)) (Ioi 0) := by
  have hbs : 0 < b*s := mul_pos (by linarith) hs
  constructor
  · intro a ha
    have := rpow_nonneg (le_of_lt ha) (b*s+3)
    positivity
  · intro x hx y _ hxy
    have h1 : x^(b*s+3) ≤ y^(b*s+3) := rpow_le_rpow (le_of_lt hx) hxy (by linarith)
    simp only
    gcongr

/-! ### The change of parameter -/

theorem aOf_pos {b s u : ℝ} (hb : 0 < b) (hu : 0 < u) : 0 < aOf b s u :=
  rpow_pos_of_pos (div_pos hu hb) _

/-- The parameter of the unit `aOf u` is `u`. -/
theorem param_aOf {b s u : ℝ} (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) :
    b*aOf b s u^((b-1)*s) = u := by
  have hy : (b-1)*s ≠ 0 := (mul_pos (by linarith) hs).ne'
  have hb0 : 0 < b := by linarith
  rw [aOf, ← rpow_mul (div_pos hu hb0).le, one_div_mul_cancel hy, rpow_one]
  field_simp

/-- The unit of the parameter `b a^((b-1)s)` is `a`. -/
theorem aOf_param {b s a : ℝ} (hb : 1 < b) (hs : 0 < s) (ha : 0 < a) :
    aOf b s (b*a^((b-1)*s)) = a := by
  have hy : (b-1)*s ≠ 0 := (mul_pos (by linarith) hs).ne'
  have hb0 : b ≠ 0 := by linarith
  rw [aOf, mul_div_cancel_left₀ _ hb0, ← rpow_mul ha.le, mul_one_div_cancel hy, rpow_one]

theorem aOf_strictMonoOn {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    StrictMonoOn (aOf b s) (Ioi 0) := by
  have hb0 : 0 < b := by linarith
  have hy : 0 < (b-1)*s := mul_pos (by linarith) hs
  intro x hx y _ hxy
  exact rpow_lt_rpow (div_pos hx hb0).le (by gcongr) (by positivity)

/-- The unit condition says that the pressure is `pOf` of the parameter of the unit. -/
theorem unit_eq_iff {b s p a : ℝ} (hb : 1 < b) (hs : 0 < s) (ha : 0 < a) :
    3*(1/√2)*p*a^(b*s+3) = unitRhs b s a ↔ pOf b s (b*a^((b-1)*s)) = p := by
  have h2 : √2 ≠ 0 := by positivity
  have h3 : 0 < a^(b*s+3) := rpow_pos_of_pos ha _
  have e1 : unitRhs b s a = 3*(1/√2)*Ppow b s (b*a^((b-1)*s)) := by
    rw [unitRhs, Ppow]
    field_simp
  rw [e1, pOf, aOf_param hb hs ha, rpow_neg ha.le, mul_inv_eq_iff_eq_mul₀ h3.ne', mul_assoc,
    mul_right_inj' (by positivity)]
  exact eq_comm

/-! ### The pressure as a function of the parameter -/

theorem pOf_umax (b s : ℝ) : pOf b s (umax b s) = 0 := by
  rw [pOf, Ppow_eq]
  ring

theorem pOf_strictAntiOn {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    StrictAntiOn (pOf b s) (Ioc 0 (umax b s)) := by
  have hb0 : 0 < b := by linarith
  have hbs : 0 < b*s := by positivity
  intro x hx y hy hxy
  have h1 : 0 ≤ Ppow b s y := (Ppow_nonneg_iff hs).2 hy.2
  have h2 : Ppow b s y < Ppow b s x := by
    rw [Ppow_eq, Ppow_eq]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h3 : aOf b s y^(-(b*s+3)) < aOf b s x^(-(b*s+3)) :=
    rpow_lt_rpow_of_neg (aOf_pos hb0 hx.1) (aOf_strictMonoOn hb hs hx.1 hy.1 hxy) (by linarith)
  have h4 : 0 < aOf b s x^(-(b*s+3)) := rpow_pos_of_pos (aOf_pos hb0 hx.1) _
  calc pOf b s y ≤ Ppow b s y*aOf b s x^(-(b*s+3)) := mul_le_mul_of_nonneg_left h3.le h1
    _ < pOf b s x := mul_lt_mul_of_pos_right h2 h4

theorem Ppow_continuous (b s : ℝ) : Continuous (Ppow b s) := by
  unfold Ppow
  fun_prop

theorem pOf_continuousOn {b s : ℝ} (hb : 0 < b) : ContinuousOn (pOf b s) (Ioi 0) := by
  refine (Ppow_continuous b s).continuousOn.mul ?_
  refine ContinuousOn.rpow_const ?_ fun u hu ↦ Or.inl (aOf_pos hb hu).ne'
  exact (continuousOn_id.div_const b).rpow_const fun u hu ↦ Or.inl (div_pos hu hb).ne'

theorem pOf_tendsto {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    Tendsto (pOf b s) (𝓝[>] 0) atTop := by
  have hb0 : 0 < b := by linarith
  have hbs : 0 < b*s := by positivity
  have hy : 0 < (b-1)*s := mul_pos (by linarith) hs
  have h1 : Tendsto (Ppow b s) (𝓝[>] 0) (𝓝 (Ppow b s 0)) :=
    ((Ppow_continuous b s).tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : 0 < Ppow b s 0 := by
    rw [Ppow_eq, sub_zero]
    have := umax_pos (s := s) hb
    positivity
  have h2 : Tendsto (aOf b s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : ContinuousAt (aOf b s) 0 := by
        unfold aOf
        exact (continuousAt_id.div_const b).rpow_const (Or.inr (by positivity))
      have h4 : aOf b s 0 = 0 := by
        rw [aOf, zero_div, zero_rpow (by positivity)]
      have h5 := h3.tendsto
      rw [h4] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using aOf_pos hb0 hu
  exact h1.pos_mul_atTop h0 ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp h2)

/-- The pressure is a continuous strictly decreasing bijection from the parameters in
`(0, umax]` onto the nonnegative reals. -/
theorem pOf_bij {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    StrictAntiOn (pOf b s) (Ioc 0 (umax b s)) ∧ ContinuousOn (pOf b s) (Ioc 0 (umax b s)) ∧
      Tendsto (pOf b s) (𝓝[>] 0) atTop ∧ pOf b s (umax b s) = 0 ∧
      BijOn (pOf b s) (Ioc 0 (umax b s)) (Ici 0) := by
  have hb0 : 0 < b := by linarith
  have hm := umax_pos (s := s) hb
  have h1 := pOf_strictAntiOn hb hs
  have h2 := pOf_continuousOn (s := s) hb0
  have h3 := pOf_tendsto hb hs
  have h2' : ContinuousOn (pOf b s) (Ioc 0 (umax b s)) := h2.mono fun x hx ↦ hx.1
  refine ⟨h1, h2', h3, pOf_umax b s, ?_, h1.injOn, ?_⟩
  · intro u hu
    exact mul_nonneg ((Ppow_nonneg_iff hs).2 hu.2) (rpow_nonneg (aOf_pos hb0 hu.1).le _)
  · intro p hp
    obtain ⟨u₀, hu₀, hu₁⟩ :=
      ((h3.eventually_ge_atTop p).and (Ioc_mem_nhdsGT hm)).exists
    obtain ⟨u, hu, hup⟩ := intermediate_value_Icc' hu₁.2
      (h2.mono fun x hx ↦ hu₁.1.trans_le hx.1) ⟨by rw [pOf_umax]; exact hp, hu₀⟩
    exact ⟨u, ⟨hu₁.1.trans_le hu.1, hu.2⟩, hup⟩

/-! ### Exactly one unit -/

/-- A positive unit solves the unit condition at the pressure `p ≥ 0` exactly when it is `aOf u`
for a parameter `u` in `(0, umax]` with `pOf u = p`, and then `u = b a^((b-1)s)`. -/
theorem unit_iff_param {b s p a : ℝ} (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) :
    (0 < a ∧ 3*(1/√2)*p*a^(b*s+3) = unitRhs b s a) ↔
      ∃ u ∈ Ioc 0 (umax b s), pOf b s u = p ∧ a = aOf b s u ∧ u = b*a^((b-1)*s) := by
  have hb0 : 0 < b := by linarith
  constructor
  · rintro ⟨ha, h⟩
    have h1 := (unit_eq_iff hb hs ha).1 h
    have hu : 0 < b*a^((b-1)*s) := by positivity
    refine ⟨b*a^((b-1)*s), ⟨hu, ?_⟩, h1, (aOf_param hb hs ha).symm, rfl⟩
    rw [← Ppow_nonneg_iff hs]
    have h2 : 0 < a^(-(b*s+3)) := rpow_pos_of_pos ha _
    rw [pOf, aOf_param hb hs ha] at h1
    rw [← h1] at hp
    exact nonneg_of_mul_nonneg_left hp h2
  · rintro ⟨u, hu, h1, h2, h3⟩
    have ha : 0 < a := by rw [h2]; exact aOf_pos hb0 hu.1
    refine ⟨ha, (unit_eq_iff hb hs ha).2 ?_⟩
    rw [← h3]
    exact h1

/-- For every nonnegative pressure exactly one positive unit solves the unit condition. -/
theorem exists_unique_unit {b s p : ℝ} (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : ∃! a : ℝ, 0 < a ∧
    3*(1/√2)*p*a^(b*s+3) = 3*s*(b*(2+√2^(-(b*s))) - b*a^((b-1)*s)*(2+√2^(-s))) := by
  obtain ⟨-, -, -, -, -, hinj, hsurj⟩ := pOf_bij hb hs
  obtain ⟨u, hu, hup⟩ := hsurj hp
  refine ⟨aOf b s u, (unit_iff_param hb hs hp).2
    ⟨u, hu, hup, rfl, (param_aOf hb hs hu.1).symm⟩, ?_⟩
  intro a ha
  obtain ⟨u', hu', hup', ha', -⟩ := (unit_iff_param hb hs hp).1 ha
  rw [ha', hinj hu' hu (hup'.trans hup.symm)]

/-- For every nonnegative pressure there is exactly one parameter, and its unit is the one of the
unit condition. -/
theorem exists_unique_param {b s p : ℝ} (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) :
    ∃! u : ℝ, u ∈ Ioc 0 (umax b s) ∧ pOf b s u = p := by
  obtain ⟨-, -, -, -, -, hinj, hsurj⟩ := pOf_bij hb hs
  obtain ⟨u, hu, hup⟩ := hsurj hp
  exact ⟨u, ⟨hu, hup⟩, fun u' h ↦ hinj h.1 hu (h.2.trans hup.symm)⟩

/-! ### A single inverse power -/

/-- For a single inverse power `t^(-k)` there is exactly one unit at every positive pressure. -/
theorem exists_unique_unit_single {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    ∃! a : ℝ, 0 < a ∧ 3*(1/√2)*p*a^(k+3) = 3*k*(2+√2^(-k)) := by
  have h2 : 0 < √2 := by positivity
  have hk3 : k+3 ≠ 0 := by linarith
  set c := √2*k*(2+√2^(-k))/p with hc
  have hc0 : 0 < c := by positivity
  have key (a : ℝ) : 3*(1/√2)*p*a^(k+3) = 3*k*(2+√2^(-k)) ↔ a^(k+3) = c := by
    rw [hc, eq_div_iff hp.ne']
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      field_simp
      linarith
  refine ⟨c^(1/(k+3)), ⟨rpow_pos_of_pos hc0 _, (key _).2 ?_⟩, ?_⟩
  · rw [← rpow_mul hc0.le, one_div_mul_cancel hk3, rpow_one]
  · rintro a ⟨ha, h⟩
    rw [← (key a).1 h, ← rpow_mul ha.le, mul_one_div_cancel hk3, rpow_one]

/-- For a single inverse power there is no unit at pressure zero. -/
theorem no_unit_single {k : ℝ} (hk : 0 < k) (a : ℝ) :
    3*(1/√2)*0*a^(k+3) ≠ 3*k*(2+√2^(-k)) := by
  have : 0 < 3*k*(2+√2^(-k)) := by positivity
  rw [mul_zero, zero_mul]
  exact this.ne

end Crystal.Branch
