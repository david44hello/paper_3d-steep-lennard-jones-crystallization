-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Reduction
public import Crystal.Proofs.Physical

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Signs
open ScaleTerms
variable {b s p ε : ℝ} {D : Branches} {T : PathData} {C : Charts}

theorem pressureFormula (u : AtPressure b s p D T C) :
    (T.model p).P * vCell = s * (b * (2 + (Real.sqrt 2) ^ (-(b*s))) -
      (T.model p).u * (2 + (Real.sqrt 2)^(-s))) := by
  simp only [Model.P,u.family,Bool.false_eq_true,ite_false,u.ratio,u.exponent,
    div_mul_cancel₀ _ vpos.ne']

theorem upperPressure (hb : 1 < b) (hs : 4 < s) (u : AtPressure b s p D T C) :
    (T.model p).P ≤ 3 * b * s / vCell := by
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hb' := zero_lt_one.trans hb
  have hs' := (show (0:ℝ) < 4 by norm_num).trans hs
  have bound := Real.rpow_le_one_of_one_le_of_nonpos hr.le (neg_nonpos.mpr (mul_pos hb' hs').le)
  have neg := mul_nonneg (weight_nn u)
    (show 0 ≤ 2 + Real.sqrt 2 ^ (-s) by positivity)
  apply (le_div_iff₀ vpos).mpr
  rw [pressureFormula u]
  linarith only [mul_le_mul_of_nonneg_left bound (mul_pos hs' hb').le,
    mul_nonneg hs'.le neg]

theorem largeWeight (hb : 1 < b) (hs : 4 < s) (u : AtPressure b s 0 D T C)
    (small : critical b s < 1/4) : 2*b ≤ (T.model 0).u / critical b s := by
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hb' := zero_lt_one.trans hb
  have hs' := (show (0:ℝ) < 4 by norm_num).trans hs
  have zero : (T.model 0).P = 0 :=
    (mul_eq_zero.mp u.pressure.symm).resolve_right (Real.rpow_pos_of_pos u.unit_pos _).ne'
  have h := pressureFormula u
  rw [zero,zero_mul,eq_comm] at h
  have eq := (mul_eq_zero.mp h).resolve_left hs'.ne'
  have bound := Real.rpow_le_one_of_one_le_of_nonpos hr.le (neg_nonpos.mpr hs'.le)
  have pos : 0 < Real.sqrt 2 ^ (-(b*s)) := by positivity
  apply (le_div_iff₀ (critical_pos b s)).mpr
  linarith only [eq,mul_le_mul_of_nonneg_left bound (weight_nn u),
    mul_pos hb' pos,mul_lt_mul_of_pos_left small hb',hb']

theorem smallWeight (hb : 1 < b) (hs : 4 < s)
    (u : ∀ p, 0 ≤ p → AtPressure b s p D T C) :
    ∃ p, 0 < p ∧ (T.model p).u / critical b s ≤ 1/2 := by
  have hb' := zero_lt_one.trans hb
  have hs' := (show (0:ℝ) < 4 by norm_num).trans hs
  let y := (critical b s / 2) / b
  have hy : 0 < y := div_pos (half_pos (critical_pos b s)) hb'
  have hz := mul_pos (sub_pos.mpr hb) hs'
  let a := y ^ (((b-1)*s)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hy _
  have pow : a ^ ((b-1)*s) = y := by
    unfold a
    rw [← Real.rpow_mul hy.le,inv_mul_cancel₀ hz.ne',Real.rpow_one]
  let q := 3*b*s/vCell * a ^ (-(b*s)-3)
  have hv := vpos
  have hq : 0 < q := by unfold q; positivity
  let p := q+1
  have hp : 0 < p := by unfold p; positivity
  have atp := u p hp.le
  have unit : T.unitLength p ≤ a := by
    by_contra! h
    have shrink : T.dilation b s p ≤ a ^ (-(b*s)-3) :=
      Real.rpow_le_rpow_of_nonpos ha h.le (by nlinarith only [mul_pos hb' hs'])
    have bound : p ≤ q := atp.pressure.trans_le
      (mul_le_mul (upperPressure hb hs atp) shrink
        (Real.rpow_pos_of_pos atp.unit_pos _).le (by positivity))
    exact (lt_add_one q).not_ge bound
  refine ⟨p,hp,(div_le_iff₀ (critical_pos b s)).mpr ?_⟩
  rw [atp.weight]
  have w := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow atp.unit_pos.le unit hz.le) hb'.le
  rw [pow] at w
  exact w.trans_eq (by unfold y; field_simp)

theorem gap_sign (a : AtPressure b s p D T C) (hp : 0 ≤ p)
    (e : Errors b s ε T) (tiny : ε < 1/10) :
    (2 ≤ (T.model p).u / critical b s → 0 < T.gap p) ∧
    ((T.model p).u / critical b s ≤ 1/2 → T.gap p < 0) := by
  have hi := Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) (-(b*s))
  have cost := e.gap p hp
  rw [gap_eq a,mass_eq] at cost
  have nn := div_nonneg (weight_nn a) (critical_pos b s).le
  have lower := mul_le_mul_of_nonneg_right tiny.le
    (mul_nonneg (add_nonneg zero_le_one nn) hi.le)
  obtain ⟨lo,up⟩ := abs_le.mp cost
  constructor
  · intro h
    linarith only [lo,lower,hi,mul_le_mul_of_nonneg_right h hi.le]
  · intro h
    linarith only [up,lower,hi,mul_le_mul_of_nonneg_right h hi.le]

theorem ratio_sign (hc : C.valid) (a : AtPressure b s p D T C) :
    (D.axis p < ideal ↔ (T.model p).z₂ < (T.model p).z₁) ∧
    (ideal < D.axis p ↔ (T.model p).z₁ < (T.model p).z₂) := by
  have hx := a.positive.2.1
  have h₁ := Physical.dimensions hc a.admissible a.relaxation
  have h₂ : 0 < (T.model p).z₂ := by
    have large := a.admissible.2.1
    have small : C.box / (T.model p).s < 1 := by
      rw [div_lt_iff₀ (by linarith only [large] : 0 < (T.model p).s)]
      linarith only [large,hc.2.2.2.2.2.2.2.2.2.1]
    linarith only [(abs_le.mp a.relaxation.2.2.1).1,small]
  have pos : 0 < D.axis p := div_pos (mul_pos (by norm_num) a.positive.2.2) hx
  have ti := zero_lt_one.trans gt_one
  have id : D.axis p ^ 2 * (T.model p).z₁^2 =
      4 * ((T.model p).z₂^2 - (T.model p).z₁^2 / 3) := by
    have z := h₁.2.1
    have hu := a.unit_pos
    rw [Branches.axis,a.spacings.2.2,a.spacings.2.1,div_pow,mul_pow,mul_pow,mul_pow,
      Model.layer,Real.sq_sqrt (Real.sqrt_pos.mp h₁.2.2).le]
    field_simp
    ring
  have sq : ideal^2 = 8/3 := Real.sq_sqrt (by norm_num)
  have z := pow_pos h₁.2.1 2
  rw [← sq_lt_sq₀ pos.le ti.le,← sq_lt_sq₀ ti.le pos.le,
    ← sq_lt_sq₀ h₂.le h₁.2.1.le,← sq_lt_sq₀ h₁.2.1.le h₂.le,sq]
  constructor <;> rw [← mul_lt_mul_iff_left₀ z] <;>
    constructor <;> intro h <;> linarith only [id,h]

theorem split_bounds (a : AtPressure b s p D T C) (e : Errors b s ε T)
    (hp : 0 ≤ p) (hb : 1 < b) (hs : 4 < s) (small : ε < 1/10) (ratio : ε < (b-1)/10) :
    (2*b ≤ (T.model p).u / critical b s → (T.model p).z₂ < (T.model p).z₁) ∧
    (T.gap p = 0 → (T.model p).z₁ < (T.model p).z₂) := by
  let v := (T.model p).u / critical b s
  let t := ideal ^ (-(b*s))
  have ht : 0 < t := Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) _
  have nn : 0 ≤ v := div_nonneg (weight_nn a) (critical_pos b s).le
  have hab := Exceptional.upper a.admissible a.family
  rw [a.ratio] at hab
  have base : 0 < b^2 - (T.model p).u := by nlinarith only [hb,hab]
  have coeff : 0 < 6*s*(b^2-(T.model p).u) :=
    mul_pos (by linarith only [hs]) base
  have h := e.split p hp
  rw [mass_eq,shape_eq] at h
  obtain ⟨lo,up⟩ := abs_le.mp h
  constructor
  · intro h
    have bound : ε * (1+v) < 4*(v-b) := by
      have h' : 2*b ≤ v := h
      linarith only [mul_lt_mul_of_pos_right small (by linarith : 0 < 1+v),hb,h']
    by_contra! bad
    linarith only [up,mul_lt_mul_of_pos_right bound ht,
      mul_nonneg coeff.le (sub_nonneg.mpr bad)]
  · intro hz
    have above : v-1 ≤ ε*(1+v) := (abs_le.mp (gap_at_root a e hp hz)).2
    have close : v < 2 := by
      linarith only [above,mul_lt_mul_of_pos_right small (by linarith : 0 < 1+v)]
    have bound : ε * (1+v) < 4*(b-v) := by
      linarith only [above,ratio,mul_le_mul_of_nonneg_left close.le e.nn,hb]
    by_contra! bad
    linarith only [lo,mul_lt_mul_of_pos_right bound ht,
      mul_nonpos_of_nonneg_of_nonpos coeff.le (sub_nonpos.mpr bad)]

/-- End signs, axial bracketing and the sign of the normalized derivative
are consequences of the shell estimates. -/
theorem bracket (hb : 1 < b) (hs : 4 < s) (hc : C.valid)
    (all : ∀ p, 0 ≤ p → AtPressure b s p D T C) (e : Errors b s ε T)
    (tiny : ε < 1/10) (ratio : ε < (b-1)/10) (small : critical b s < 1/4) :
    0 < T.gap 0 ∧ (∃ p, 0 < p ∧ T.gap p < 0) ∧ D.axis 0 < ideal ∧
    (∀ p, 0 < p → T.gap p = 0 → ideal < D.axis p) ∧
    (∀ p, 0 < p → 0 < T.slopeU p) := by
  have start := all 0 le_rfl
  have large := largeWeight hb hs start small
  obtain ⟨q,hq,light⟩ := smallWeight hb hs all
  refine ⟨(gap_sign start le_rfl e tiny).1 (by linarith only [large,hb]),
    ⟨q,hq,(gap_sign (all q hq.le) hq.le e tiny).2 light⟩,
    (ratio_sign hc start).1.mpr ((split_bounds start e le_rfl hb hs tiny ratio).1 large),
    fun p hp hz => (ratio_sign hc (all p hp.le)).2.mpr
      ((split_bounds (all p hp.le) e hp.le hb hs tiny ratio).2 hz),?_⟩
  intro p hp
  have lower := (abs_le.mp (e.derivative p hp)).1
  have pos : 0 < T.slopeU p / ideal ^ (-s) := by linarith only [lower,tiny]
  have hi := Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) (-s)
  simpa only [div_mul_cancel₀ _ hi.ne'] using mul_pos pos hi

end Signs

end Crystal
