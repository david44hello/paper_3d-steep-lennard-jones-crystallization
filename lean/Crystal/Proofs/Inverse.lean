-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Signs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Differentiation

variable {C : Charts} {b s p : ℝ} {T : PathData} {D : Branches}

theorem smooth (a : AtPressure b s p D T C) (h : DifferentiableAt ℝ T.unitLength p) :
    DifferentiableAt ℝ (T.scale b s) p :=
  (h.hasDerivAt.rpow_const (p := b*s) (Or.inl a.unit_pos.ne')).differentiableAt

theorem powerRule (a : AtPressure b s p D T C) (h : DifferentiableAt ℝ T.unitLength p)
    (k : ℝ) : HasDerivAt (fun q => (T.unitLength q)^k)
      ((deriv T.unitLength p / T.unitLength p) * k * (T.unitLength p)^k) p := by
  have hx := a.unit_pos
  have df := h.hasDerivAt.rpow_const (p := k) (Or.inl hx.ne')
  rw [Real.rpow_sub hx,Real.rpow_one] at df
  convert df using 1
  ring

theorem den_pos (hb : 1 < b) (hs : 4 < s) (a : AtPressure b s p D T C) :
    0 < T.denom b s p := by
  have b₀ := zero_lt_one.trans hb
  have s₀ : 0 < s := by linarith
  have v := ScaleTerms.vpos
  have hp := Reduction.monotonePressure a.admissible
  have w := ScaleTerms.weight_nn a
  have z := sub_pos.mpr hb
  unfold PathData.denom
  positivity

/-- Differentiate the normalization equations, keeping the common scale
variable. No inverse derivative is assumed. -/
theorem inverse (hb : 1 < b) (hs : 4 < s) (hp : 0 < p)
    (all : ∀ q, 0 ≤ q → AtPressure b s q D T C)
    (h : DifferentiableAt ℝ T.unitLength p) :
    0 < T.denom b s p ∧
    HasDerivAt (fun q => (T.model q).u) (-1/(T.dilation b s p * T.denom b s p)) p := by
  have a := all p hp.le
  have hu := a.unit_pos
  have hd := den_pos hb hs a
  have v := ScaleTerms.vpos
  have b₀ := zero_lt_one.trans hb
  have s₀ : 0 < s := by linarith
  have m := sub_pos.mpr hb
  have wu : 0 < (T.model p).u := by rw [a.weight]; positivity
  have hdi : 0 < T.dilation b s p := Real.rpow_pos_of_pos hu _
  let z := deriv T.unitLength p / T.unitLength p
  let u' := z * ((b-1)*s) * (T.model p).u
  have du : HasDerivAt (fun q => (T.model q).u) u' p := by
    have h₁ := (powerRule a h ((b-1)*s)).const_mul b
    have eq : u' = b * (z*((b-1)*s)*T.unitLength p ^ ((b-1)*s)) := by
      unfold u'
      rw [a.weight]
      ring
    rw [eq]
    apply h₁.congr_of_eventuallyEq
    exact (lt_mem_nhds hp).mono fun q hq => (all q (le_of_lt hq)).weight
  have dd : HasDerivAt (T.dilation b s) (z * (-(b*s)-3) * T.dilation b s p) p :=
    powerRule a h (-(b*s)-3)
  let l := 2 + (Real.sqrt 2) ^ (-s)
  let k := b * (2 + (Real.sqrt 2) ^ (-(b*s)))
  have dP : HasDerivAt (fun q => (T.model q).P) (s * (0-u'*l)/vCell) p := by
    have h₁ := (((hasDerivAt_const p k).sub (du.mul_const l)).const_mul s).div_const vCell
    apply h₁.congr_of_eventuallyEq
    exact (lt_mem_nhds hp).mono fun q hq =>
      (eq_div_iff ScaleTerms.vpos.ne').mpr (Signs.pressureFormula (all q (le_of_lt hq)))
  have de : HasDerivAt (fun q : ℝ => q)
      (s * (0-u'*l)/vCell * T.dilation b s p +
      (T.model p).P * (z * (-(b*s)-3) * T.dilation b s p)) p := by
    apply (dP.mul dd).congr_of_eventuallyEq
    exact (lt_mem_nhds hp).mono fun q hq => (all q (le_of_lt hq)).pressure
  have eq := de.unique (hasDerivAt_id' p)
  have value : u' = -1 / (T.dilation b s p * T.denom b s p) := by
    apply (eq_div_iff (mul_pos hdi hd).ne').mpr
    rw [← eq]
    unfold PathData.denom u' l
    field_simp
    ring
  exact ⟨hd,value ▸ du⟩

/-- The tangent slope of an optimized value follows from local comparisons
with the single frozen competitor. -/
theorem envelope {g : ℝ → ℝ} {v : ℝ}
    (dh : DifferentiableAt ℝ g p)
    (support : ∀ᶠ q in 𝓝 p, g q ≤ g p + (q-p)*v) :
    HasDerivAt g v p := by
  have max : IsLocalMax (fun q => g q - q*v) p := by
    filter_upwards [support] with q hq
    linarith only [hq]
  have eq := max.hasDerivAt_eq_zero (dh.hasDerivAt.sub ((hasDerivAt_id' p).mul_const v))
  rw [one_mul,sub_eq_zero] at eq
  rw [← eq]
  exact dh.hasDerivAt

/-- Opposite motions of the two normalized contact lengths give the
strict derivative of the physical axial ratio. -/
theorem axis (hc : C.valid) (hp : 0 < p)
    (all : ∀ q, 0 ≤ q → AtPressure b s q D T C)
    (motion : ∃ u v : ℝ, u < 0 ∧ 0 < v ∧
      HasDerivAt (fun q => (T.model q).z₁) u p ∧ HasDerivAt (fun q => (T.model q).z₂) v p) :
    0 < deriv D.axis p := by
  obtain ⟨u,v,hu,hv,du,dv⟩ := motion
  have a := all p hp.le
  obtain ⟨_,h₁,hd⟩ := Physical.dimensions hc a.admissible a.relaxation
  have src := Real.sqrt_pos.mp hd
  have h₂ : 0 < (T.model p).z₂ := by
    have large := a.admissible.2.1
    have small : C.box / (T.model p).s < 1 := by
      rw [div_lt_iff₀ (by linarith only [large] : 0 < (T.model p).s)]
      linarith only [large,hc.2.2.2.2.2.2.2.2.2.1]
    linarith only [(abs_le.mp a.relaxation.2.2.1).1,small]
  have dy := ((dv.pow 2).sub ((du.pow 2).div_const 3)).sqrt src.ne'
  have dz := (dy.const_mul 2).fun_div du h₁.ne'
  have eq : D.axis =ᶠ[𝓝 p] fun q =>
      2 * Model.layer (T.model q).z₁ (T.model q).z₂ / (T.model q).z₁ := by
    filter_upwards [lt_mem_nhds hp] with q hq
    have atq := all q (le_of_lt hq)
    have h := atq.unit_pos
    rw [Branches.axis,atq.spacings.2.1,atq.spacings.2.2]
    field_simp
  rw [(dz.congr_of_eventuallyEq eq).deriv]
  norm_num
  have negative : (T.model p).z₁ * u < 0 := mul_neg_of_pos_of_neg h₁ hu
  have positive := mul_pos h₂ hv
  have hh : 0 < 2 * (T.model p).z₂ * v - 2 * (T.model p).z₁ * u / 3 := by
    linarith only [negative,positive]
  exact div_pos (sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) hd) hu) (mul_pos
      (mul_pos (by norm_num) (div_pos hh (mul_pos (by norm_num) hd))) h₁))) (pow_pos h₁ _)

def F (b s : ℝ) (T : PathData) (p : ℝ) := (T.model p).gF / T.scale b s p
def H (b s : ℝ) (T : PathData) (p : ℝ) := (T.model p).gH / T.scale b s p

theorem envelopeGap (f : DifferentiableAt ℝ (F b s T) p)
    (h : DifferentiableAt ℝ (H b s T) p)
    (sf : ∀ᶠ q in 𝓝 p, F b s T q ≤ F b s T p + (q-p)*D.vF p)
    (sh : ∀ᶠ q in 𝓝 p, H b s T q ≤ H b s T p + (q-p)*D.vH p) :
    HasDerivAt (fun q => T.gap q / T.scale b s q) (D.vF p - D.vH p) p := by
  rw [show (fun q => T.gap q / T.scale b s q) = F b s T - H b s T from
    funext fun _ => sub_div _ _ _]
  exact (envelope f sf).sub (envelope h sh)

end Differentiation

end Crystal
