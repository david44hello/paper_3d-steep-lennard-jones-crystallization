-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Asymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace ScaleTerms

variable {b : ℝ} {D : ℝ → Branches} {T : ℝ → PathData}

def critical (b s : ℝ) := ideal ^ (-((b-1)*s))

def relative (b : ℝ) (T : ℝ → PathData) (p : ℝ → ℝ) (s : ℝ) :=
  ((T s).model (p s)).u / critical b s

theorem gt_one : 1 < ideal := by
  unfold ideal
  exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)

theorem vpos : 0 < vCell := by unfold vCell; positivity

theorem critical_pos (b s : ℝ) : 0 < critical b s :=
  Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) _

theorem vanishes {r a : ℝ} (hr : 1 < r) (ha : 0 < a) :
    Tendsto (fun s : ℝ => r ^ (-(a*s))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one r hr).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))

theorem weight {p : ℝ → ℝ} {x : ℝ} (hb : 1 < b)
    (h : Tendsto (relative b T p) atTop (𝓝 x)) :
    Tendsto (fun s => ((T s).model (p s)).u) atTop (𝓝 0) := by
  have hc : Tendsto (critical b) atTop (𝓝 0) := vanishes gt_one (sub_pos.mpr hb)
  simpa only [relative,div_mul_cancel₀ _ (critical_pos _ _).ne',mul_zero] using h.mul hc

theorem normalized {p : ℝ → ℝ} {x : ℝ} (hb : 1 < b)
    (data : phaseData b D T) (pos : ∀ᶠ s : ℝ in atTop, 0 ≤ p s)
    (h : Tendsto (relative b T p) atTop (𝓝 x)) :
    Tendsto (fun s => ((T s).model (p s)).P / normalizedLead b s) atTop (𝓝 1) := by
  have hb' := zero_lt_one.trans hb
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have R := vanishes hr hb'
  have r : Tendsto (fun s : ℝ => Real.sqrt 2 ^ (-s)) atTop (𝓝 0) := by
    simpa only [one_mul] using vanishes hr zero_lt_one
  have lim := (((R.const_add 2).const_mul b).sub
    ((weight hb h).mul (r.const_add 2))).div_const (2*b)
  rw [add_zero,zero_mul,sub_zero,mul_comm b,div_self (by positivity)] at lim
  obtain ⟨C,c,d,B,p₀,_,_,all⟩ := data
  apply lim.congr'
  filter_upwards [all,pos,eventually_gt_atTop (0:ℝ)] with s hs hp hs'
  have a := (hs.2 _ hp).1
  have hv := vpos
  simp only [Model.P,a.family,Bool.false_eq_true,ite_false,a.exponent,a.ratio,normalizedLead]
  field_simp

theorem converted (hb : 1 < b) (data : phaseData b D T)
    (h : Tendsto (relative b T (fun s => (D s).pStar)) atTop (𝓝 1)) :
    Tendsto (fun s => (T s).dilation b s (D s).pStar / scaleLead b s)
      atTop (𝓝 1) := by
  have hb0 := zero_lt_one.trans hb
  have hm := sub_pos.mpr hb
  have hi := zero_lt_one.trans gt_one
  have hlim : Tendsto (fun s : ℝ => (-b - 3/s)/(b-1)) atTop (𝓝 (-b/(b-1))) := by
    have small : Tendsto (fun s : ℝ => 3 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using ((tendsto_const_nhds (x := -b)).sub small).div_const (b-1)
  have lim := ((h.div_const b).rpow hlim (Or.inl (by positivity))).div_const (b ^ (b/(b-1)))
  rw [one_div,Real.inv_rpow hb0.le,neg_div,Real.rpow_neg hb0.le,inv_inv,
    div_self (by positivity)] at lim
  apply lim.congr'
  obtain ⟨C,c,d,B,p₀,_,_,all⟩ := data
  filter_upwards [all,eventually_gt_atTop (0:ℝ)] with s hs hs0
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  have a := (hs.2 _ (hs.1.crossing mono).1.le).1
  have hu := a.unit_pos
  have hpow : (b-1)*s * ((-b - 3/s)/(b-1)) = -(b*s)-3 := by
    field_simp
  have hbase : relative b T (fun s => (D s).pStar) s / b =
      ((T s).unitLength (D s).pStar * ideal) ^ ((b-1)*s) := by
    unfold relative critical
    rw [a.weight,Real.rpow_neg hi.le,div_inv_eq_mul,Real.mul_rpow hu.le hi.le]
    field_simp
  rw [hbase,← Real.rpow_mul (mul_pos hu hi).le,hpow,
    Real.mul_rpow hu.le hi.le,show -(b*s)-3 = -(b*s+3) by ring,Real.rpow_neg hi.le]
  unfold PathData.dilation scaleLead
  rw [show -(b*s)-3 = -(b*s+3) by ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cell (data : phaseData b D T) :
    Tendsto (fun s => (D s).vF (D s).pStar / ((T s).unitLength (D s).pStar)^3)
      atTop (𝓝 vCell) := by
  obtain ⟨C,c,d,B,p₀,_,_,all⟩ := data
  have bound : Tendsto (fun s : ℝ => C.box/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have near : Tendsto (fun s => ((T s).model (D s).pStar).zF) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [all] with s hs
    have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
    have a := (hs.2 _ (hs.1.crossing mono).1.le).1
    rw [Real.dist_eq]
    simpa only [a.exponent] using a.relaxation.1
  have lim := (near.pow 3).div_const (Real.sqrt 2)
  rw [one_pow] at lim
  apply lim.congr'
  filter_upwards [all] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  have a := (hs.2 _ (hs.1.crossing mono).1.le).1
  rw [Branches.vF,a.spacings.1,mul_pow]
  have hu := a.unit_pos
  field_simp

/-- In the pressure derivative the first summand is exponentially small
after normalization. The second depends on the normalized weight and pressure. -/
theorem inverseSlope (hb : 1 < b)
    (h : Tendsto (relative b T (fun s => (D s).pStar)) atTop (𝓝 1))
    (hn : Tendsto (fun s => ((T s).model (D s).pStar).P / normalizedLead b s)
      atTop (𝓝 1)) :
    Tendsto (fun s => (T s).denom b s (D s).pStar / denomLead b s) atTop (𝓝 1) := by
  have hb' := zero_lt_one.trans hb
  have hm := sub_pos.mpr hb
  have hv := vpos
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have r : Tendsto (fun s : ℝ => Real.sqrt 2 ^ (-s)) atTop (𝓝 0) := by
    simpa only [one_mul] using vanishes hr zero_lt_one
  have small : Tendsto (fun s : ℝ => 3/(b*s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hb')
  have hc : Tendsto (critical b) atTop (𝓝 0) := vanishes gt_one hm
  have first := (((r.const_add 2).mul_const (b-1)).div_const (2*b^2)).mul hc
  have second := ((small.const_add 1).mul hn).div h one_ne_zero
  have lim := first.add second
  rw [mul_zero,zero_add,add_zero,one_mul,div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_const_lt zero_lt_one] with s hs hpos
  have hw : 0 < ((T s).model (D s).pStar).u :=
    by simpa only [relative,div_mul_cancel₀ _ (critical_pos b s).ne'] using
      mul_pos hpos (critical_pos b s)
  have hi := zero_lt_one.trans gt_one
  simp only [Pi.div_apply,relative,critical,denomLead,PathData.denom,normalizedLead,Real.rpow_neg hi.le]
  field_simp

theorem assemble (hb : 1 < b) (data : phaseData b D T)
    (star : Tendsto (relative b T (fun s => (D s).pStar)) atTop (𝓝 1))
    (ax : Tendsto (relative b T (fun s => (D s).pAx)) atTop (𝓝 b))
    (slope : Tendsto (fun s => (T s).slopeU (D s).pStar / ideal ^ (-s)) atTop (𝓝 1)) :
    ScaleLimits b D T := by
  have sp := (low_pressure_proof b hb D T data).mono fun _ h => h.1.le
  have ap := (axial_crossing_proof b hb D T data).mono fun _ h => h.2.1.1.le
  have ns := normalized hb data sp star
  have na := normalized hb data ap ax
  refine ⟨ns,converted hb data star,cell data,slope,inverseSlope hb star ns,?_,?_⟩
  · have lim := na.div ns one_ne_zero
    rw [div_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hb' := zero_lt_one.trans hb
    have hv := vpos
    have h : 0 < normalizedLead b s := by unfold normalizedLead; positivity
    exact div_div_div_cancel_right₀ h.ne' _ _
  · have lim := ax.div star one_ne_zero
    rw [div_one] at lim
    apply lim.congr'
    exact Eventually.of_forall fun s => div_div_div_cancel_right₀ (critical_pos b s).ne' _ _

end ScaleTerms

end Crystal
