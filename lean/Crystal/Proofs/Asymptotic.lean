-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Diagram
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

theorem pressure_equivalent_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (D s).pStar / pressureLead b s) atTop (𝓝 1) := by
  have lim := terms.pressure.mul terms.conversion
  rw [one_mul] at lim
  apply lim.congr'
  obtain ⟨C,c,d,B,p₀,_,_,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  have h := (hs.2 _ (hs.1.crossing mono).1.le).1
  rw [div_mul_div_comm, ← h.pressure]
  rfl


/-- The two exponential factors in the jump and the reciprocal pressure
derivative combine into the slope scale, with the cell volume left over. -/
private theorem match_leads {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    denomLead b s * volumeLead b s * vCell = ideal ^ (-s) := by
  have hi : 0 < ideal := by unfold ideal; positivity
  have hv : 0 < vCell := by unfold vCell; positivity
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hm : 0 < b-1 := sub_pos.mpr hb
  unfold denomLead volumeLead
  rw [mul_mul_mul_comm, ← Real.rpow_add hi, show (b-1)*s + -(b*s) = -s by ring]
  field_simp

private theorem ratios {b s : ℝ} (hb : 1 < b) (hs : 0 < s) (slope den unitV vol : ℝ) :
    (slope / ideal ^ (-s)) / (den / denomLead b s) * (vCell / (vol / unitV)) =
    unitV * slope / den / vol / volumeLead b s := by
  have hv : 0 < vCell := by unfold vCell; positivity
  have hn : 0 < denomLead b s := by
    have hm : 0 < b-1 := sub_pos.mpr hb
    have hb0 : 0 < b := lt_trans zero_lt_one hb
    have hi : 0 < ideal := by unfold ideal; positivity
    unfold denomLead
    positivity
  rw [← match_leads hb hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem jump_equivalent_proof (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (((D s).vH (D s).pStar - (D s).vF (D s).pStar) /
      (D s).vF (D s).pStar) / volumeLead b s) atTop (𝓝 1) := by
  have hv : 0 < vCell := by unfold vCell; positivity
  have lim := (terms.slope.div terms.inverseSlope one_ne_zero).mul
    ((tendsto_const_nhds (x := vCell)).div terms.volume hv.ne')
  rw [div_self one_ne_zero, div_self hv.ne', one_mul] at lim
  apply lim.congr'
  obtain ⟨C,c,d,B,p₀,_,_,assumptions⟩ := data
  filter_upwards [assumptions,eventually_gt_atTop (0:ℝ)] with s hs hs0
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  have a := (hs.2 _ positive.le).1
  have hj := hs.1.jump positive root a.unit_pos
  rw [hj]
  exact ratios hb hs0 _ _ _ _


private theorem dilation_ratio {b s p q : ℝ} {D : Branches} {T : PathData} {C : Charts}
    (hb : 1 < b) (hs : 0 < s) (a : AtPressure b s p D T C) (t : AtPressure b s q D T C) :
    ((T.model p).u / (T.model q).u) ^ ((-b - 3/s)/(b-1)) =
      T.dilation b s p / T.dilation b s q := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hm : 0 < b-1 := sub_pos.mpr hb
  have hpow : (b-1)*s * ((-b - 3/s)/(b-1)) = -(b*s)-3 := by
    field_simp
  rw [a.weight,t.weight,mul_div_mul_left _ _ hb0.ne',
    ← Real.div_rpow a.unit_pos.le t.unit_pos.le,
    ← Real.rpow_mul (div_pos a.unit_pos t.unit_pos).le,hpow,
    Real.div_rpow a.unit_pos.le t.unit_pos.le]
  rfl

theorem axial_limit_proof (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (D s).pAx / (D s).pStar) atTop (𝓝 (b ^ (-b/(b-1)))) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlim : Tendsto (fun s : ℝ => (-b - 3/s)/(b-1)) atTop (𝓝 (-b/(b-1))) := by
    have small : Tendsto (fun s : ℝ => 3 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using ((tendsto_const_nhds (x := -b)).sub small).div_const (b-1)
  have lim := terms.axialPressure.mul (terms.weightRatio.rpow hlim (Or.inl hb0.ne'))
  rw [one_mul] at lim
  apply lim.congr'
  obtain ⟨C,c,d,B,p₀,_,_,assumptions⟩ := data
  filter_upwards [assumptions,eventually_gt_atTop (0:ℝ)] with s hs hs0
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  have pax := (hs.1.axis positive root).2.1.1
  have a := (hs.2 _ pax.le).1
  have t := (hs.2 _ positive.le).1
  rw [dilation_ratio hb hs0 a t, div_mul_div_comm, ← a.pressure, ← t.pressure]

end Crystal
