-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.PruneKernel

/-!
# The tail at exceptional sites

Sites that are not contacts are farther than a fixed radius larger than one, so their total
contribution at a site tends to zero uniformly.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace Pruning

/-- The factor taken out of the sum beyond a radius larger than one. -/
theorem fade {ρ : ℝ} (hρ : 1 < ρ) : Tendsto (fun s : ℝ => ρ ^ (8-s)) atTop (𝓝 0) := by
  have h := (ScaleTerms.vanishes hρ zero_lt_one).const_mul (ρ^(8:ℝ))
  rw [mul_zero] at h
  refine h.congr fun s => ?_
  rw [← Real.rpow_add (zero_lt_one.trans hρ)]
  ring_nf

end Pruning
open Pruning

/-- Sites beyond the first shell contribute a small amount at every site. -/
theorem remainder_small {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (C : Charts) (valid : C.valid) :
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
      ∀ (X : Periodic) (K : Cut), K.valid C X → Exceptional.remainder K A c := by
  obtain ⟨hδ,hδ',hη,hη',-⟩ := valid
  have hρ : 1 < 1 + C.δ/2 := by linarith only [hδ]
  have lim := ((fade hρ).const_mul b).mul_const cubeMass
  rw [mul_zero,zero_mul] at lim
  filter_upwards [eventually_ge_atTop 8,lim.eventually_le_const hc] with s hs small A hAb hAs ha
    X K hv x hx
  rw [← hAs] at hs small
  rw [← hAb] at small
  have hx' := Copies.rep (Finset.mem_filter.mp hx).1
  have contact := hv.2.2.2.2.2.2.2.2.1 x hx'
  have sep := hv.2.2.2.2.2.1
  have hb' : 0 ≤ A.b := (zero_lt_one.trans ha.1).le
  have half : (1:ℝ)/2 ≤ 1/(1+C.η) :=
    one_div_le_one_div_of_le (by linarith only [hη]) (by linarith only [hη',hδ'])
  have low := split_lower (f := fun y => A.W (dist x y)) (siteSum ha K.Z x) (K.nbr x)
    (N := 1) (β := A.b * (1+C.δ/2)^(8-A.s))
    (fun y hy => ⟨((contact y).mp hy).1,((contact y).mp hy).2.1.symm⟩)
    (mul_nonneg hb' (by positivity))
    (fun y hy hne hn => by
      have far : 1 + C.δ/2 ≤ dist x y := by
        by_contra! h
        refine hn ((contact y).mpr ⟨hy,hne.symm,?_⟩)
        nlinarith only [h,hη,hη',hδ,hδ']
      have t := far_kern hρ.le hs far
      have l := lower_tail ha (dist_pos.mpr hne.symm)
      rw [mul_assoc]
      linarith only [l,mul_le_mul_of_nonneg_left t hb'])
    (sep_count fun y hy z hz hne => half.trans (sep y hy z hz hne))
  unfold pointedEnergy
  rw [Nat.cast_one,one_mul] at low
  linarith only [low,small,hc]

end Crystal.Defect
