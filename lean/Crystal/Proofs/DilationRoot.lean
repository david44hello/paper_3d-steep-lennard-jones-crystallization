-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.CubeBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Radius

variable {b s p : ℝ} {X : Periodic}

/-- Stationarity for physical rescaling, using only the minimum among
periodic sets and the exact homogeneity of the two power sums. -/
theorem variation (hb : 1 < b) (hs : 3 < s)
    (hmin : ∀ Y, enthalpy (lj b s) p X ≤ enthalpy (lj b s) p Y) :
    -(b*s) * X.energy (power (b*s)) + (b*s) * X.energy (power s) +
      3*p * X.volume = 0 := by
  let f (t : ℝ) := t^(-(b*s)) * X.energy (power (b*s)) -
    b * (t^(-s) * X.energy (power s)) + p * (t^3 * X.volume)
  have hf : IsLocalMin f 1 := by
    filter_upwards [eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    have h := hmin (Dilate.cell ht X)
    rw [enthalpy,enthalpy,Slab.energySplit X hb hs,Slab.energySplit _ hb hs,
      Slab.scaleCost,Slab.scaleCost,Dilate.volume] at h
    simpa [f] using h
  have dh := (((Real.hasDerivAt_rpow_const (x := 1) (p := -(b*s))
    (Or.inl one_ne_zero)).mul_const (X.energy (power (b*s)))).sub
    (((Real.hasDerivAt_rpow_const (x := 1) (p := -s)
      (Or.inl one_ne_zero)).mul_const (X.energy (power s))).const_mul b)).add
        (((hasDerivAt_pow 3 (1:ℝ)).mul_const X.volume).const_mul p)
  have eq := hf.hasDerivAt_eq_zero dh
  simp only [Real.one_rpow, one_pow, mul_one] at eq
  push_cast at eq
  linarith only [eq]

/-- The scaled stationarity equation has a strictly increasing left
side in the positive spacing, at every pressure including zero. -/
def balance (b s : ℝ) (A B V : ℝ → ℝ) (p r : ℝ) :=
  (b*s*B p) * r^(b*s-s) + (3*p*V p) * r^(b*s+3) - b*s*A p

theorem root {A B V : ℝ → ℝ} {r : ℝ} (hb : 1 < b) (hs : 3 < s)
    (hmin : ∀ Y, enthalpy (lj b s) p X ≤ enthalpy (lj b s) p Y)
    (hr : 0 < r)
    (hA : X.energy (power (b*s)) = r^(-(b*s)) * A p)
    (hB : X.energy (power s) = r^(-s) * B p)
    (hV : X.volume = r^3 * V p) : balance b s A B V p r = 0 := by
  have hv := variation hb hs hmin
  rw [hA,hB,hV,Real.rpow_neg hr.le,Real.rpow_neg hr.le] at hv
  unfold balance
  rw [Real.rpow_sub hr,Real.rpow_add hr,
    show r^(3:ℝ) = r^(3:ℕ) by simp]
  have h := congrArg (fun t : ℝ => r^(b*s)*t) hv
  rw [mul_zero] at h
  have hu := (Real.rpow_pos_of_pos hr (b*s)).ne'
  convert h using 1
  field_simp
  ring

theorem increasing {A B V : ℝ → ℝ} (hb : 1 < b) (hs : 3 < s)
    (hp : 0 ≤ p) (hB : 0 < B p) (hv : 0 < V p) :
    StrictMonoOn (balance b s A B V p) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hpos : 0 < b := by linarith
  have hs' : 0 < s := by linarith
  have h₁ := Real.rpow_lt_rpow (le_of_lt hx) hxy (show 0 < b*s-s by nlinarith)
  have h₂ := Real.rpow_le_rpow (le_of_lt hx) hxy.le (show 0 ≤ b*s+3 by positivity)
  unfold balance
  linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < b*s*B p),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3*p*V p)]

theorem continuous {A B V r : ℝ → ℝ} {I : Set ℝ} (hb : 1 < b) (hs : 3 < s)
    (ca : ContinuousOn A I) (cb : ContinuousOn B I) (cv : ContinuousOn V I)
    (h : ∀ p ∈ I, 0 ≤ p ∧ 0 < B p ∧ 0 < V p ∧ 0 < r p ∧ balance b s A B V p (r p) = 0) :
    ContinuousOn r I := by
  have test (t : ℝ) : ContinuousOn (fun q => balance b s A B V q t) I := by
    unfold balance
    fun_prop
  intro p hp
  have near : ∀ᶠ q in 𝓝[I] p, q ∈ I := self_mem_nhdsWithin
  have mono (q : ℝ) (hq : q ∈ I) := increasing (A := A) hb hs
    (h q hq).1 (h q hq).2.1 (h q hq).2.2.1
  have pos (q : ℝ) (hq : q ∈ I) := (h q hq).2.2.2.1
  have zero (q : ℝ) (hq : q ∈ I) := (h q hq).2.2.2.2
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro t ht
    rcases le_or_gt t 0 with hneg | hpos
    · exact near.mono fun q hq => hneg.trans_lt (pos q hq)
    have neg := (mono p hp hpos (pos p hp) ht).trans_eq (zero p hp)
    filter_upwards [near,(test t p hp).eventually_lt_const neg] with q hq hneg
    exact (mono q hq).lt_iff_lt hpos (pos q hq) |>.mp (hneg.trans_eq (zero q hq).symm)
  · intro t ht
    have hpos := (pos p hp).trans ht
    have hp' := (zero p hp).symm.trans_lt (mono p hp (pos p hp) hpos ht)
    filter_upwards [near,(test t p hp).eventually_const_lt hp'] with q hq hpositive
    exact (mono q hq).lt_iff_lt (pos q hq) hpos |>.mp ((zero q hq).trans_lt hpositive)

end Radius
end Crystal
