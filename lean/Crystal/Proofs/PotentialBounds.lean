-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace PairBounds

variable {b s : ℝ}

theorem identity {r : ℝ} (hr : 0 < r) :
    lj b s r = (r ^ (-s)) ^ b - b * r ^ (-s) := by
  rw [lj, ← Real.rpow_mul hr.le, show -s*b = -(b*s) by ring]

theorem floorValue (hb : 1 < b) {r : ℝ} (hr : 0 < r) :
    1-b ≤ lj b s r := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ r ^ (-s) - 1 by linarith [Real.rpow_pos_of_pos hr (-s)]) hb.le
  rw [add_sub_cancel] at h
  rw [identity hr]
  linarith only [h]

theorem slope (hb : 1 < b) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y ^ b - b * y ≤ x ^ b - b * x := by
  have hp := hx.trans_le hxy
  have hr := div_le_one_of_le₀ hxy hp.le
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x / y - 1 by linarith [div_pos hx hp]) hb.le
  rw [add_sub_cancel, Real.div_rpow hx.le hp.le] at h
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hp b)).mp h
  have hle : y ^ b ≤ y := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hy hb.le
  have neg : b * (x / y - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hr)
  have hle' := mul_le_mul_of_nonpos_left hle neg
  have he : b * (x / y - 1) * y = b*x - b*y := by field_simp
  linarith only [hmul, hle', he]

theorem tail (hb : 1 < b) (hs : 0 < s) : MonotoneOn (lj b s) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' := hx'.trans_le hxy
  rw [identity hx', identity hy']
  exact slope hb (Real.rpow_pos_of_pos hy' _)
    (Real.rpow_le_rpow_of_nonpos hx' hxy (neg_nonpos.mpr hs.le))
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hs.le))

theorem negative (hb : 1 < b) (hs : 0 < s) {r : ℝ} (hr : 1 ≤ r) :
    lj b s r < 0 := by
  have h := Real.rpow_le_rpow_of_exponent_le hr
    (show -(b*s) ≤ -s by nlinarith)
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) (-s)
  unfold lj
  exact sub_neg.mpr (h.trans_lt (lt_mul_of_one_lt_left hp hb))

theorem vanish (hb : 1 < b) (hs : 0 < s) : Tendsto (lj b s) atTop (𝓝 0) := by
  have hb' := zero_lt_one.trans hb
  simpa using! (tendsto_rpow_neg_atTop (mul_pos hb' hs)).sub
    ((tendsto_rpow_neg_atTop hs).const_mul b)

theorem singular (hb : 1 < b) (hs : 0 < s) :
    Tendsto (lj b s) (𝓝[>] (0 : ℝ)) atTop := by
  have h := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hs)
  have h' := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [hp, h'.eventually (eventually_ge_atTop (b+1))] with r hr hle
  change b+1 ≤ (r ^ (-s)) ^ (b-1) at hle
  have hx := Real.rpow_pos_of_pos hr (-s)
  rw [Real.rpow_sub hx, Real.rpow_one] at hle
  rw [identity hr]
  linarith only [(le_div_iff₀ hx).mp hle]

end PairBounds
end Crystal
