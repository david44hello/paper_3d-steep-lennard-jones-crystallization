-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Surface

theorem deletion (n k : ℕ) (hk : k ≤ n) :
    areaScale n ≤ ((n-k : ℕ) : ℝ) + areaScale k := by
  have subadd := Real.rpow_add_le_add_rpow
    (Nat.cast_nonneg (α := ℝ) (n-k)) (Nat.cast_nonneg (α := ℝ) k)
    (p := 2/3) (by norm_num) (by norm_num)
  rw [← Nat.cast_add, Nat.sub_add_cancel hk] at subadd
  apply subadd.trans
  apply add_le_add_left
  rcases Nat.eq_zero_or_pos (n-k) with h | h
  · simp [h, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
  · exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) (by norm_num)

theorem costs {c : ℝ} {n r : ℕ} (hc : 0 < c) (hsmall : c ≤ 1)
    (keep bad : Fin r → ℕ) (hk : ∀ i, keep i ≤ n)
    (hb : ∀ i, c * areaScale (keep i) ≤ (bad i : ℝ)) :
    (r : ℝ) * (c * areaScale n) ≤ ∑ i, (((n-keep i : ℕ) : ℝ) + bad i) := by
  have pointwise (i : Fin r) : c * areaScale n ≤ ((n-keep i : ℕ) : ℝ) + bad i := by
    have h := mul_le_mul_of_nonneg_left (deletion n (keep i) (hk i)) hc.le
    have hs := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) (n-keep i))
    linarith only [h, hs, hb i]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)

theorem bound {b s : ℝ} (h : SurfaceInputs (lj b s)) : surfaceConclusion (lj b s) := by
  have attain : ∀ n, 0 < n → freeMin (lj b s) n ∈ freeValues (lj b s) n :=
    fun _ hn => CompactPairs.freeAttained h hn
  obtain ⟨c, hc, hlo⟩ := h.lower
  obtain ⟨C, hC, hcut⟩ := h.cut
  let v := bulk (lj b s) 0
  refine ⟨attain, c*c, C + (|v| + C)*C, mul_pos hc hc, by positivity, ?_⟩
  filter_upwards [hlo, hcut, eventually_gt_atTop 0] with n hl hu hn
  constructor
  · obtain ⟨r, hr, keep, bad, hk, hb, hsmall, hcost⟩ := hl _ (attain n hn)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : 0 < (r : ℝ))
    rw [show (r : ℝ) * (c*c*areaScale n) = c * (r * (c*areaScale n)) by ring]
    exact (mul_le_mul_of_nonneg_left (costs hc hsmall keep bad hk hb) hc.le).trans hcost
  · obtain ⟨m, hm, u, _, hu', e, he, htrim⟩ := hu
    have le : freeMin (lj b s) n ≤ e := csInf_le (h.feasible n hn).2 he
    have mcost := mul_le_mul_of_nonneg_left hm (add_nonneg (abs_nonneg v) hC.le)
    have pop := mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg (α := ℝ) m)
    unfold v at *
    linarith only [hu', le, htrim, mcost, pop]

theorem small : Tendsto (fun n : ℕ => areaScale n / n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ) ^ (-(1/3 : ℝ)) = _
  rw [show -(1/3 : ℝ) = 2/3 - 1 by ring,
    Real.rpow_sub (Nat.cast_pos.mpr hn), Real.rpow_one]
  rfl

theorem perParticle {W : Potential} (h : surfaceConclusion W) :
    Tendsto (fun n : ℕ => freeMin W n / n) atTop (𝓝 (bulk W 0)) := by
  obtain ⟨_, c, C, _, _, hbounds⟩ := h
  have approx (a : ℝ) :
      Tendsto (fun n : ℕ => bulk W 0 + a*(areaScale n / n)) atTop (𝓝 (bulk W 0)) := by
    simpa using (small.const_mul a).const_add (bulk W 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (approx c) (approx C)
  · filter_upwards [hbounds, eventually_gt_atTop 0] with n hh hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    linarith only [hh.1]
  · filter_upwards [hbounds, eventually_gt_atTop 0] with n hh hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    linarith only [hh.2]

end Surface

theorem free_surface_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, surfaceConclusion (lj b s) := by
  filter_upwards [data] with s u
  exact Surface.bound u.surface

end Crystal
