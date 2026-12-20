-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Fractions
public import Crystal.Proofs.Families
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Positive

structure Law (W : Potential) : Prop where
  nonneg : ∀ r, 0 < r → 0 ≤ W r
  cont : ContinuousOn W (Set.Ioi 0)
  decay : ∃ k C : ℝ, 8 ≤ k ∧ 0 < C ∧ ∀ r, 0 < r → W r ≤ C * power k r

variable {W : Potential} {α k : ℝ}

theorem powers (hk : 8 ≤ k) : Law (power k) where
  nonneg := fun _ hr => Real.rpow_nonneg hr.le _
  cont := CompactPairs.continuousPower k
  decay := ⟨k,1,hk,zero_lt_one,fun _ _ => by simp⟩

theorem gaussian (ha : 0 < α) : Law (gauss α) where
  nonneg := fun _ _ => (Real.exp_pos _).le
  cont := by unfold gauss; fun_prop
  decay := by
    refine ⟨8,(4/α)^4,le_rfl,by positivity,?_⟩
    intro r hr
    have he : (α*r^2/4)^4 ≤ Real.exp (α*r^2) := by
      apply le_trans (pow_le_pow_left₀ (by positivity)
        (show α*r^2/4 ≤ Real.exp (α*r^2/4) by linarith [Real.add_one_le_exp (α*r^2/4)]) 4)
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    rw [gauss,neg_mul,Real.exp_neg,power, Real.rpow_neg hr.le,
      show (8 : ℝ) = ↑(8:ℕ) by norm_num, Real.rpow_natCast]
    have h := one_div_le_one_div_of_le (by positivity) he
    rw [one_div, one_div] at h
    exact h.trans_eq (by field_simp)

abbrev neighbors (X : Periodic) (x : Point) := {y // y ∈ X.sites ∧ y ≠ x}

theorem sum (h : Law W) (X : Periodic) (x : Point) :
    Summable (fun y : neighbors X x => W (dist x y.val)) := by
  obtain ⟨r,C,hr,_,hp⟩ := h.decay
  exact Summable.of_nonneg_of_le (fun y => h.nonneg _ (dist_pos.mpr y.property.2.symm))
    (fun y => hp _ (dist_pos.mpr y.property.2.symm))
    ((Block.series X x (by linarith : 3 < r)).mul_left C)

theorem scaleLimit (h : Law W) (X : Periodic) :
    Tendsto (fun t : ℝ => siteEnergy (fun r => W (t*r)) X.sites)
      (𝓝 1) (𝓝 (siteEnergy W X.sites)) := by
  obtain ⟨r,C,hr,hC,hp⟩ := h.decay
  let f (t : ℝ) (y : neighbors X 0) := W (t * dist 0 y.val)
  let g (y : neighbors X 0) := W (dist 0 y.val)
  have sm := ((Block.series X 0 (by linarith : 3 < r)).mul_left
    (C * (1/2:ℝ)^(-r)))
  apply Tendsto.div_const _ 2
  refine tendsto_tsum_of_dominated_convergence (f := f) (g := g) sm ?_ ?_
  · intro y
    have hd := dist_pos.mpr y.property.2.symm
    have he : Tendsto (fun z : ℝ => z * dist 0 y.val) (𝓝 1) (𝓝 (dist 0 y.val)) := by
      simpa using (tendsto_id (α := ℝ) (x := (𝓝 1))).mul_const (dist 0 y.val)
    exact (h.cont.continuousAt (isOpen_Ioi.mem_nhds hd)).tendsto.comp he
  · filter_upwards [eventually_gt_nhds (show (1/2:ℝ) < 1 by norm_num)] with t ht
    intro y
    have hd := dist_pos.mpr y.property.2.symm
    have ht' : 0 < t := by linarith
    rw [Real.norm_of_nonneg (h.nonneg _ (mul_pos ht' hd))]
    apply (hp _ (mul_pos ht' hd)).trans
    unfold power
    rw [Real.mul_rpow ht'.le hd.le, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.le (by linarith)) hC.le)
      (Real.rpow_nonneg hd.le _)

theorem tightFCC (h : Law W) {w : ℝ} (hw : 0 < w) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ z^3 / Real.sqrt 2 < w ∧
      siteEnergy W (fcc z) < fccEnergy W w + ε := by
  let z := Repulsive.spacing w
  have hz : 0 < z := Repulsive.spacing_pos hw
  have conv := scaleLimit h (Cubic.lattice hz)
  rw [Cubic.sites] at conv
  have limit : ∀ᶠ t in 𝓝[<] (1:ℝ),
      siteEnergy (fun r => W (t*r)) (fcc z) < fccEnergy W w + ε :=
    (conv.eventually_lt_const (lt_add_of_pos_right _ he)).filter_mono nhdsWithin_le_nhds
  have low : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have high : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t,ht,hi,hE⟩ := (low.and (high.and limit)).exists
  refine ⟨t*z,mul_pos ht hz,?_,?_⟩
  · rw [mul_pow,mul_div_assoc,show z^3 / Real.sqrt 2 = w from Repulsive.volume_eq hw]
    exact mul_lt_of_lt_one_left hw (pow_lt_one₀ ht.le hi (by decide))
  · rw [Dilate.fcc_site (W := fun r => W (t*r)) (V := W) (m := 1)
      ht (fun r _ => (one_mul _).symm),one_mul]
    exact hE

end Positive
end Crystal
