-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.PositiveUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Positive
open Block

def integer (j : Index) : Point := WithLp.toLp 2 fun i => (j i : ℝ)

theorem integerInj : Function.Injective integer := by
  intro i j he
  funext a
  have h : (i a : ℝ) = (j a : ℝ) := congrArg (fun x : Point => x a) he
  exact_mod_cast h

def grid : Periodic where
  origin := 0
  frame := LinearEquiv.refl _ _
  reps := {0}
  inhabitedCell := Finset.singleton_nonempty _
  inCell := by
    intro x hx i
    rw [Finset.mem_singleton.mp hx,sub_zero,map_zero]
    exact ⟨le_rfl,zero_lt_one⟩

theorem onGrid (u : Index) : integer u ∈ grid.sites :=
  ⟨0,Finset.mem_singleton_self _,u,(zero_add _).symm⟩

def weight (j : Index) := power 8 ‖integer j‖

theorem weights : Summable weight := by
  let f : Index → grid.sites := fun u => ⟨integer u,onGrid u⟩
  have hi : Function.Injective f := fun _ _ h =>
    integerInj (congrArg (fun a : grid.sites => a.val) h)
  have h := (Padded.powers grid 0 8 (by norm_num)).comp_injective hi
  apply h.congr
  intro j
  change power 8 (dist 0 (integer j)) = _
  rw [dist_zero_left]
  rfl

theorem weightNonneg (j : Index) : 0 ≤ weight j := Real.rpow_nonneg (norm_nonneg _) _

theorem integerNorm {j : Index} (hj : j ≠ 0) : 1 ≤ ‖integer j‖ := by
  obtain ⟨i,hi⟩ := Padded.normShift hj
  exact hi.trans (PiLp.norm_apply_le (integer j) i)

theorem shifted {n : ℕ} {L m : ℝ} {S : Finset Point}
    (hn : 0 < n) (hL : 0 < L) (hm : 0 < m) (hb : inBox n L S)
    {x z : Point} (hx : x ∈ S) (hz : z ∈ S) (j : Index) :
    m * ‖integer j‖ ≤ dist x (z + (Padded.tiled hn hL hm hb).shift j) := by
  let X := Padded.tiled hn hL hm hb
  have one (i : Fin 3) : dist (0 : ℝ) ((m • integer j) i) ≤
      dist (x i) ((z+X.shift j) i) := by
    rw [dist_zero_left,Real.norm_eq_abs,Real.dist_eq]
    change |m * (j i : ℝ)| ≤ |x i - (z i + (L+m)*(j i : ℝ))|
    rcases eq_or_ne (j i) 0 with h | h
    · simp [h]
    have hi : 1 ≤ |(j i : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have ha := hb.2 hx i
    have hc := hb.2 hz i
    rcases le_abs.mp hi with h' | h'
    · rw [abs_of_nonneg (mul_nonneg hm.le (zero_le_one.trans h'))]
      apply le_trans _ (neg_le_abs _)
      linarith only [ha.2,hc.1,mul_le_mul_of_nonneg_left h' hL.le]
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith))]
      apply le_trans _ (le_abs_self _)
      linarith only [ha.1,hc.2,mul_le_mul_of_nonneg_left h' hL.le]
  have e : m * ‖integer j‖ = dist (0 : Point) (m • integer j) := by
    rw [dist_zero_left,norm_smul,Real.norm_of_nonneg hm.le]
  rw [e,EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (one i) _)

def envelope (W : Potential) (C : ℝ) : Prop :=
  0 < C ∧ ∀ r, 1 ≤ r → W r ≤ C * power 8 r

theorem existsEnvelope {W : Potential} (h : Law W) : ∃ C, envelope W C := by
  obtain ⟨k,C,hk,hc,hb⟩ := h.decay
  refine ⟨C,hc,fun r hr => (hb r (zero_lt_one.trans_le hr)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hk)) hc.le

theorem decay {W : Potential} {C m r : ℝ} (he : envelope W C)
    (hm : 1 ≤ m) {j : Index} (hj : j ≠ 0) (hr : m * ‖integer j‖ ≤ r) :
    W r ≤ (C * power 8 m) * weight j := by
  have hp := integerNorm hj
  have hl : 1 ≤ m * ‖integer j‖ := one_le_mul_of_one_le_of_one_le hm hp
  apply (he.2 r (hl.trans hr)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (zero_lt_one.trans_le hl) hr (show -(8:ℝ) ≤ 0 by norm_num)) he.1.le)
  unfold weight power
  rw [Real.mul_rpow (zero_le_one.trans hm) (norm_nonneg _),mul_assoc]

end Positive
end Crystal
