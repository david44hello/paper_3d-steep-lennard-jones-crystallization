-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.PositiveLimit
import Mathlib.Algebra.Order.Round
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

namespace Gaussian

open Crystal.Positive Block

variable {α w : ℝ} {L : ℕ → ℝ}

theorem nearest (x : Point) : ∃ j : Index, dist x (integer j) ≤ 1 := by
  let j := fun i => round (x i)
  have h (i : Fin 3) : dist (x i) (integer j i) ≤ 1/2 := by
    rw [Real.dist_eq]
    exact abs_sub_round (x i)
  refine ⟨j, (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_⟩
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [pow_le_pow_left₀ dist_nonneg (h 0) 2,
    pow_le_pow_left₀ dist_nonneg (h 1) 2, pow_le_pow_left₀ dist_nonneg (h 2) 2]

theorem gaussianSum (ha : 0 < α) :
    Summable (fun j : Index => gauss α ‖integer j‖) := by
  obtain ⟨C,hc⟩ := existsEnvelope (gaussian ha)
  have hs : Summable (fun j : Index => if j = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    simp [show j ≠ 0 by simpa using hj]
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _
    (hs.add (weights.mul_left C))
  intro j
  by_cases hj : j = 0
  · rw [ite_eq_left hj,hj]
    have hz : integer 0 = 0 := by ext; simp [integer]
    rw [hz,norm_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (mul_nonneg hc.1.le (weightNonneg _))
  · rw [ite_eq_right hj,zero_add]
    exact hc.2 _ (integerNorm hj)

def bound (α : ℝ) := Real.exp α * ∑' j : Index, gauss (α/2) ‖integer j‖

/-- Uniform bound for the total interaction with an arbitrary finite
part of the integer grid. Shift to the nearest lattice point. -/
theorem total (ha : 0 < α) (x : Point) (F : Finset Index) :
    (∑ i ∈ F, gauss α (dist (integer i) x)) ≤ bound α := by
  obtain ⟨j,hj⟩ := nearest x
  have one (i : Index) : gauss α (dist (integer i) x) ≤
      Real.exp α * gauss (α/2) ‖integer (i-j)‖ := by
    have he : integer (i-j) = integer i - integer j := by ext; simp [integer]
    rw [he,← dist_eq_norm,gauss,gauss,← Real.exp_add,Real.exp_le_exp]
    have le := (dist_triangle (integer i) x (integer j)).trans (add_le_add le_rfl hj)
    have estimate : dist (integer i) (integer j) ^ 2 ≤ 2*(dist (integer i) x)^2 + 2 := by
      linarith only [pow_le_pow_left₀ dist_nonneg le 2,sq_nonneg (dist (integer i) x-1)]
    linarith only [mul_le_mul_of_nonneg_left estimate ha.le]
  apply (Finset.sum_le_sum (s := F) fun i _ => one i).trans
  rw [← Finset.mul_sum,bound]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hs := (gaussianSum (half_pos ha)).sum_le_tsum (F.image fun i => i-j)
    (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image (show Function.Injective (fun i : Index => i-j) from
    fun _ _ h => sub_left_inj.mp h).injOn] at hs
  exact hs

theorem many (hw : 0 < w) (hl : sizes w L) (h : 8*bound α < w) :
    ∀ᶠ n in atTop, n * bound α < ((box ⌊L n⌋₊).card : ℝ) := by
  filter_upwards [hl.2.eventually_const_lt h,
    (Padded.grows hw hl).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with n hn hl' hp
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  rw [lt_div_iff₀ hnp] at hn
  have hr : L n ≤ 2*(⌊L n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (L n)]
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ L n) hr 3
  rw [boxCount,Nat.cast_pow]
  linarith only [hn,he]

/-- When the grid has more sites than the total interaction budget, at
least one allowed position has incident energy strictly less than one. -/
theorem move (ha : 0 < α) {n : ℕ} {l : ℝ} (hl : 0 < l)
    (h : n * bound α < ((box ⌊l⌋₊).card : ℝ)) (x : Fin n → Point) :
    ∃ y ∈ cube l, ∑ i, gauss α (dist y (x i)) < 1 := by
  let F := box ⌊l⌋₊
  have hi (j : Index) (hj : j ∈ F) : integer j ∈ cube l := by
    intro i
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hj i)
    have hu : (j i : ℝ) ≤ (⌊l⌋₊ : ℝ) := by exact_mod_cast h₂.le
    exact ⟨by change 0 ≤ (j i : ℝ); exact_mod_cast h₁,hu.trans (Nat.floor_le hl.le)⟩
  by_contra! hbad
  have lo := Finset.sum_le_sum (s := F) fun j hj => hbad (integer j) (hi j hj)
  have up := Finset.sum_le_sum (s := Finset.univ) fun i _ => total ha (x i) F
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,mul_one] at lo
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at up
  exact h.not_ge (lo.trans up)

end Gaussian
end Crystal
