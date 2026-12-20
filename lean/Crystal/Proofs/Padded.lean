-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Copies
public import Crystal.Proofs.Minima
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Padded
open Tiling

theorem powers (X : Periodic) (x : Point) (k : ℝ) (hk : 3 < k) :
    Summable (fun y : X.sites => power k (dist x y.val)) := by
  rw [← (enumerate X).summable_iff]
  apply (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg dist_nonneg _)).mpr
  refine ⟨fun y => ?_, .of_finite⟩
  have hdim : Module.finrank ℤ (L X) = 3 := by
    rw [ZLattice.rank ℝ, finrank_euclideanSpace_fin]
  have h := ZLattice.summable_norm_sub_rpow (L X) (-k)
    (by rw [hdim]; push_cast; linarith) (x-y.val)
  apply h.congr
  intro v
  change ‖v - (x-y.val)‖ ^ (-k) = (dist x (y.val+v.val)) ^ (-k)
  rw [dist_comm,dist_eq_norm]
  have he : (v.val : Point) - (x-y.val) = y.val + v.val - x := by abel
  change ‖(v.val : Point) - (x-y.val)‖ ^ (-k) = _
  rw [he]

theorem summable (X : Periodic) (x : Point) {b s : ℝ} (hb : 1 < b) (hs : 3 < s) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => lj b s (dist x y.val) := by
  let f : {y // y ∈ X.sites ∧ y ≠ x} → X.sites := fun y => ⟨y.val,y.property.1⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : X.sites => z.val) he)
  have ht : 3 < b*s := hs.trans (lt_mul_of_one_lt_left (by linarith) hb)
  have h := ((powers X x (b*s) ht).sub ((powers X x s hs).mul_left b)).comp_injective hi
  exact h.congr fun _ => rfl

theorem pointedBound {X : Periodic} {x : Point} {b s : ℝ} (hb : 1 < b) (hs : 3 < s)
    (away : ∀ y ∈ X.sites, y ∉ X.reps → 1 ≤ dist x y) :
    pointedEnergy (lj b s) X.sites x ≤
      (∑ y ∈ X.reps.erase x, lj b s (dist x y)) / 2 := by
  let F := X.reps.erase x
  let Y := {y // y ∈ X.sites ∧ y ≠ x}
  let f : Y → ℝ := fun y => lj b s (dist x y.val)
  let e : F → Y := fun y => ⟨y.val,Copies.rep (Finset.mem_erase.mp y.property).2,
    (Finset.mem_erase.mp y.property).1⟩
  have hin : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun z : Y => z.val) he)
  let T := F.attach.image e
  have bound : (∑' y : Y, f y) ≤ ∑ y ∈ T, f y := by
    apply le_of_tendsto (summable X x hb hs).hasSum
    filter_upwards [eventually_ge_atTop T] with U hU
    change (∑ y ∈ U, f y) ≤ _
    apply Finset.sum_le_sum_of_subset_of_nonpos hU
    intro y _ hy
    apply (PairBounds.negative hb (by linarith : 0 < s) (away y.val y.property.1 ?_)).le
    intro hm
    have hy' : y.val ∈ F := Finset.mem_erase.mpr ⟨y.property.2,hm⟩
    exact hy (Finset.mem_image.mpr ⟨⟨y.val,hy'⟩,Finset.mem_attach _ _,rfl⟩)
  unfold T at bound
  rw [Finset.sum_image hin.injOn] at bound
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact bound.trans_eq (Finset.sum_attach F (fun y => lj b s (dist x y)))

theorem energyBound {X : Periodic} {b s : ℝ} (hb : 1 < b) (hs : 3 < s)
    (away : ∀ x ∈ X.reps, ∀ y ∈ X.sites, y ∉ X.reps → 1 ≤ dist x y) :
    X.total (lj b s) ≤ finiteEnergy (lj b s) X.reps := by
  have h := Finset.sum_le_sum (s := X.reps) fun x hx => pointedBound hb hs (away x hx)
  rw [← Finset.sum_div] at h
  change X.total (lj b s) ≤ FreeBounds.total X.reps (FreeBounds.kernel (lj b s)) / 2 at h
  rw [FreeBounds.twice, mul_div_cancel_left₀ _ (by norm_num)] at h
  exact h

variable {n : ℕ} {S : Finset Point} {L m : ℝ}

def tiled (hn : 0 < n) (hL : 0 < L) (hm : 0 < m) (h : inBox n L S) : Periodic where
  origin := 0
  frame := Dilate.scale (add_pos hL hm)
  reps := S
  inhabitedCell := Finset.card_pos.mp (h.1.trans_gt hn)
  inCell := by
    intro x hx i
    rw [sub_zero]
    change (L+m)⁻¹ * x i ∈ Set.Ico 0 1
    have hi := h.2 hx i
    exact ⟨mul_nonneg (by positivity) hi.1, by
      rw [inv_mul_lt_iff₀ (add_pos hL hm),mul_one]
      exact hi.2.trans_lt (lt_add_of_pos_right _ hm)⟩

theorem normShift {j : Fin 3 → ℤ} (hj : j ≠ 0) : ∃ i, 1 ≤ |(j i : ℝ)| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have h : 1 ≤ |j i| := Int.one_le_abs hi
  exact ⟨i,by exact_mod_cast h⟩

theorem gap (hn : 0 < n) (hL : 0 < L) (hm : 0 < m) (h : inBox n L S) :
    ∀ x ∈ S, ∀ y ∈ (tiled hn hL hm h).sites, y ∉ S → m ≤ dist x y := by
  intro x hx y hy hnmem
  obtain ⟨z,hz,j,rfl⟩ := hy
  have hj : j ≠ 0 := by
    rintro rfl
    apply hnmem
    have e : (tiled hn hL hm h).shift 0 = 0 := by
      change (L+m) • (WithLp.toLp 2 (fun _ : Fin 3 => ((0 : ℤ) : ℝ)) : Point) = 0
      simp
      right
      rfl
    rwa [e,add_zero]
  obtain ⟨i,hi⟩ := normShift hj
  apply le_trans _ (PiLp.dist_apply_le x (z + (tiled hn hL hm h).shift j) i)
  rw [Real.dist_eq]
  change m ≤ |x i - (z i + (L+m) * (j i : ℝ))|
  have hxi := h.2 hx i
  have hzi := h.2 hz i
  rcases le_abs.mp hi with pos | neg
  · apply le_trans _ (neg_le_abs _)
    linarith only [hxi.2,hzi.1,mul_le_mul_of_nonneg_left pos (add_pos hL hm).le]
  · apply le_trans _ (le_abs_self _)
    linarith only [hxi.1,hzi.2,mul_le_mul_of_nonneg_left neg (add_pos hL hm).le]

end Padded
end Crystal
