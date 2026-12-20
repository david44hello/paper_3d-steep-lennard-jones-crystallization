-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Grid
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
open Block

variable {W : Potential} {C m l : ℝ} {n : ℕ} {S : Finset Point}

def comparison (W : Potential) (C m : ℝ) (x : Point) (S : Finset Point) (v : S × Index) :=
  (if v.2 = 0 then (if v.1.val ≠ x then W (dist x v.1.val) else 0) else 0) +
    (C * power 8 m) * weight v.2

def seriesCost (C m : ℝ) := (C * power 8 m) * (∑' j, weight j)

theorem oneRow (law : Law W) (he : envelope W C)
    (hn : 0 < n) (hl : 0 < l) (hm : 1 ≤ m) (hb : inBox n l S) (x : Point) (hx : x ∈ S) :
    let X := Padded.tiled hn hl (zero_lt_one.trans_le hm) hb
    pointedEnergy W X.sites x ≤
      ((∑ y ∈ S.erase x, W (dist x y)) + n * seriesCost C m) / 2 := by
  intro X
  let f := comparison W C m x S
  have single (z : S) : Summable (fun j : Index =>
      if j = 0 then (if z.val ≠ x then W (dist x z.val) else 0) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    simp [show j ≠ 0 by simpa using hj]
  have hpos (v : S × Index) : 0 ≤ f v := by
    apply add_nonneg
    · split
      · split
        · next h => exact law.nonneg _ (dist_pos.mpr h.symm)
        · exact le_rfl
      · exact le_rfl
    · exact mul_nonneg (mul_nonneg he.1.le (Real.rpow_nonneg (zero_le_one.trans hm) _))
        (weightNonneg _)
  have sm : Summable f := by
    apply (summable_prod_of_nonneg hpos).mpr
    exact ⟨fun z => (single z).add (weights.mul_left _),.of_finite⟩
  have total : (∑' v, f v) = (∑ y ∈ S.erase x, W (dist x y)) + n * seriesCost C m := by
    rw [sm.tsum_prod,tsum_fintype,Finset.univ_eq_attach]
    have formula (z : S) : (∑' j, f (z,j)) =
        (if z.val ≠ x then W (dist x z.val) else 0) + seriesCost C m := by
      change (∑' j : Index,
        ((if j = 0 then (if z.val ≠ x then W (dist x z.val) else 0) else 0) +
        (C*power 8 m)*weight j)) = _
      rw [(single z).tsum_add (weights.mul_left (C*power 8 m)),tsum_mul_left]
      simp [seriesCost]
    simp_rw [formula]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_attach,nsmul_eq_mul,hb.1,
      Finset.sum_attach S (fun y => if y ≠ x then W (dist x y) else 0),
      ← Finset.sum_filter,Finset.filter_ne']
  have chooseRep (y : neighbors X x) : ∃ v : S × Index, y.val = v.1.val + X.shift v.2 := by
    obtain ⟨z,hz,j,hj⟩ := y.property.1
    exact ⟨(⟨z,hz⟩,j),hj⟩
  choose e et using chooseRep
  have hi : Function.Injective e := by
    intro y z eq
    exact Subtype.ext ((et y).trans (by rw [eq,← et z]))
  unfold pointedEnergy
  rw [← total]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Summable.tsum_le_tsum_of_inj e hi (fun v _ => hpos v) _ (sum law X x) sm
  intro y
  have h := et y
  unfold f comparison
  by_cases hj : (e y).2 = 0
  · have hzero : X.shift 0 = 0 := by
      rw [Periodic.shift,show (WithLp.toLp 2 (fun i => (((0 : Index) i) : ℝ)) : Point) = 0
        by ext; simp,map_zero]
    rw [hj,hzero,add_zero] at h
    have hne : (e y).1.val ≠ x := h ▸ y.property.2
    rw [h,ite_eq_left hj,ite_eq_left hne]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg he.1.le (Real.rpow_nonneg (zero_le_one.trans hm) _)) (weightNonneg _))
  · rw [ite_eq_right hj,zero_add,h]
    apply decay he hm hj
    exact shifted hn hl (zero_lt_one.trans_le hm) hb
      hx (e y).1.property _

theorem finite (law : Law W) (he : envelope W C)
    (hn : 0 < n) (hl : 0 < l) (hm : 1 ≤ m) (hb : inBox n l S) :
    (Padded.tiled hn hl (zero_lt_one.trans_le hm) hb).energy W ≤
      finiteEnergy W S / n + (n : ℝ) * seriesCost C m / 2 := by
  have h := Finset.sum_le_sum (s := S) (fun x hx => oneRow law he hn hl hm hb x hx)
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hb.1] at h
  change (Padded.tiled hn hl (zero_lt_one.trans_le hm) hb).total W ≤
    (FreeBounds.total S (FreeBounds.kernel W) + n * ((n:ℝ) * seriesCost C m)) / 2 at h
  rw [FreeBounds.twice] at h
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Periodic.energy,show (Padded.tiled hn hl (zero_lt_one.trans_le hm) hb).n = n from hb.1,
    div_le_iff₀ hn']
  apply h.trans
  exact le_of_eq (by field_simp)

end Positive
end Crystal
