-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Estimates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Cut

theorem M_nonneg (K : Cut) : 0 ≤ K.M := by
  unfold M
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) (by norm_num)
  split <;> norm_num

theorem Q_nonneg (K : Cut) (C : Charts) (A : Model) : 0 ≤ K.Q C A := by
  unfold Q
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) (by norm_num)
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem gap_nonneg (K : Cut) (A : Model) : 0 ≤ K.gaps A := by
  refine Finset.sum_nonneg fun x _ => sub_nonneg.mpr ?_
  unfold Model.best
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem bad_nonneg (K : Cut) : 0 ≤ K.bad := Nat.cast_nonneg _

theorem removed_nonneg {K : Cut} {C : Charts} {X : Periodic}
    (h : K.valid C X) : 0 ≤ K.m :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card h.2.2.2.2.1))

theorem population (K : Cut) :
    (K.Y.n : ℝ) = K.m + K.bad + (K.regular.card : ℝ) := by
  have balance : (K.regular.card : ℝ) + K.bad = (K.Z.n : ℝ) := by
    unfold regular bad exceptional Periodic.n
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  unfold m
  linarith only [balance]

theorem split_energy (K : Cut) (A : Model) :
    K.regularEnergy A + K.exceptionalEnergy A = K.Z.total A.W := by
  unfold regularEnergy exceptionalEnergy regular exceptional Periodic.total
  exact Finset.sum_filter_add_sum_filter_not _ _ _

end Cut

namespace Assembly

variable {C : Charts} {A : Model} {c d B p₀ loss : ℝ} {K : Cut} {X : Periodic}

/-- Either the wall interaction pays for itself, or half the bulk gap
of the losing sites pays for all incident edges. -/
theorem wall (h : Pieces C c d B p₀ loss A X K)
    (splitCost : A.W (Real.sqrt 6)/6 + loss ≤ -A.J/12 ∨
      24*(A.W (Real.sqrt 6)/6 + loss + A.J/12) ≤ |A.gF - A.gH|) :
    A.J / 12 * K.M + K.gaps A / 2 ≤
      K.gaps A - (A.W (Real.sqrt 6)/6 + loss)*K.M := by
  rcases splitCost with band | away
  · linarith only [mul_le_mul_of_nonneg_right band K.M_nonneg, K.gap_nonneg A]
  · linarith only [mul_le_mul_of_nonneg_right away K.M_nonneg, h.charge]

theorem exceptional (s : Scales c d B p₀) (h : Pieces C c d B p₀ loss A X K)
    (hp : 0 ≤ A.P) (hs : A.best - A.ref ≤ c) :
    K.bad * A.best + c*K.bad + c*(1+A.P)*K.bad ≤
      K.exceptionalEnergy A + A.P*vCell*K.bad + A.P*d*K.bad := by
  have hc := s.cpos
  have hd := s.reserve
  have aux : A.best + c + c*(1+A.P) ≤ A.ref + 4*c*(1+A.P) := by
    linarith only [hs, hc, mul_nonneg hc.le hp]
  rcases le_or_gt A.P p₀ with low | high
  · have hd' : 0 ≤ d := by linarith only [hd, hc]
    linarith only [h.missing low, mul_le_mul_of_nonneg_right aux K.bad_nonneg,
      mul_nonneg (mul_nonneg hp hd') K.bad_nonneg]
  · have rich : A.best + c + c*(1+A.P) ≤ A.ref + d*A.P/2 := by
      have h1 : 1 ≤ A.P := s.transition.trans high.le
      linarith only [hs, mul_le_mul_of_nonneg_right hd hp,
        mul_le_mul_of_nonneg_left h1 hc.le, hc]
    linarith only [h.deep high, mul_le_mul_of_nonneg_right rich K.bad_nonneg]

theorem deletion (s : Scales c d B p₀) (h : Pieces C c d B p₀ loss A X K)
    (hp : 0 ≤ A.P) (hs : A.best - A.ref ≤ c) :
    K.m * A.best + c*(1+A.P)*K.m ≤ K.Y.total A.W - K.Z.total A.W := by
  have step : A.best + c*(1+A.P) ≤ A.ref + 3*c*(1+A.P) := by
    linarith only [hs, s.cpos, mul_nonneg s.cpos.le hp]
  linarith only [h.pruning, mul_le_mul_of_nonneg_right step (Cut.removed_nonneg h.geometry)]

/-- The quantitative inequality for one cut. -/
theorem bound_of_pieces (s : Scales c d B p₀) (h : Pieces C c d B p₀ loss A X K)
    (pressure : 0 ≤ A.P) (tail : 0 < A.J) (saving : A.best - A.ref ≤ c)
    (pair : A.W (Real.sqrt 6)/6 + loss ≤ -A.J/12 ∨
      24*(A.W (Real.sqrt 6)/6 + loss + A.J/12) ≤ |A.gF - A.gH|) : K.bound C A c := by
  have surface := wall h pair
  have exc := exceptional s h pressure saving
  have prune := deletion s h pressure saving
  have vol := mul_le_mul_of_nonneg_left h.localized pressure
  have weight := mul_le_mul_of_nonneg_right s.small (mul_nonneg tail.le K.M_nonneg)
  have coef : c ≤ 1 := by linarith only [s.small]
  have strain := mul_le_mul_of_nonneg_right coef
    (mul_nonneg (add_nonneg zero_le_one pressure) (K.Q_nonneg C A))
  unfold Cut.bound Cut.excess
  rw [K.population]
  linarith only [K.split_energy A, surface, exc, prune, h.nearFar, vol, weight, strain]

theorem assemble (s : Scales c d B p₀) (e : Estimates C c d B p₀ A)
    (X : Periodic) : ∃ K : Cut, K.valid C X ∧ K.bound C A c := by
  obtain ⟨loss, _, pair, pieces⟩ := e.pieces
  obtain ⟨K,h⟩ := pieces X
  exact ⟨K, h.geometry, bound_of_pieces s h e.pressure e.tail e.saving pair⟩

end Assembly

namespace Cut

variable {K : Cut} {C : Charts} {A : Model} {c : ℝ} {X : Periodic}

/-- Both projections retain the original cut, in particular its pruned sites. -/
theorem wall_projection (hv : K.valid C X) (hc : 0 < c) (hp : 0 ≤ A.P)
    (hb : K.bound C A c) : c * A.J * K.M ≤ K.excess A := by
  have nn := add_nonneg (add_nonneg (removed_nonneg hv) K.bad_nonneg) (K.Q_nonneg C A)
  unfold bound at hb
  linarith only [hb, K.gap_nonneg A, mul_nonneg (mul_nonneg hc.le
    (add_nonneg zero_le_one hp)) nn]

theorem vanishing (hv : K.valid C X) (hc : 0 < c) (hp : 0 ≤ A.P) (hj : 0 < A.J)
    (hb : K.bound C A c) (he : K.excess A ≤ 0) :
    K.m = 0 ∧ K.bad = 0 ∧ K.M = 0 ∧ K.Q C A = 0 := by
  have hw := wall_projection hv hc hp hb
  have hm : K.M = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (hw.trans he) (mul_pos hc hj)) K.M_nonneg
  have hq : K.m + K.bad + K.Q C A ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (mul_pos hc (add_pos_of_pos_of_nonneg zero_lt_one hp))
    unfold bound at hb
    rw [hm, mul_zero] at hb
    linarith only [he,hb,K.gap_nonneg A]
  have a := removed_nonneg hv
  have b := K.bad_nonneg
  have q := K.Q_nonneg C A
  exact ⟨by linarith only [a,b,q,hq], by linarith only [a,b,q,hq],
    hm, by linarith only [a,b,q,hq]⟩

end Cut

end Crystal
