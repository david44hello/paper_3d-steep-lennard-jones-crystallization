-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuarterVolume
import Mathlib

/-!
# The transfers of a simplex have sum zero

The Voronoi parts of a simplex fill it up to a null set, the scores of its vertices have the same
sum as the analytic scores, and the analytic Voronoi volumes add up to the volume. The solid angles
cancel.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory
open scoped Classical ENNReal

/-! ### The Voronoi parts -/

theorem simplexCell_measurable (S : Finset Point) (v : Point) :
    MeasurableSet (Index.simplexCell id S v) := by
  have eq : Index.simplexCell id S v = convexHull ℝ (S : Set Point) ∩
      ⋂ w ∈ S.erase v, {x : Point | dist x v < dist x w} := by
    ext x
    simp only [Index.simplexCell, Set.image_id]
    simp only [id_eq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase,
      and_imp]
    refine and_congr_right fun _ => ⟨fun h w ne hw => ?_, fun h w hw ne => ?_⟩
    · exact h w hw ne
    · exact h w ne hw
  rw [eq]
  refine (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet.inter ?_
  exact Finset.measurableSet_biInter _ fun w _ => measurableSet_lt (by fun_prop) (by fun_prop)

/-- The volumes of the Voronoi parts add up to the volume of the simplex. -/
theorem simplexCell_sum {S : Finset Point} (hS : S.Nonempty) :
    ∑ v ∈ S, (volume (Index.simplexCell id S v)).toReal =
      (volume (convexHull ℝ (S : Set Point))).toReal := by
  rw [← ENNReal.toReal_sum fun v _ => cell_volume_ne_top S v]
  congr 1
  refine le_antisymm ?_ (hull_volume_le S hS)
  have disj : Set.PairwiseDisjoint (↑S : Set Point) (Index.simplexCell id S) := by
    intro v hv w hw ne
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact lt_asymm (hx.2 w hw ne.symm) (hx'.2 v hv ne)
  rw [← measure_biUnion_finset disj fun v _ => simplexCell_measurable S v]
  refine measure_mono (Set.iUnion₂_subset fun v _ x hx => ?_)
  have := hx.1
  rwa [Set.image_id] at this

/-! ### The involution of a strict quarter -/

/-- The only long edge of a strict quarter is its diagonal. -/
theorem long_iff {Λ : Set Point} {a b : Point} {S : Finset Point} (h : QuarterAlong Λ a b S)
    {i j : Point} (hi : i ∈ S) (hj : j ∈ S) :
    ({i, j} : Finset Point) ∈ (index Λ).long ↔ ({i, j} : Finset Point) = {a, b} := by
  constructor
  · rintro ⟨v, -, w, -, eq, long⟩
    by_contra ne
    have mem {x : Point} (hx : x ∈ ({v, w} : Finset Point)) : x ∈ S := by
      rw [← eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [eq] at ne
    exact absurd (h.2.2.2.2.2 v (mem (by simp)) w (mem (by simp)) ne) (not_le.mpr long.1)
  · intro eq
    exact ⟨a, h.1 h.2.2.1, b, h.1 h.2.2.2.1, eq, h.2.2.2.2.1⟩

theorem diagonal_ne {Λ : Set Point} {a b : Point} {S : Finset Point}
    (h : QuarterAlong Λ a b S) : a ≠ b := by
  rintro rfl
  have := h.2.2.2.2.1.1
  rw [dist_self] at this
  unfold t₀ at this
  norm_num at this

/-- The involution exchanges the ends of the diagonal and fixes the other vertices. -/
theorem opposite_swap {Λ : Set Point} {a b : Point} {S : Finset Point} (h : QuarterAlong Λ a b S)
    {i : Point} (hi : i ∈ S) : (index Λ).opposite S i = Equiv.swap a b i := by
  have ne := diagonal_ne h
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  unfold Index.opposite
  split_ifs with ex
  · obtain ⟨hj, long⟩ := ex.choose_spec
    have eq := (long_iff h hi hj).mp (by convert long)
    generalize ex.choose = j at eq
    have hi' : i ∈ ({a, b} : Finset Point) := by rw [← eq]; simp
    have ha' : a ∈ ({i, j} : Finset Point) := by rw [eq]; simp
    have hb' : b ∈ ({i, j} : Finset Point) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ha' hb'
    rcases hi' with rfl | rfl
    · rw [Equiv.swap_apply_left]
      exact (hb'.resolve_left ne.symm).symm
    · rw [Equiv.swap_apply_right]
      exact (ha'.resolve_left ne).symm
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl
      exact ex ⟨b, hb, by convert (long_iff h ha hb).mpr rfl⟩
    · rintro rfl
      exact ex ⟨a, ha, by convert (long_iff h hb ha).mpr (Finset.pair_comm _ _)⟩

/-- The involution does not change a sum over the vertices. -/
theorem sum_opposite {Λ : Set Point} {S : Finset Point} (h : StrictQuarter Λ S) (g : Point → ℝ) :
    ∑ i ∈ S, g ((index Λ).opposite S i) = ∑ i ∈ S, g i := by
  obtain ⟨a, b, h⟩ := h
  refine (Finset.sum_congr rfl fun i hi => by rw [opposite_swap h hi]).trans ?_
  have mem (i : Point) (hi : i ∈ S) : Equiv.swap a b i ∈ S := by
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact h.2.2.2.1
    · exact h.2.2.1
    · exact hi
  refine Finset.sum_equiv (Equiv.swap a b) (fun i => ⟨mem i, fun hi => ?_⟩) fun _ _ => rfl
  have := mem _ hi
  rwa [Equiv.swap_apply_self] at this

/-! ### The scores -/

/-- In every context the scores of the vertices have the same sum as the analytic scores. -/
theorem simplexScore_sum (Λ : Set Point) {S : Finset Point} (card : S.card = 4) :
    ∑ i ∈ S, (index Λ).simplexScore id S i = ∑ i ∈ S, sVor S i := by
  have flat : ∑ _i ∈ S, compression S = ∑ i ∈ S, sVor S i := by
    rw [Finset.sum_const, card, nsmul_eq_mul]
    unfold compression
    push_cast
    ring
  unfold Index.simplexScore
  simp only [Finset.image_id, id_eq]
  by_cases quarter : S ∈ (index Λ).quarter
  · have full := sum_opposite quarter (sVor S)
    have cut := sum_opposite quarter (sVor₀ S)
    simp only [quarter, ↓reduceIte]
    split_ifs
    · exact flat
    · rw [Finset.sum_add_distrib, flat, ← Finset.sum_div, Finset.sum_sub_distrib, cut]
      ring
    · rfl
    · rw [← Finset.sum_div, Finset.sum_add_distrib, full]
      ring
    · rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, full, cut]
      ring
  · simp only [quarter, ↓reduceIte]
    split_ifs
    · exact flat
    · rfl

/-! ### The analytic volumes -/

/-- The faces of a simplex with edges between 2 and √8 have positive area. -/
theorem heron_pos {x y z : ℝ} (hx : 2 ≤ x ∧ x ≤ Real.sqrt 8) (hy : 2 ≤ y ∧ y ≤ Real.sqrt 8)
    (hz : 2 ≤ z ∧ z ≤ Real.sqrt 8) : 0 < heron (x ^ 2) (y ^ 2) (z ^ 2) := by
  have root : Real.sqrt 8 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have eq : heron (x ^ 2) (y ^ 2) (z ^ 2) =
      (x + y + z) * (y + z - x) * (x + z - y) * (x + y - z) := by
    unfold heron
    ring
  rw [eq]
  have h₀ : 0 < x + y + z := by linarith only [hx.1, hy.1, hz.1]
  have h₁ : 0 < y + z - x := by linarith only [hx.2, hy.1, hz.1, root]
  have h₂ : 0 < x + z - y := by linarith only [hx.1, hy.2, hz.1, root]
  have h₃ : 0 < x + y - z := by linarith only [hx.1, hy.1, hz.2, root]
  positivity

/-- The signed volumes vanish for a flat simplex. -/
theorem rogers_flat {v p q r : Point} (h : Real.sqrt (gram (edges v p q r)) = 0) :
    rogers v p q r = 0 := by
  have root : Real.sqrt (Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2)
      (dist p r ^ 2) (dist p q ^ 2)) = 0 := h
  unfold rogers
  rw [root, mul_zero, div_zero]

theorem volAnalytic_flat {S : Finset Point} (card : S.card = 4)
    (h : (volume (convexHull ℝ (S : Set Point))).toReal = 0) {v : Point} (hv : v ∈ S) :
    volAnalytic S v = 0 := by
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq =>
    Finset.sum_eq_zero fun r hr => rogers_flat ?_
  have eq : ({v, p, q, r} : Finset Point) = S := by
    have last : (((S.erase v).erase p).erase q) = {r} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) ?_).symm
      rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hv,
        card, Finset.card_singleton]
    rw [← last, Finset.insert_erase hq, Finset.insert_erase hp, Finset.insert_erase hv]
  rw [← eq, hull_volume] at h
  linarith only [h]

/-- The analytic Voronoi volumes of a simplex of the Q-system add up to its volume. -/
theorem volAnalytic_total {Λ : Set Point} (pack : Packing Λ) {S : Finset Point}
    (h : QSystem Λ S) :
    ∑ v ∈ S, volAnalytic S v = (volume (convexHull ℝ (S : Set Point))).toReal := by
  obtain ⟨sub, card, high⟩ := QSystem.basic h
  by_cases flat : (volume (convexHull ℝ (S : Set Point))).toReal = 0
  · rw [flat]
    exact Finset.sum_eq_zero fun v hv => volAnalytic_flat card flat hv
  · obtain ⟨v, p, q, r, vp, vq, vr, pq, pr, qr, rfl⟩ := Finset.card_eq_four.mp card
    have range {x y : Point} (hx : x ∈ ({v, p, q, r} : Finset Point))
        (hy : y ∈ ({v, p, q, r} : Finset Point)) (ne : x ≠ y) :
        2 ≤ dist x y ∧ dist x y ≤ Real.sqrt 8 :=
      ⟨not_lt.mp fun lt => ne (pack x (sub hx) y (sub hy) lt), high x hx y hy⟩
    have e₀ := range (by simp) (by simp) vp
    have e₁ := range (by simp) (by simp) vq
    have e₂ := range (by simp) (by simp) vr
    have e₃ := range (by simp) (by simp) qr
    have e₄ := range (by simp) (by simp) pr
    have e₅ := range (by simp) (by simp) pq
    rw [hull_volume] at flat ⊢
    refine volAnalytic_sum card ⟨?_, (heron_pos e₀ e₁ e₅).ne', (heron_pos e₀ e₂ e₄).ne',
      (heron_pos e₁ e₂ e₃).ne', (heron_pos e₅ e₄ e₃).ne'⟩
    by_contra neg
    exact flat (by rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp neg), zero_div])

/-! ### The balance -/

/-- The transfers of a simplex of the Q-system of a saturated packing have sum zero. -/
theorem transferBalance : TransferBalance := by
  intro Λ sat S hS
  have card := (QSystem.basic hS).2.1
  have cells := simplexCell_sum (Finset.card_pos.mp (by rw [card]; norm_num) : S.Nonempty)
  have score := simplexScore_sum Λ card
  have total := volAnalytic_total sat.1 hS
  have hd := δoct_pos.ne'
  have split : ∑ v ∈ S, sVor S v = 4 * (-δoct * ∑ v ∈ S, volAnalytic S v +
      (∑ v ∈ S, sol (convexHull ℝ (S : Set Point)) v) / 3) := by
    unfold sVor
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  unfold Index.transfer
  simp only [Set.image_id]
  simp only [id_eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.sum_div, cells, score, split, total]
  field_simp
  ring

end Crystal.Volume
