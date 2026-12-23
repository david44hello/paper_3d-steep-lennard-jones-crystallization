-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs
public import Crystal.Defs.Contacts
import Crystal.Proofs.Compact
import Mathlib.Tactic

/-!
# The number of near neighbours

Thirteen separated points cannot all lie close to the unit sphere. This follows from the kissing
number by compactness.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace Degree

/-- Thirteen points outside the open unit ball with mutual distances at least one have total
length more than thirteen. -/
theorem sum_gt (kiss : Geo.Kiss12) {u : Fin 13 → Point} (low : ∀ i, 1 ≤ ‖u i‖)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (u i) (u j)) : 13 < ∑ i, ‖u i‖ := by
  by_contra h
  have sum : ∑ i, (‖u i‖ - 1) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      linarith only [not_lt.mp h]
    · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (low i)
  have unit (i : Fin 13) : ‖u i‖ = 1 := sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (low i)).mp sum i
      (Finset.mem_univ i))
  have inj : Function.Injective u := by
    intro i j e
    by_contra ne
    have := sep i j ne
    rw [e, dist_self] at this
    linarith only [this]
  have card := kiss (Finset.univ.image u) (by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact unit i) (by
    intro v hv w hw ne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact sep i j fun e => ne (congrArg u e))
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at card
  exact absurd card (by norm_num)

/-- Among thirteen such points one stays away from the unit sphere, uniformly. -/
theorem gap (kiss : Geo.Kiss12) : ∃ δ₀ > 0, ∀ v : Fin 13 → Point, (∀ i, 1 ≤ ‖v i‖) →
    (∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)) → ∃ i, 1 + δ₀ < ‖v i‖ := by
  let A : Set Point := Metric.closedBall 0 2 ∩ {v | 1 ≤ ‖v‖}
  have hA : IsCompact A :=
    (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)
  have comp := CompactPairs.compact (n := 13) (δ := 1) hA
  have inside (v : Fin 13 → Point) (low : ∀ i, 1 ≤ ‖v i‖)
      (sep : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j)) (up : ∀ i, ‖v i‖ ≤ 2) :
      v ∈ CompactPairs.domain 13 A 1 :=
    ⟨fun i _ => ⟨mem_closedBall_zero_iff.mpr (up i), low i⟩, sep⟩
  rcases (CompactPairs.domain 13 A 1).eq_empty_or_nonempty with empty | ne
  · refine ⟨1, one_pos, fun v low sep => ?_⟩
    by_contra h
    push Not at h
    have := inside v low sep fun i => (h i).trans (by norm_num)
    rw [empty] at this
    exact this
  · obtain ⟨u, hu, least⟩ := comp.exists_isMinOn ne
      (f := fun v : Fin 13 → Point => ∑ i, ‖v i‖)
      (continuous_finsetSum _ fun i _ => (continuous_apply i).norm).continuousOn
    have big := sum_gt kiss (fun i => (hu.1 i (Set.mem_univ i)).2) hu.2
    set m := ∑ i, ‖u i‖ with hm
    refine ⟨min 1 ((m - 13) / 26), lt_min one_pos (by linarith only [big]),
      fun v low sep => ?_⟩
    by_contra h
    push Not at h
    have b₁ := min_le_left 1 ((m - 13) / 26)
    have b₂ := min_le_right 1 ((m - 13) / 26)
    have le : m ≤ ∑ i, ‖v i‖ :=
      least (inside v low sep fun i => (h i).trans (by linarith only [b₁]))
    have up : ∑ i, ‖v i‖ ≤ ∑ _i : Fin 13, (1 + (m - 13) / 26) :=
      Finset.sum_le_sum fun i _ => (h i).trans (by linarith only [b₂])
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at up
    push_cast at up
    linarith only [le, up, big]

end Degree

/-- At most twelve near neighbours, from the kissing number twelve. -/
theorem degree (kiss : Geo.Kiss12) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S : Set Point,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → ∀ x ∈ S,
      {y | y ∈ S ∧ y ≠ x ∧ dist x y ≤ 1 + δ}.ncard ≤ 12 := by
  obtain ⟨δ₀, pos, gap⟩ := Degree.gap kiss
  refine ⟨δ₀, pos, fun δ _ hδ S sep x hx => ?_⟩
  by_contra many
  obtain ⟨T, sub, card⟩ := Set.exists_subset_card_eq
    (show 13 ≤ {y | y ∈ S ∧ y ≠ x ∧ dist x y ≤ 1 + δ}.ncard by omega)
  have fin : T.Finite := Set.finite_of_ncard_pos (by omega)
  have card' : fin.toFinset.card = 13 := by rw [← Set.ncard_eq_toFinset_card T fin, card]
  let e := (Finset.equivFinOfCardEq card').symm
  have mem (i : Fin 13) : (e i : Point) ∈ S ∧ (e i : Point) ≠ x ∧ dist x (e i) ≤ 1 + δ :=
    sub (fin.mem_toFinset.mp (e i).property)
  obtain ⟨i, hi⟩ := gap (fun i => (e i : Point) - x)
    (fun i => by
      rw [← dist_eq_norm]
      exact sep _ (mem i).1 _ hx (mem i).2.1)
    (fun i j ne => by
      rw [dist_sub_right]
      exact sep _ (mem i).1 _ (mem j).1 fun h => ne (e.injective (Subtype.ext h)))
  rw [← dist_eq_norm, dist_comm] at hi
  linarith only [hi, (mem i).2.2, hδ]

end Crystal.Defect
