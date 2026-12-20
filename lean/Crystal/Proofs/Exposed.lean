-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Projection

/-- A regular site's entire closed unit ball is covered by open unit balls.
This formulation also applies to a single copy of a cluster in a large cell. -/
def sheltered (S I : Finset Point) : Prop :=
  ∀ x ∈ S, x ∉ I → ∀ z, dist z x ≤ 1 → ∃ y ∈ S, dist z y < 1

/-- Maximize the remaining coordinate in a line section of the union of
closed balls. The maximizing point cannot lie in any open ball. -/
theorem face {S I : Finset Point} (h : sheltered S I) (i j k : Fin 3)
    (hik : i ≠ k) (hjk : j ≠ k) : shadow S I i j := by
  intro x hx
  let U := ⋃ y ∈ S, Metric.closedBall y 1
  let A := U ∩ {z : Point | z i = x i} ∩ {z : Point | z j = x j}
  have compactU : IsCompact U := S.isCompact_biUnion fun y _ => isCompact_closedBall y _
  have compactA : IsCompact A := (compactU.inter_right
    (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const)).inter_right
    (isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const)
  have hx' : x ∈ A :=
    ⟨⟨Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall_self (by norm_num)⟩, rfl⟩, rfl⟩
  obtain ⟨z, hz, maxZ⟩ := compactA.exists_isMaxOn ⟨x, hx'⟩
    (PiLp.continuous_apply 2 _ k).continuousOn
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz.1.1
  have hdist := Metric.mem_closedBall.mp hzy
  have hI : y ∈ I := by
    by_contra hn
    obtain ⟨u, hu, hzu⟩ := h y hy hn z hdist
    let t := 1 - dist z u
    have ht : 0 < t := sub_pos.mpr hzu
    let v : Point := PiLp.single 2 k t
    have hv : dist (z + v) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left]
      simp [v, Real.norm_of_nonneg ht.le]
    have hd : dist (z + v) u ≤ 1 := by
      exact (dist_triangle _ z _).trans (by rw [hv, sub_add_cancel])
    have hi : (z+v) i = x i := by
      change z i + v i = x i
      simp [v, hik, show z i = x i from hz.1.2]
    have hj : (z+v) j = x j := by
      change z j + v j = x j
      simp [v, hjk, show z j = x j from hz.2]
    have ht' : z + v ∈ A :=
      ⟨⟨Set.mem_iUnion₂.mpr ⟨u, hu, Metric.mem_closedBall.mpr hd⟩, hi⟩, hj⟩
    have le : z k + v k ≤ z k := maxZ ht'
    have hk : v k = t := by simp [v]
    linarith
  refine ⟨y, hI, ?_, ?_⟩
  · rw [← show z i = x i from hz.1.2]
    exact (PiLp.dist_apply_le z y i).trans hdist
  · rw [← show z j = x j from hz.2]
    exact (PiLp.dist_apply_le z y j).trans hdist

theorem exposedCount {S I : Finset Point} (sep : CompactPairs.spaced S (1/2))
    (h : sheltered S I) : areaScale S.card ≤ 121 * I.card :=
  surface sep (face h 0 1 2 (by decide) (by decide))
    (face h 0 2 1 (by decide) (by decide)) (face h 1 2 0 (by decide) (by decide))

end Projection
end Crystal
