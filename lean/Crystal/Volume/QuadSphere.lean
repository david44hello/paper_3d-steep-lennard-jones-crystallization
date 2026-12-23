-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialCone
import Mathlib

/-!
# Connected sets on the sphere

The sphere without finitely many points is connected. Components of the complement of a closed
set are open, and their frontier lies in this set.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module Filter Topology
open scoped Classical

theorem finrank_point : finrank ℝ Point = 2 + 1 := by simp

/-- The sphere without finitely many points is connected. -/
theorem finite_compl_preconnected {V : Set Sphere} (fin : V.Finite) : IsPreconnected Vᶜ := by
  have : Fact (finrank ℝ Point = 2 + 1) := ⟨finrank_point⟩
  have rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have rank' : 1 < Module.rank ℝ Point := by
      rw [← finrank_eq_rank, finrank_point]
      norm_num
    have : PreconnectedSpace Sphere :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank' (0 : Point) 1)
    rw [Set.compl_empty]
    exact isPreconnected_univ
  set φ := stereographic' 2 v with hφ
  have source : φ.source = {v}ᶜ := stereographic'_source v
  have target : φ.target = Set.univ := stereographic'_target v
  have plane : IsPreconnected (φ '' (V \ {v}))ᶜ :=
    ((fin.sdiff.image φ).countable.isPathConnected_compl_of_one_lt_rank
      rank).isConnected.isPreconnected
  have image : Vᶜ = φ.symm '' (φ '' (V \ {v}))ᶜ := by
    ext x
    constructor
    · intro hx
      have hxs : x ∈ φ.source := by
        rw [source]
        rintro rfl
        exact hx hv
      refine ⟨φ x, ?_, φ.left_inv hxs⟩
      rintro ⟨w, ⟨hw, ne⟩, eq⟩
      have hws : w ∈ φ.source := by
        rw [source]
        exact ne
      exact hx (φ.injOn hws hxs eq ▸ hw)
    · rintro ⟨z, hz, rfl⟩ mem
      have hzt : z ∈ φ.target := by
        rw [target]
        trivial
      have off : φ.symm z ∈ φ.source := φ.map_target hzt
      rw [source] at off
      exact hz ⟨_, ⟨mem, off⟩, φ.right_inv hzt⟩
  rw [image]
  refine plane.image _ (φ.continuousOn_symm.mono ?_)
  rw [target]
  exact Set.subset_univ _

theorem sphere_locallyConnected : LocallyConnectedSpace Sphere := by
  have : Fact (finrank ℝ Point = 2 + 1) := ⟨finrank_point⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Sphere

/-- Components of the complement of a closed set are open. -/
theorem component_open {W : Set Sphere} (closed : IsClosed W) (u : Sphere) :
    IsOpen (connectedComponentIn Wᶜ u) := by
  have := sphere_locallyConnected
  exact closed.isOpen_compl.connectedComponentIn

/-- The frontier of such a component lies in the closed set. -/
theorem component_frontier {W : Set Sphere} (closed : IsClosed W) {u : Sphere} (hu : u ∉ W) :
    frontier (connectedComponentIn Wᶜ u) ⊆ W := by
  intro z ⟨hz, not⟩
  by_contra off
  rw [(component_open closed u).interior_eq] at not
  set C := connectedComponentIn Wᶜ u with hC
  have conn : IsPreconnected (insert z C) :=
    isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset hz subset_closure)
  have sub : insert z C ⊆ Wᶜ := Set.insert_subset off (connectedComponentIn_subset _ _)
  exact not (conn.subset_connectedComponentIn (Set.mem_insert_of_mem _ (mem_connectedComponentIn hu))
    sub (Set.mem_insert _ _))

/-- A point of the sphere is a limit of the radial projections along a segment starting there. -/
theorem mem_closure_of_segment {A : Set Sphere} {x : Sphere} {p : Point}
    (ne : ∀ s : ℝ, 0 < s → x.val + s • p ≠ 0)
    (mem : ∀ s : ℝ, ∀ hs : 0 < s, ray (x.val + s • p) (ne s hs) ∈ A) : x ∈ closure A := by
  have one : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [closure_subtype]
  have path : Tendsto (fun s : ℝ => x.val + s • p) (𝓝[>] 0) (𝓝 x.val) := by
    have : Continuous fun s : ℝ => x.val + s • p := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have scaled : Tendsto (fun s : ℝ => ‖x.val + s • p‖⁻¹ • (x.val + s • p)) (𝓝[>] 0) (𝓝 x.val) := by
    have := (path.norm.inv₀ (by rw [one]; exact one_ne_zero)).smul path
    rwa [one, inv_one, one_smul] at this
  refine mem_closure_of_tendsto scaled ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ⟨_, mem s hs, rfl⟩

end Crystal.Volume
