-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Regions
import Mathlib

/-!
# Spherical triangles

The triangle spanned by a basis of space is the set of unit vectors with nonnegative coordinates.
Its interior and its complement are connected, and its boundary consists of three arcs.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module
open scoped Classical

variable (b : Basis (Fin 3) ℝ Point)

/-- The open triangle spanned by a basis. -/
def openTri : Set Sphere := {e | ∀ m, 0 < b.coord m e.val}

/-- The closed triangle spanned by a basis. -/
def closedTri : Set Sphere := {e | ∀ m, 0 ≤ b.coord m e.val}

/-- The three sides of the triangle. -/
def sides : Set Sphere := arc (b 0) (b 1) ∪ arc (b 1) (b 2) ∪ arc (b 2) (b 0)

theorem coord_continuous (m : Fin 3) : Continuous fun x : Point => b.coord m x :=
  (b.coord m).continuous_of_finiteDimensional

theorem isOpen_openTri : IsOpen (openTri b) := by
  have : openTri b = ⋂ m, {e : Sphere | 0 < b.coord m e.val} := by
    ext e
    simp [openTri]
  rw [this]
  exact isOpen_iInter_of_finite fun m =>
    isOpen_lt continuous_const ((coord_continuous b m).comp continuous_subtype_val)

theorem isClosed_closedTri : IsClosed (closedTri b) := by
  have : closedTri b = ⋂ m, {e : Sphere | 0 ≤ b.coord m e.val} := by
    ext e
    simp [closedTri]
  rw [this]
  exact isClosed_iInter fun m =>
    isClosed_le continuous_const ((coord_continuous b m).comp continuous_subtype_val)

theorem openTri_subset : openTri b ⊆ closedTri b := fun _ he m => (he m).le

theorem expand (x : Point) : x = b.coord 0 x • b 0 + b.coord 1 x • b 1 + b.coord 2 x • b 2 := by
  have := b.sum_repr x
  rw [Fin.sum_univ_three] at this
  exact this.symm

theorem coord_combination (α β γ : ℝ) :
    b.coord 0 (α • b 0 + β • b 1 + γ • b 2) = α ∧
      b.coord 1 (α • b 0 + β • b 1 + γ • b 2) = β ∧
        b.coord 2 (α • b 0 + β • b 1 + γ • b 2) = γ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- A point of the closed triangle is interior or lies on a side. -/
theorem closedTri_subset : closedTri b ⊆ openTri b ∪ sides b := by
  intro e he
  by_cases inner : ∀ m, 0 < b.coord m e.val
  · exact Or.inl inner
  · right
    obtain ⟨m, hm⟩ := not_forall.mp inner
    have zero : b.coord m e.val = 0 := le_antisymm (not_lt.mp hm) (he m)
    have eq := expand b e.val
    fin_cases m
    · exact Or.inl (Or.inr ⟨_, _, he 1, he 2, by
        simp only [Fin.zero_eta] at zero
        rwa [zero, zero_smul, zero_add] at eq⟩)
    · exact Or.inr ⟨_, _, he 2, he 0, by
        simp only [Fin.mk_one] at zero
        rw [zero, zero_smul, add_zero, add_comm] at eq
        exact eq⟩
    · exact Or.inl (Or.inl ⟨_, _, he 0, he 1, by
        simp only [Fin.reduceFinMk] at zero
        rwa [zero, zero_smul, add_zero] at eq⟩)

theorem sides_subset : sides b ⊆ closedTri b \ openTri b := by
  have key {e : Sphere} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
      (zero : α = 0 ∨ β = 0 ∨ γ = 0) (eq : e.val = α • b 0 + β • b 1 + γ • b 2) :
      e ∈ closedTri b \ openTri b := by
    obtain ⟨h₀, h₁, h₂⟩ := coord_combination b α β γ
    rw [← eq] at h₀ h₁ h₂
    refine ⟨fun m => ?_, fun h => ?_⟩
    · fin_cases m
      · exact hα.trans_eq h₀.symm
      · exact hβ.trans_eq h₁.symm
      · exact hγ.trans_eq h₂.symm
    · rcases zero with z | z | z
      · exact (h 0).ne' (h₀.trans z)
      · exact (h 1).ne' (h₁.trans z)
      · exact (h 2).ne' (h₂.trans z)
  rintro e ((⟨p, q, hp, hq, eq⟩ | ⟨p, q, hp, hq, eq⟩) | ⟨p, q, hp, hq, eq⟩)
  · exact key hp hq le_rfl (Or.inr (Or.inr rfl)) (by rw [eq, zero_smul, add_zero])
  · exact key le_rfl hp hq (Or.inl rfl) (by rw [eq, zero_smul, zero_add])
  · exact key hq le_rfl hp (Or.inr (Or.inl rfl)) (by rw [eq, zero_smul, add_zero, add_comm])

/-! ### Radial projection -/

/-- The radial projection of a nonzero vector. -/
def ray (x : Point) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem ray_coord (m : Fin 3) (x : Point) (hx : x ≠ 0) :
    b.coord m (ray x hx).val = ‖x‖⁻¹ * b.coord m x := by
  simp [ray]

theorem inv_norm_pos {x : Point} (hx : x ≠ 0) : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)

/-- The trace on the sphere of a convex cone without the origin is connected. -/
theorem trace_preconnected {U : Set Point} (convex : Convex ℝ U) (zero : (0 : Point) ∉ U)
    (scale : ∀ x ∈ U, ∀ s : ℝ, 0 < s → s • x ∈ U) :
    IsPreconnected {e : Sphere | e.val ∈ U} := by
  have ne (x : U) : x.val ≠ 0 := fun h => zero (h ▸ x.2)
  have cont : Continuous fun x : U => ray x.val (ne x) := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne x)).smul
      continuous_subtype_val
  have image : {e : Sphere | e.val ∈ U} = Set.range fun x : U => ray x.val (ne x) := by
    ext e
    constructor
    · intro he
      refine ⟨⟨e.val, he⟩, Subtype.ext ?_⟩
      have : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
      simp [ray, this]
    · rintro ⟨x, rfl⟩
      exact scale x.val x.2 _ (inv_norm_pos (ne x))
  rw [image]
  have : PreconnectedSpace U := Subtype.preconnectedSpace convex.isPreconnected
  exact isPreconnected_range cont

theorem openTri_preconnected : IsPreconnected (openTri b) := by
  refine trace_preconnected (U := {x | ∀ m, 0 < b.coord m x}) ?_ ?_ ?_
  · intro x hx y hy s t hs ht hst m
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith only [hst]
      linarith only [hy m]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs (hx m)) (mul_nonneg ht (hy m).le)
  · intro h
    simp at h
  · intro x hx s hs m
    rw [map_smul, smul_eq_mul]
    exact mul_pos hs (hx m)

/-- The complement of a closed triangle is the union of three overlapping half spheres. -/
theorem outside_preconnected : IsPreconnected (closedTri b)ᶜ := by
  have eq : (closedTri b)ᶜ = ⋃ m, {e : Sphere | e.val ∈ {x : Point | b.coord m x < 0}} := by
    ext e
    simp [closedTri]
  rw [eq]
  refine isPreconnected_iUnion ?_ fun m => trace_preconnected ?_ ?_ ?_
  · have h : ∀ m, b.coord m (-(b 0 + b 1 + b 2)) = -1 := by
      intro m
      fin_cases m <;> simp
    have ne : -(b 0 + b 1 + b 2) ≠ 0 := by
      intro zero
      have := h 0
      rw [zero, map_zero] at this
      norm_num at this
    refine ⟨ray _ ne, Set.mem_iInter.mpr fun m => ?_⟩
    change b.coord m (ray _ ne).val < 0
    rw [ray_coord, h]
    linarith only [inv_norm_pos ne]
  · exact convex_halfSpace_lt (b.coord m).isLinear 0
  · simp
  · intro x hx s hs
    change b.coord m (s • x) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hs hx

/-! ### Connected sets that avoid the sides -/

/-- A connected set that avoids the sides lies inside or outside. -/
theorem inside_or_outside {C : Set Sphere} (conn : IsPreconnected C)
    (avoid : Disjoint C (sides b)) : C ⊆ openTri b ∨ C ⊆ (closedTri b)ᶜ := by
  refine IsPreconnected.subset_or_subset (isOpen_openTri b) (isClosed_closedTri b).isOpen_compl
    ?_ ?_ conn
  · exact Set.disjoint_left.mpr fun e he not => not (openTri_subset b he)
  · intro e he
    by_cases h : e ∈ closedTri b
    · rcases closedTri_subset b h with h | h
      · exact Or.inl h
      · exact absurd h (Set.disjoint_left.mp avoid he)
    · exact Or.inr h

/-- A connected set that meets a set and avoids its frontier lies in it. -/
theorem subset_of_frontier {T R : Set Sphere} (conn : IsPreconnected T)
    (meet : (T ∩ R).Nonempty) (avoid : Disjoint T (frontier R)) : T ⊆ R := by
  have cover : T ⊆ interior R ∪ (closure R)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure R
    · exact Or.inl (not_not.mp fun not => Set.disjoint_left.mp avoid hx ⟨h, not⟩)
    · exact Or.inr h
  have split : Disjoint (interior R) (closure R)ᶜ :=
    Set.disjoint_left.mpr fun x hx not => not (subset_closure (interior_subset hx))
  rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl split
    cover conn with h | h
  · exact h.trans interior_subset
  · obtain ⟨x, hx, hR⟩ := meet
    exact absurd (subset_closure hR) (h hx)

/-- If the frontier of the closure of a set inside the triangle consists of the sides, then this
closure is the closed triangle. -/
theorem closure_inside {C : Set Sphere} (nonempty : C.Nonempty) (inside : C ⊆ openTri b)
    (front : frontier (closure C) = sides b) : closure C = closedTri b := by
  refine (closure_minimal (inside.trans (openTri_subset b)) (isClosed_closedTri b)).antisymm ?_
  have fill : openTri b ⊆ closure C := by
    obtain ⟨x, hx⟩ := nonempty
    refine subset_of_frontier (openTri_preconnected b) ⟨x, inside hx, subset_closure hx⟩ ?_
    rw [front]
    exact Set.disjoint_left.mpr fun e he hs => (sides_subset b hs).2 he
  refine (closedTri_subset b).trans (Set.union_subset fill ?_)
  rw [← front]
  exact isClosed_closure.frontier_subset

/-- If it lies outside, then the closure contains the whole complement. -/
theorem closure_outside {C : Set Sphere} (nonempty : C.Nonempty) (outside : C ⊆ (closedTri b)ᶜ)
    (front : frontier (closure C) = sides b) : (closedTri b)ᶜ ⊆ closure C := by
  obtain ⟨x, hx⟩ := nonempty
  refine subset_of_frontier (outside_preconnected b) ⟨x, outside hx, subset_closure hx⟩ ?_
  rw [front]
  exact Set.disjoint_left.mpr fun e he hs => he (sides_subset b hs).1

/-- A set that is dense outside one triangle cannot be connected and avoid the sides of a
second one. -/
theorem not_dense_outside {C : Set Sphere} {b' : Basis (Fin 3) ℝ Point}
    (conn : IsPreconnected C) (avoid : Disjoint C (sides b')) (dense : (closedTri b)ᶜ ⊆ closure C)
    {k m : Fin 3} (vertex : b.coord k (b' m) < 0) {d : Point} {k₁ k₂ : Fin 3}
    (h₁ : b.coord k₁ d < 0) (h₂ : b'.coord k₂ d < 0) : False := by
  have out := (isClosed_closedTri b).isOpen_compl
  have meets {V : Set Sphere} (hV : IsOpen V) {e : Sphere} (he : e ∈ V) (he' : e ∉ closedTri b) :
      (V ∩ C).Nonempty :=
    mem_closure_iff.mp (dense he') V hV he
  -- a point inside the second triangle and outside the first
  obtain ⟨s, hs, small⟩ : ∃ s : ℝ, 0 < s ∧
      b.coord k (b' m) + s * b.coord k (b' 0 + b' 1 + b' 2) < 0 := by
    set u := b.coord k (b' m)
    set T := b.coord k (b' 0 + b' 1 + b' 2)
    refine ⟨-u / (2 * (|T| + 1)), by
      have := abs_nonneg T
      exact div_pos (neg_pos.mpr vertex) (by linarith only [this]), ?_⟩
    have pos : 0 < 2 * (|T| + 1) := by
      have := abs_nonneg T
      linarith only [this]
    have bound : -u / (2 * (|T| + 1)) * T ≤ -u / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ pos two_pos]
      have := le_abs_self T
      nlinarith only [this, vertex]
    linarith only [bound, vertex]
  set p := b' m + s • (b' 0 + b' 1 + b' 2) with hp
  have inside : ∀ n, 0 < b'.coord n p := by
    intro n
    have one : b'.coord n (b' 0 + b' 1 + b' 2) = 1 := by
      fin_cases n <;> simp
    have low : 0 ≤ b'.coord n (b' m) := by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    rw [hp, map_add, map_smul, one, smul_eq_mul, mul_one]
    exact add_pos_of_nonneg_of_pos low hs
  have outside : b.coord k p < 0 := by
    rw [hp, map_add, map_smul, smul_eq_mul]
    exact small
  have ne : p ≠ 0 := fun h => by simp [h] at outside
  have first : (openTri b' ∩ C).Nonempty := by
    refine meets (isOpen_openTri b') (e := ray p ne) (fun n => ?_) fun h => ?_
    · rw [ray_coord]
      exact mul_pos (inv_norm_pos ne) (inside n)
    · have := h k
      rw [ray_coord] at this
      exact absurd this (not_le.mpr (mul_neg_of_pos_of_neg (inv_norm_pos ne) outside))
  have ne' : d ≠ 0 := fun h => by simp [h] at h₁
  have second : ((closedTri b')ᶜ ∩ C).Nonempty := by
    refine meets (isClosed_closedTri b').isOpen_compl (e := ray d ne') (fun h => ?_) fun h => ?_
    · have := h k₂
      rw [ray_coord] at this
      exact absurd this (not_le.mpr (mul_neg_of_pos_of_neg (inv_norm_pos ne') h₂))
    · have := h k₁
      rw [ray_coord] at this
      exact absurd this (not_le.mpr (mul_neg_of_pos_of_neg (inv_norm_pos ne') h₁))
  obtain ⟨x, hx, hxC⟩ := first
  obtain ⟨y, hy, hyC⟩ := second
  rcases inside_or_outside b' conn avoid with h | h
  · exact hy (openTri_subset b' (h hyC))
  · exact h hxC (openTri_subset b' hx)

end Crystal.Volume
