-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuadFace
import Mathlib

/-!
# Components of the complement of the sides

Suppose that every oriented contact is a side of a face. Then every component of the complement of
the union of all sides is one of the open faces. The frontier of a component has a point inside
some side, because the sphere without the labelled directions is connected. Near this point there
are only the two faces at the side.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module Filter Topology
open scoped Classical

/-- The union of the arcs between contacts. -/
def net (w : Geo.Z3 → Point) (I : Finset Geo.Z3) : Set Sphere :=
  {x | ∃ a ∈ I, ∃ b ∈ I, Geo.N (a - b) = 9 ∧ x ∈ arc (w a) (w b)}

section
variable {g : Point ≃ₗᵢ[ℝ] Point} {w : Geo.Z3 → Point} {I : Finset Geo.Z3}
  {S : Finset (Geo.Z3 × Geo.Z3)}

theorem Face.arc_subset (face : Face g w I S) {s : Geo.Z3 × Geo.Z3} (hs : s ∈ S) :
    arc (w s.1) (w s.2) ⊆ net w I := fun _ hx =>
  ⟨_, (face.mem s hs).1, _, (face.mem s hs).2, face.contact s hs, hx⟩

theorem Face.open_off (face : Face g w I S) : openFace g w S ⊆ (net w I)ᶜ := by
  rintro x hx ⟨p, hp, q, hq, n, mem⟩
  exact face.apart p hp q hq n x hx mem

/-- A component that meets an open face is this face. -/
theorem Face.component_eq (face : Face g w I S) (signed : Signed g w I) {u : Sphere}
    (meet : (connectedComponentIn (net w I)ᶜ u ∩ openFace g w S).Nonempty) :
    connectedComponentIn (net w I)ᶜ u = openFace g w S := by
  obtain ⟨x, hx, hxS⟩ := meet
  have off := connectedComponentIn_subset (net w I)ᶜ u
  apply Set.Subset.antisymm
  · have cover : connectedComponentIn (net w I)ᶜ u ⊆ openFace g w S ∪ (closedFace g w S)ᶜ := by
      intro z hz
      by_cases h : z ∈ openFace g w S
      · exact Or.inl h
      · refine Or.inr fun h' => off hz ?_
        have : z ∈ closedFace g w S \ openFace g w S := ⟨h', h⟩
        rw [face.closed_diff_open signed] at this
        obtain ⟨s, hs, mem⟩ := Set.mem_iUnion₂.mp this
        exact face.arc_subset hs mem
    have split : Disjoint (openFace g w S) (closedFace g w S)ᶜ :=
      Set.disjoint_left.mpr fun z hz not => not (openFace_subset hz)
    rcases IsPreconnected.subset_or_subset isOpen_openFace isClosed_closedFace.isOpen_compl split
      cover isPreconnected_connectedComponentIn with h | h
    · exact h
    · exact absurd (openFace_subset hxS) (h hx)
  · rw [connectedComponentIn_eq hx]
    exact (openFace_preconnected face.nonempty).subset_connectedComponentIn hxS face.open_off

variable {P : Finset (Geo.Z3 × Geo.Z3) → Prop}
  (faces : ∀ a ∈ I, ∀ b ∈ I, Geo.N (a - b) = 9 → ∃ S, P S ∧ Face g w I S ∧ (a, b) ∈ S)
include faces

/-- The union of the arcs is closed. -/
theorem net_closed (signed : Signed g w I) : IsClosed (net w I) := by
  have : net w I = ⋃ a ∈ I, ⋃ b ∈ I.filter fun b => Geo.N (a - b) = 9, arc (w a) (w b) := by
    ext x
    simp only [net, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
  rw [this]
  refine isClosed_biUnion_finset fun a ha => isClosed_biUnion_finset fun b hb => ?_
  obtain ⟨hb, n⟩ := Finset.mem_filter.mp hb
  obtain ⟨S, -, face, mem⟩ := faces a ha b hb n
  rw [face.arc_eq signed mem]
  exact isClosed_closedFace.inter
    (isClosed_eq ((vol_continuous g w a b).comp continuous_subtype_val) continuous_const)

/-- Near an inner point of a side there are only the two faces at this side. -/
theorem meets_face (signed : Signed g w I) {C : Set Sphere} (off : C ⊆ (net w I)ᶜ) {z : Sphere}
    (hz : z ∈ closure C) {a b : Geo.Z3} (ha : a ∈ I) (hb : b ∈ I) (n : Geo.N (a - b) = 9)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (eq : z.val = α • w a + β • w b) :
    ∃ S, P S ∧ Face g w I S ∧ (C ∩ openFace g w S).Nonempty := by
  obtain ⟨S, hS, face, mem⟩ := faces a ha b hb n
  obtain ⟨S', hS', face', mem'⟩ := faces b hb a ha (by rw [Geo.N_sub_comm]; exact n)
  have isOpen (S : Finset (Geo.Z3 × Geo.Z3)) (s : Geo.Z3 × Geo.Z3) :
      IsOpen (openFace g w (S.erase s)) := isOpen_openFace
  have near : z ∈ openFace g w (S.erase (a, b)) := by
    intro t ht
    obtain ⟨ne, ht⟩ := Finset.mem_erase.mp ht
    rw [eq]
    exact face.strict signed mem ht ne hα hβ
  have near' : z ∈ openFace g w (S'.erase (b, a)) := by
    intro t ht
    obtain ⟨ne, ht⟩ := Finset.mem_erase.mp ht
    rw [eq, add_comm]
    exact face'.strict signed mem' ht ne hβ hα
  obtain ⟨x, ⟨hx, hx'⟩, hxC⟩ := mem_closure_iff.mp hz _ ((isOpen S (a, b)).inter (isOpen S' (b, a)))
    ⟨near, near'⟩
  rcases lt_trichotomy (vol g w a b x.val) 0 with neg | zero | pos
  · refine ⟨S', hS', face', x, hxC, fun t ht => ?_⟩
    by_cases h : t = (b, a)
    · subst h
      change 0 < vol g w b a x.val
      rw [vol_swap]
      exact neg_pos.mpr neg
    · exact hx' t (Finset.mem_erase.mpr ⟨h, ht⟩)
  · exfalso
    have inside : x ∈ closedFace g w S := by
      intro t ht
      by_cases h : t = (a, b)
      · subst h
        exact zero.ge
      · exact (hx t (Finset.mem_erase.mpr ⟨h, ht⟩)).le
    exact off hxC (face.arc_subset mem ((face.arc_eq signed mem).ge ⟨inside, zero⟩))
  · refine ⟨S, hS, face, x, hxC, fun t ht => ?_⟩
    by_cases h : t = (a, b)
    · subst h
      exact pos
    · exact hx t (Finset.mem_erase.mpr ⟨h, ht⟩)

/-- Every component of the complement of the arcs is an open face. -/
theorem component_face (signed : Signed g w I) {a₀ b₀ : Geo.Z3} (ha₀ : a₀ ∈ I) (hb₀ : b₀ ∈ I)
    (n₀ : Geo.N (a₀ - b₀) = 9) {u : Sphere} (hu : u ∉ net w I) :
    ∃ S, P S ∧ Face g w I S ∧ connectedComponentIn (net w I)ᶜ u = openFace g w S := by
  have closed := net_closed faces signed
  set C := connectedComponentIn (net w I)ᶜ u with hC
  have off : C ⊆ (net w I)ᶜ := connectedComponentIn_subset _ _
  have front : frontier C ⊆ net w I := component_frontier closed hu
  have self : u ∈ C := mem_connectedComponentIn hu
  -- the points of the arcs that are not inner points
  set V := {x ∈ net w I | ¬ ∃ a ∈ I, ∃ b ∈ I, Geo.N (a - b) = 9 ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    x.val = α • w a + β • w b} with hV
  have single {x : Sphere} {α : ℝ} (hα : 0 ≤ α) {a : Geo.Z3} (eq : x.val = α • w a) :
      x.val = ‖w a‖⁻¹ • w a := by
    have one : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [eq, norm_smul, Real.norm_of_nonneg hα] at one
    rw [eq, eq_inv_of_mul_eq_one_left one]
  have fin : V.Finite := by
    refine Set.Finite.subset (s := Subtype.val ⁻¹' ((fun a => ‖w a‖⁻¹ • w a) '' (I : Set Geo.Z3)))
      ((I.finite_toSet.image _).preimage Subtype.val_injective.injOn) ?_
    rintro x ⟨⟨a, ha, b, hb, n, α, β, hα, hβ, eq⟩, not⟩
    rcases hα.eq_or_lt with rfl | hα
    · rw [zero_smul, zero_add] at eq
      exact ⟨b, hb, (single hβ eq).symm⟩
    · rcases hβ.eq_or_lt with rfl | hβ
      · rw [zero_smul, add_zero] at eq
        exact ⟨a, ha, (single hα.le eq).symm⟩
      · exact absurd ⟨a, ha, b, hb, n, α, β, hα, hβ, eq⟩ not
  obtain ⟨z, hz, hzV⟩ : ∃ z ∈ frontier C, z ∉ V := by
    by_contra! sub
    have all : Vᶜ ⊆ C := by
      refine subset_of_frontier (finite_compl_preconnected fin) ⟨u, fun h => hu h.1, self⟩ ?_
      exact Set.disjoint_left.mpr fun x hx hx' => hx (sub x hx')
    -- the middle of a side
    obtain ⟨S, -, face, mem⟩ := faces a₀ ha₀ b₀ hb₀ n₀
    obtain ⟨c, hc, sign⟩ := face.next _ mem
    have pos := signed.pos ha₀ hb₀ (face.mem _ hc).2 sign
    have ne : w a₀ + w b₀ ≠ 0 := by
      intro zero
      have h : vol g w b₀ c (w a₀ + w b₀) = 0 := by rw [zero, vol_zero]
      have := vol_comb g w b₀ c 1 1 (w a₀) (w b₀)
      rw [one_smul, one_smul, h, vol_left, vol_cycle] at this
      simp only at pos
      linarith only [this, pos]
    have scale := inv_norm_pos ne
    have eq : (ray _ ne).val = ‖w a₀ + w b₀‖⁻¹ • w a₀ + ‖w a₀ + w b₀‖⁻¹ • w b₀ :=
      smul_add _ _ _
    have middle : ray _ ne ∈ net w I := ⟨a₀, ha₀, b₀, hb₀, n₀, _, _, scale.le, scale.le, eq⟩
    exact off (all fun h => h.2 ⟨a₀, ha₀, b₀, hb₀, n₀, _, _, scale, scale, eq⟩) middle
  have inner := not_not.mp fun not => hzV ⟨front hz, not⟩
  obtain ⟨a, ha, b, hb, n, α, β, hα, hβ, eq⟩ := inner
  obtain ⟨S, hS, face, meet⟩ := meets_face faces signed off hz.1 ha hb n hα hβ eq
  exact ⟨S, hS, face, face.component_eq signed meet⟩

end

end Crystal.Volume
