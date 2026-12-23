-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Basic
import Mathlib

/-!
# Translation invariance

Every definition in the construction of the score commutes with translations. Hence so do the
weights, the transfers and the ordinary cells of a packing.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical RealInnerProductSpace

/-! ### Translates of finite sets -/

attribute [local instance] Set.vaddSet Set.addActionSet

/-- Translates of finite sets. No decidable equality is needed. -/
@[instance_reducible]
def shift (α : Type*) [AddAction Point α] : AddAction Point (Finset α) where
  vadd c S := S.map (AddAction.toPerm c).toEmbedding
  zero_vadd S := by
    ext x
    change x ∈ S.map _ ↔ _
    simp
  add_vadd c d S := by
    ext x
    change x ∈ S.map _ ↔ x ∈ (S.map _).map _
    simp [add_vadd]

attribute [local instance] shift

/-! ### Quantifiers, sets and sums under a translation -/

section
variable {α : Type*} [AddAction Point α] (c : Point)

theorem forall_vadd {p : α → Prop} : (∀ x, p x) ↔ ∀ x, p (c +ᵥ x) :=
  (AddAction.surjective c).forall

theorem exists_vadd {p : α → Prop} : (∃ x, p x) ↔ ∃ x, p (c +ᵥ x) :=
  (AddAction.surjective c).exists

theorem setOf_vadd {p q : α → Prop} (h : ∀ x, p (c +ᵥ x) ↔ q x) :
    {x | p x} = c +ᵥ {x | q x} := by
  ext x
  obtain ⟨y, rfl⟩ := AddAction.surjective c x
  rw [Set.vadd_mem_vadd_set_iff]
  exact h y

theorem ncard_vadd {p q : α → Prop} (h : ∀ x, p (c +ᵥ x) ↔ q x) :
    {x | p x}.ncard = {x | q x}.ncard := by
  rw [setOf_vadd c h, Set.ncard_vadd_set]

theorem mem_shift {S : Finset α} {x : α} : c +ᵥ x ∈ c +ᵥ S ↔ x ∈ S :=
  Finset.mem_map' (AddAction.toPerm c).toEmbedding

theorem coe_shift (S : Finset α) : ((c +ᵥ S : Finset α) : Set α) = c +ᵥ (S : Set α) :=
  Finset.coe_map _ _

theorem card_shift (S : Finset α) : (c +ᵥ S).card = S.card := Finset.card_map _

theorem subset_shift {S T : Finset α} : c +ᵥ S ⊆ c +ᵥ T ↔ S ⊆ T := Finset.map_subset_map

theorem forall_mem_vadd {S : Finset α} {p : α → Prop} :
    (∀ x ∈ c +ᵥ S, p x) ↔ ∀ x ∈ S, p (c +ᵥ x) := by
  rw [forall_vadd c]
  simp only [mem_shift]

theorem exists_mem_vadd {S : Finset α} {p : α → Prop} :
    (∃ x ∈ c +ᵥ S, p x) ↔ ∃ x ∈ S, p (c +ᵥ x) := by
  rw [exists_vadd c]
  simp only [mem_shift]

theorem forall_mem_vadd_set {S : Set α} {p : α → Prop} :
    (∀ x ∈ c +ᵥ S, p x) ↔ ∀ x ∈ S, p (c +ᵥ x) := by
  rw [forall_vadd c]
  simp only [Set.vadd_mem_vadd_set_iff]

theorem exists_mem_vadd_set {S : Set α} {p : α → Prop} :
    (∃ x ∈ c +ᵥ S, p x) ↔ ∃ x ∈ S, p (c +ᵥ x) := by
  rw [exists_vadd c]
  simp only [Set.vadd_mem_vadd_set_iff]

theorem sum_vadd (S : Finset α) (g : α → ℝ) : ∑ x ∈ c +ᵥ S, g x = ∑ x ∈ S, g (c +ᵥ x) :=
  Finset.sum_map _ _ _

theorem finsum_mem_vadd {s t : Set α} {g k : α → ℝ} (h : ∀ x, c +ᵥ x ∈ s ↔ x ∈ t)
    (hg : ∀ x ∈ t, g (c +ᵥ x) = k x) : ∑ᶠ x ∈ s, g x = ∑ᶠ x ∈ t, k x := by
  rw [← finsum_comp_equiv (AddAction.toPerm c)]
  refine finsum_congr fun x => ?_
  exact finsum_congr_Prop (propext (h x)) fun hx => hg x hx

variable [DecidableEq α]

theorem insert_vadd (v : α) (S : Finset α) : insert (c +ᵥ v) (c +ᵥ S) = c +ᵥ insert v S :=
  (Finset.map_insert _ _ _).symm

theorem pair_vadd (v w : α) : ({c +ᵥ v, c +ᵥ w} : Finset α) = c +ᵥ ({v, w} : Finset α) := by
  rw [← insert_vadd]
  have : ({c +ᵥ w} : Finset α) = c +ᵥ ({w} : Finset α) := by
    apply Finset.coe_injective
    rw [coe_shift, Finset.coe_singleton, Finset.coe_singleton, Set.vadd_set_singleton]
  rw [this]

theorem erase_vadd (v : α) (S : Finset α) : (c +ᵥ S).erase (c +ᵥ v) = c +ᵥ S.erase v :=
  (Finset.map_erase _ _ _).symm

omit [AddAction Point α] in
theorem pair_cases {v w a b : α} (h : ({v, w} : Finset α) = {a, b}) :
    v = a ∧ w = b ∨ v = b ∧ w = a := by
  apply Set.pair_eq_pair_iff.mp
  rw [← Finset.coe_pair, h, Finset.coe_pair]

end

section
variable (c : Point)

theorem sub_vadd (v w : Point) : (c +ᵥ v) - (c +ᵥ w) = v - w := by
  rw [vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub]

theorem hull_vadd (S : Finset Point) :
    convexHull ℝ ((c +ᵥ S : Finset Point) : Set Point) = c +ᵥ convexHull ℝ (S : Set Point) := by
  rw [coe_shift, convexHull_vadd]

theorem inner_vadd (X : Set Point) :
    intrinsicInterior ℝ (c +ᵥ X) = c +ᵥ intrinsicInterior ℝ X :=
  (AffineEquiv.constVAdd ℝ Point c).intrinsicInterior_image X

theorem volume_vadd (X : Set Point) : volume (c +ᵥ X) = volume X := measure_vadd _ c X

/-! ### The Q-system -/

theorem long_vadd {v w : Point} : Long (c +ᵥ v) (c +ᵥ w) ↔ Long v w := by
  simp only [Long, dist_vadd_cancel_left]

theorem quasi_vadd {Λ : Set Point} {S : Finset Point} :
    Quasi (c +ᵥ Λ) (c +ᵥ S) ↔ Quasi Λ S := by
  simp only [Quasi, coe_shift, Set.vadd_set_subset_vadd_set_iff, forall_mem_vadd,
    dist_vadd_cancel_left]

theorem quarterAlong_vadd {Λ : Set Point} {a b : Point} {S : Finset Point} :
    QuarterAlong (c +ᵥ Λ) (c +ᵥ a) (c +ᵥ b) (c +ᵥ S) ↔ QuarterAlong Λ a b S := by
  simp only [QuarterAlong, coe_shift, Set.vadd_set_subset_vadd_set_iff,
    card_shift, mem_shift, long_vadd, forall_mem_vadd,
    pair_vadd, ne_eq, vadd_left_cancel_iff, dist_vadd_cancel_left]

theorem strictQuarter_vadd {Λ : Set Point} {S : Finset Point} :
    StrictQuarter (c +ᵥ Λ) (c +ᵥ S) ↔ StrictQuarter Λ S := by
  unfold StrictQuarter
  rw [exists_vadd c]
  refine exists_congr fun a => ?_
  rw [exists_vadd c]
  exact exists_congr fun b => quarterAlong_vadd c

theorem overlap_vadd {S T : Finset Point} : Overlap (c +ᵥ S) (c +ᵥ T) ↔ Overlap S T := by
  simp only [Overlap, hull_vadd, interior_vadd, ← Set.vadd_set_inter, Set.vadd_set_nonempty]

theorem anchors_vadd (Λ : Set Point) (a b : Point) :
    anchors (c +ᵥ Λ) (c +ᵥ a) (c +ᵥ b) = c +ᵥ anchors Λ a b := by
  refine setOf_vadd c fun v => ?_
  simp only [Set.vadd_mem_vadd_set_iff, ne_eq, vadd_left_cancel_iff, dist_vadd_cancel_left]

theorem biUnion_vadd (F : Finset (Finset Point)) :
    (c +ᵥ F).biUnion id = c +ᵥ F.biUnion id := by
  ext x
  obtain ⟨y, rfl⟩ := AddAction.surjective c x
  simp only [Finset.mem_biUnion, exists_mem_vadd, id, mem_shift]

theorem quartered_vadd {Λ : Set Point} {O : Finset Point} {a b : Point}
    {F : Finset (Finset Point)} :
    Quartered (c +ᵥ Λ) (c +ᵥ O) (c +ᵥ a) (c +ᵥ b) (c +ᵥ F) ↔ Quartered Λ O a b F := by
  simp only [Quartered, card_shift, forall_mem_vadd, quarterAlong_vadd, ne_eq,
    vadd_left_cancel_iff, overlap_vadd, biUnion_vadd]

theorem lexLE_vadd {v w : Point} : lexLE (c +ᵥ v) (c +ᵥ w) ↔ lexLE v w := by
  unfold lexLE
  have (u : Point) : toLex (fun i : Fin 3 => (c +ᵥ u) i) =
      toLex (fun i : Fin 3 => c i) + toLex (fun i : Fin 3 => u i) := rfl
  rw [this, this, add_le_add_iff_left]

theorem selected_vadd {Λ : Set Point} {O : Finset Point} {a b : Point} :
    Selected (c +ᵥ Λ) (c +ᵥ O) (c +ᵥ a) (c +ᵥ b) ↔ Selected Λ O a b := by
  unfold Selected
  rw [pair_vadd, exists_mem_vadd]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  rw [forall_vadd c]
  refine forall_congr' fun a' => ?_
  rw [forall_vadd c]
  refine forall_congr' fun b' => ?_
  rw [forall_vadd c]
  refine forall_congr' fun F => ?_
  rw [quartered_vadd, lexLE_vadd, lexLE_vadd]

theorem dih_vadd (a b v w : Point) :
    dih (c +ᵥ a) (c +ᵥ b) (c +ᵥ v) (c +ᵥ w) = dih a b v w := by
  simp only [dih, sub_vadd]

theorem QSystem.vadd {Λ : Set Point} {S : Finset Point} (h : QSystem Λ S) :
    QSystem (c +ᵥ Λ) (c +ᵥ S) := by
  cases h with
  | tetrahedron _ card h =>
    exact .tetrahedron _ (by rwa [card_shift]) ((quasi_vadd c).2 h)
  | free a b _ h disjoint =>
    refine .free (c +ᵥ a) (c +ᵥ b) _ ((quarterAlong_vadd c).2 h) ?_
    rw [forall_vadd c]
    intro T hT
    rw [forall_vadd c]
    intro R ne hR
    rw [overlap_vadd]
    rw [card_shift, quasi_vadd, strictQuarter_vadd] at hR
    exact disjoint T ((quarterAlong_vadd c).1 hT) R (fun eq => ne (by rw [eq])) hR
  | many a b _ h four other =>
    refine .many (c +ᵥ a) (c +ᵥ b) _ ((quarterAlong_vadd c).2 h) ?_ ?_
    · rwa [anchors_vadd, Set.ncard_vadd_set]
    · rw [anchors_vadd, Set.ncard_vadd_set]
      rintro ⟨card, O, F, hO, eq⟩
      obtain ⟨O, rfl⟩ := AddAction.surjective c O
      obtain ⟨F, rfl⟩ := AddAction.surjective c F
      refine other ⟨card, O, F, (quartered_vadd c).1 hO, ?_⟩
      apply vadd_left_cancel c
      rw [← coe_shift, eq, Set.vadd_set_union, Set.vadd_set_insert,
        Set.vadd_set_singleton]
  | octahedron a b O F h sel _ mem =>
    exact .octahedron (c +ᵥ a) (c +ᵥ b) (c +ᵥ O) (c +ᵥ F) ((quartered_vadd c).2 h)
      ((selected_vadd c).2 sel) _ ((mem_shift c).2 mem)
  | three v₁ v₂ v₃ v₄ v₅ _ h eq distinct first long second angle =>
    refine .three (c +ᵥ v₁) (c +ᵥ v₂) (c +ᵥ v₃) (c +ᵥ v₄) (c +ᵥ v₅) _
      ((quarterAlong_vadd c).2 h) ?_ ?_ ?_ ((long_vadd c).2 long) ?_ ?_
    · rw [eq, pair_vadd, insert_vadd, insert_vadd]
    · simpa only [ne_eq, vadd_left_cancel_iff] using distinct
    · rw [anchors_vadd, first]
      simp only [Set.vadd_set_insert, Set.vadd_set_singleton]
    · rw [anchors_vadd, second]
      simp only [Set.vadd_set_insert, Set.vadd_set_singleton]
    · rwa [dih_vadd, dih_vadd]

theorem qSystem_vadd {Λ : Set Point} {S : Finset Point} :
    QSystem (c +ᵥ Λ) (c +ᵥ S) ↔ QSystem Λ S := by
  refine ⟨fun h => ?_, QSystem.vadd c⟩
  have := QSystem.vadd (-c) h
  rwa [neg_vadd_vadd, neg_vadd_vadd] at this

/-! ### Metric functions of a simplex -/

theorem rogers_vadd (v p q r : Point) :
    rogers (c +ᵥ v) (c +ᵥ p) (c +ᵥ q) (c +ᵥ r) = rogers v p q r := by
  simp only [rogers, dist_vadd_cancel_left]

theorem circum_vadd (S : Finset Point) : circum (c +ᵥ S) = circum S := by
  unfold circum
  congr 1
  ext R
  change (∃ x, _) ↔ ∃ x, _
  rw [exists_vadd c]
  simp only [forall_mem_vadd, dist_vadd_cancel_left]

theorem sol_vadd (X : Set Point) (v : Point) : sol (c +ᵥ X) (c +ᵥ v) = sol X v := by
  unfold sol
  congr 2
  ext e
  change (∃ x ∈ _, _) ↔ ∃ x ∈ _, _
  rw [exists_mem_vadd_set]
  simp only [ne_eq, vadd_left_cancel_iff, sub_vadd]

theorem orderings_vadd (S : Finset Point) (v : Point) (g : Point → Point → Point → ℝ) :
    orderings (c +ᵥ S) (c +ᵥ v) g =
      orderings S v fun p q r => g (c +ᵥ p) (c +ᵥ q) (c +ᵥ r) := by
  simp only [orderings, erase_vadd, sum_vadd]

theorem volAnalytic_vadd (S : Finset Point) (v : Point) :
    volAnalytic (c +ᵥ S) (c +ᵥ v) = volAnalytic S v := by
  simp only [volAnalytic, orderings_vadd, rogers_vadd]

theorem cap_vadd (v p : Point) (t : ℝ) : cap (c +ᵥ v) (c +ᵥ p) t = cap v p t := by
  unfold cap
  rw [setOf_vadd c (q := fun x => dist x v ≤ t ∧ dist x p < dist x v), volume_vadd]
  intro x
  simp only [dist_vadd_cancel_left]

theorem volTruncated_vadd (S : Finset Point) (v : Point) (t : ℝ) :
    volTruncated (c +ᵥ S) (c +ᵥ v) t = volTruncated S v t := by
  simp only [volTruncated, orderings_vadd, hull_vadd, sol_vadd, dih_vadd, cap_vadd,
    dist_vadd_cancel_left, pair_vadd, insert_vadd, circum_vadd]

theorem sVor_vadd (S : Finset Point) (v : Point) : sVor (c +ᵥ S) (c +ᵥ v) = sVor S v := by
  simp only [sVor, volAnalytic_vadd, hull_vadd, sol_vadd]

theorem sVor₀_vadd (S : Finset Point) (v : Point) : sVor₀ (c +ᵥ S) (c +ᵥ v) = sVor₀ S v := by
  simp only [sVor₀, volTruncated_vadd, hull_vadd, sol_vadd]

theorem compression_vadd (S : Finset Point) : compression (c +ᵥ S) = compression S := by
  simp only [compression, sum_vadd, sVor_vadd]

/-! ### Indexing sets -/

variable (Λ : Set Point)

theorem vertex_vadd (i : Point) :
    c +ᵥ i ∈ (index (c +ᵥ Λ)).vertex ↔ i ∈ (index Λ).vertex := Set.vadd_mem_vadd_set_iff

theorem short_vadd (S : Finset Point) :
    c +ᵥ S ∈ (index (c +ᵥ Λ)).short ↔ S ∈ (index Λ).short := by
  change (∃ v ∈ _, ∃ w ∈ _, _) ↔ ∃ v ∈ _, ∃ w ∈ _, _
  simp only [exists_mem_vadd_set, ne_eq, vadd_left_cancel_iff, pair_vadd, dist_vadd_cancel_left]

theorem quarter_vadd (S : Finset Point) :
    c +ᵥ S ∈ (index (c +ᵥ Λ)).quarter ↔ S ∈ (index Λ).quarter := strictQuarter_vadd c

theorem system_vadd (S : Finset Point) :
    c +ᵥ S ∈ (index (c +ᵥ Λ)).system ↔ S ∈ (index Λ).system := qSystem_vadd c

theorem anchor_vadd (T : Finset Point) :
    c +ᵥ T ∈ (index (c +ᵥ Λ)).anchor ↔ T ∈ (index Λ).anchor := by
  change (∃ a b v S, _) ↔ ∃ a b v S, _
  rw [exists_vadd c]
  refine exists_congr fun a => ?_
  rw [exists_vadd c]
  refine exists_congr fun b => ?_
  rw [exists_vadd c]
  refine exists_congr fun v => ?_
  rw [exists_vadd c]
  refine exists_congr fun S => ?_
  rw [quarterAlong_vadd, qSystem_vadd, anchors_vadd, Set.vadd_mem_vadd_set_iff, pair_vadd,
    insert_vadd, vadd_left_cancel_iff]

theorem diagonal_vadd (S : Finset Point) :
    c +ᵥ S ∈ (index (c +ᵥ Λ)).long ↔ S ∈ (index Λ).long := by
  change (∃ v ∈ _, ∃ w ∈ _, _) ↔ ∃ v ∈ _, ∃ w ∈ _, _
  simp only [exists_mem_vadd_set, vadd_left_cancel_iff, pair_vadd, long_vadd]

theorem sharp_vadd (T : Finset Point) :
    c +ᵥ T ∈ (index (c +ᵥ Λ)).sharp ↔ T ∈ (index Λ).sharp := by
  change (_ ∧ (∃ S, _) ∧ _) ↔ _ ∧ (∃ S, _) ∧ _
  rw [exists_vadd c, card_shift, circum_vadd]
  simp only [qSystem_vadd, subset_shift]

theorem small_vadd (S : Finset Point) :
    c +ᵥ S ∈ (index (c +ᵥ Λ)).small ↔ S ∈ (index Λ).small := by
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
  rw [card_shift, circum_vadd, quasi_vadd]

/-! ### Cells -/

theorem barrier_vadd (T : Finset Point) :
    (index (c +ᵥ Λ)).barrier (c +ᵥ T) ↔ (index Λ).barrier T := by
  unfold Index.barrier
  rw [exists_vadd c]
  simp only [card_shift, forall_mem_vadd, vertex_vadd, ne_eq, vadd_left_cancel_iff,
    pair_vadd, short_vadd, system_vadd, subset_shift]

theorem obstructed_vadd (x y : Point) :
    (index (c +ᵥ Λ)).obstructed id (c +ᵥ x) (c +ᵥ y) ↔ (index Λ).obstructed id x y := by
  unfold Index.obstructed
  rw [exists_vadd c]
  simp only [barrier_vadd, Set.image_id, hull_vadd, inner_vadd, ← vadd_segment,
    ← Set.vadd_set_inter, Set.vadd_set_nonempty]

theorem visible_vadd (x : Point) :
    (index (c +ᵥ Λ)).visible id (c +ᵥ x) = c +ᵥ (index Λ).visible id x := by
  refine setOf_vadd c fun i => ?_
  have (k : Fin 3) : (c +ᵥ x) k - (c +ᵥ i) k = x k - i k := add_sub_add_left_eq_sub _ _ _
  have h := obstructed_vadd c Λ x i
  simp only [id] at h ⊢
  rw [vertex_vadd, h]
  simp only [this]

theorem generic_vadd (x : Point) :
    (index (c +ᵥ Λ)).generic id (c +ᵥ x) ↔ (index Λ).generic id x := by
  change (∀ i ∈ c +ᵥ Λ, ∀ j ∈ c +ᵥ Λ, _) ↔ ∀ i ∈ Λ, ∀ j ∈ Λ, _
  simp only [forall_mem_vadd_set, id, ne_eq, vadd_left_cancel_iff, dist_vadd_cancel_left]

theorem assigned_vadd (x i : Point) :
    (index (c +ᵥ Λ)).assigned id (c +ᵥ x) (c +ᵥ i) ↔ (index Λ).assigned id x i := by
  unfold Index.assigned
  rw [generic_vadd, visible_vadd, vertex_vadd]
  change (_ ∧ (_ ∨ _ ∧ _ ∧ _ ∧ ∀ j ∈ c +ᵥ Λ, _)) ↔ (_ ∧ (_ ∨ _ ∧ _ ∧ _ ∧ ∀ j ∈ Λ, _))
  simp only [forall_mem_vadd_set, id, Set.vadd_mem_vadd_set_iff, dist_vadd_cancel_left,
    Set.vadd_set_eq_empty]

theorem cell_vadd (i : Point) :
    (index (c +ᵥ Λ)).cell id (c +ᵥ i) = c +ᵥ (index Λ).cell id i := by
  unfold Index.cell
  rw [setOf_vadd c fun x => assigned_vadd c Λ x i, closure_vadd]

theorem voronoi_vadd (i : Point) :
    (index (c +ᵥ Λ)).voronoi id (c +ᵥ i) = c +ᵥ (index Λ).voronoi id i := by
  refine setOf_vadd c fun x => ?_
  change (∀ j ∈ c +ᵥ Λ, _) ↔ ∀ j ∈ Λ, _
  simp only [forall_mem_vadd_set, id, ne_eq, vadd_left_cancel_iff, dist_vadd_cancel_left]

/-! ### Scores of simplices -/

theorem anchorCount_vadd (S : Finset Point) :
    (index (c +ᵥ Λ)).anchorCount (c +ᵥ S) = (index Λ).anchorCount S := by
  unfold Index.anchorCount
  refine ncard_vadd c fun i => ?_
  rw [exists_vadd c]
  simp only [diagonal_vadd, subset_shift,
    mem_shift, insert_vadd, anchor_vadd]

theorem quarterCount_vadd (S : Finset Point) :
    (index (c +ᵥ Λ)).quarterCount (c +ᵥ S) = (index Λ).quarterCount S := by
  unfold Index.quarterCount
  refine ncard_vadd c fun R => ?_
  rw [exists_vadd c]
  simp only [diagonal_vadd, subset_shift, quarter_vadd]

theorem context_vadd (S : Finset Point) (p q : ℕ) :
    (index (c +ᵥ Λ)).context (c +ᵥ S) p q ↔ (index Λ).context S p q := by
  unfold Index.context
  rw [anchorCount_vadd, quarterCount_vadd]

theorem sharpDiagonal_vadd (S : Finset Point) :
    (index (c +ᵥ Λ)).sharpDiagonal (c +ᵥ S) ↔ (index Λ).sharpDiagonal S := by
  unfold Index.sharpDiagonal
  rw [forall_vadd c]
  refine forall_congr' fun T => ?_
  rw [exists_vadd c]
  simp only [diagonal_vadd, subset_shift, sharp_vadd,
    card_shift]

variable {Λ}

theorem long_of_pair (dec : DecidableEq Point) {i j : Point} (h : {i, j} ∈ (index Λ).long) :
    Long i j := by
  obtain ⟨v, -, w, -, eq, long⟩ := h
  have eq : ({i, j} : Set Point) = {v, w} := by
    have := congrArg (fun S : Finset Point => (S : Set Point)) eq
    simpa only [Finset.coe_insert, Finset.coe_singleton] using this
  rcases Set.pair_eq_pair_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact long
  · unfold Long at long ⊢
    rwa [dist_comm]

/-- A vertex of a strict quarter lies on at most one long edge. -/
theorem long_unique {S : Finset Point} (hS : S ∈ (index Λ).quarter) {i j k : Point}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : Long i j) (hik : Long i k) : j = k := by
  obtain ⟨a, b, -, -, -, -, -, short⟩ := hS
  have diag {m : Point} (hm : m ∈ S) (h : Long i m) : ({i, m} : Finset Point) = {a, b} := by
    by_contra ne
    exact absurd (short i hi m hm ne) (not_le.mpr h.1)
  rcases pair_cases ((diag hj hij).trans (diag hk hik).symm) with h | h
  · exact h.2
  · exact h.2.trans h.1

theorem opposite_vadd {S : Finset Point} (hS : S ∈ (index Λ).quarter) {i : Point} (hi : i ∈ S) :
    (index (c +ᵥ Λ)).opposite (c +ᵥ S) (c +ᵥ i) = c +ᵥ (index Λ).opposite S i := by
  unfold Index.opposite
  have same (dec : DecidableEq Point) : (∃ j ∈ c +ᵥ S, {c +ᵥ i, j} ∈ (index (c +ᵥ Λ)).long) ↔
      ∃ j ∈ S, {i, j} ∈ (index Λ).long := by
    rw [exists_mem_vadd]
    simp only [pair_vadd, diagonal_vadd]
  split_ifs with h' h h
  · exact long_unique ((quarter_vadd c Λ S).2 hS) ((mem_shift c).2 hi) h'.choose_spec.1
      ((mem_shift c).2 h.choose_spec.1) (long_of_pair _ h'.choose_spec.2)
      ((long_vadd c).2 (long_of_pair _ h.choose_spec.2))
  · exact absurd ((same _).1 h') h
  · exact absurd ((same _).2 h) h'
  · rfl

theorem simplexScore_vadd {S : Finset Point} {i : Point} (hi : i ∈ S) :
    (index (c +ᵥ Λ)).simplexScore id (c +ᵥ S) (c +ᵥ i) = (index Λ).simplexScore id S i := by
  unfold Index.simplexScore
  by_cases hS : S ∈ (index Λ).quarter
  · simp only [Finset.image_id, id, quarter_vadd, sharpDiagonal_vadd, context_vadd, small_vadd,
      opposite_vadd c hS hi, sVor_vadd, sVor₀_vadd, compression_vadd]
  · simp only [Finset.image_id, id, quarter_vadd, hS, ite_false, small_vadd, sVor_vadd,
      compression_vadd]

theorem simplexCell_vadd (S : Finset Point) (i : Point) :
    Index.simplexCell id (c +ᵥ S) (c +ᵥ i) = c +ᵥ Index.simplexCell id S i := by
  refine setOf_vadd c fun x => ?_
  simp only [Set.image_id', hull_vadd, Set.vadd_mem_vadd_set_iff, forall_mem_vadd, id, ne_eq,
    vadd_left_cancel_iff, dist_vadd_cancel_left]

theorem transfer_vadd {S : Finset Point} {i : Point} (hi : i ∈ S) :
    (index (c +ᵥ Λ)).transfer id (c +ᵥ S) (c +ᵥ i) = (index Λ).transfer id S i := by
  unfold Index.transfer
  rw [simplexCell_vadd, volume_vadd, simplexScore_vadd c hi, Set.image_id, Set.image_id,
    hull_vadd]
  simp only [id, sol_vadd]

/-! ### Units of the paper -/

variable (Λ)

theorem double_vadd : double (c +ᵥ Λ) = (2 : ℝ) • c +ᵥ double Λ := by
  ext x
  simp only [double, ← Set.image_vadd, Set.image_image, vadd_eq_add, smul_add]

theorem two_smul_vadd (i : Point) : (2 : ℝ) • (c +ᵥ i) = (2 : ℝ) • c +ᵥ (2 : ℝ) • i := by
  rw [vadd_eq_add, vadd_eq_add, smul_add]

theorem cellVolume_vadd (i : Point) : cellVolume (c +ᵥ Λ) (c +ᵥ i) = cellVolume Λ i := by
  unfold cellVolume
  rw [double_vadd, two_smul_vadd, cell_vadd, volume_vadd]

theorem share_vadd {S : Finset Point} {i : Point} (hi : (2 : ℝ) • i ∈ S) :
    share (c +ᵥ Λ) ((2 : ℝ) • c +ᵥ S) (c +ᵥ i) = share Λ S i := by
  unfold share
  rw [double_vadd, two_smul_vadd, transfer_vadd _ hi]

theorem simplices_vadd (i : Point) (S : Finset Point) :
    (2 : ℝ) • c +ᵥ S ∈ simplices (c +ᵥ Λ) (c +ᵥ i) ↔ S ∈ simplices Λ i := by
  change (_ ∧ _) ↔ _ ∧ _
  rw [double_vadd, two_smul_vadd, qSystem_vadd, mem_shift]

theorem weight_vadd (i : Point) : weight (c +ᵥ Λ) (c +ᵥ i) = weight Λ i := by
  unfold weight
  rw [cellVolume_vadd]
  congr 2
  exact finsum_mem_vadd ((2 : ℝ) • c) (simplices_vadd c Λ i) fun S hS => share_vadd c Λ hS.2

theorem ordinary_vadd (i : Point) : ordinary (c +ᵥ Λ) (c +ᵥ i) = c +ᵥ ordinary Λ i := by
  refine setOf_vadd c fun x => ?_
  simp only [forall_mem_vadd_set, dist_vadd_cancel_left]

theorem modified_vadd (i : Point) : modified (c +ᵥ Λ) (c +ᵥ i) = c +ᵥ modified Λ i := by
  refine setOf_vadd c fun x => ?_
  rw [double_vadd, two_smul_vadd, two_smul_vadd, cell_vadd, Set.vadd_mem_vadd_set_iff]

theorem reassigned_vadd (i h : Point) :
    reassigned (c +ᵥ Λ) (c +ᵥ i) (c +ᵥ h) = reassigned Λ i h := by
  unfold reassigned
  rw [ordinary_vadd, modified_vadd, ← Set.vadd_set_inter, measureReal_def, volume_vadd,
    measureReal_def]

theorem flux_vadd (i h : Point) : flux (c +ᵥ Λ) (c +ᵥ i) (c +ᵥ h) = flux Λ i h := by
  unfold flux
  rw [reassigned_vadd, reassigned_vadd]
  simp only [vadd_left_cancel_iff]
  congr 3
  refine finsum_mem_vadd ((2 : ℝ) • c)
    (fun S => and_congr (simplices_vadd c Λ i S) (simplices_vadd c Λ h S)) fun S hS => ?_
  rw [share_vadd c Λ hS.1.2, share_vadd c Λ hS.2.2]

end

/-- All constructions commute with translations. -/
theorem translate (Λ : Set Point) (a i h : Point) :
    weight ((· + a) '' Λ) (i + a) = weight Λ i ∧
      flux ((· + a) '' Λ) (i + a) (h + a) = flux Λ i h ∧
      ordinary ((· + a) '' Λ) (i + a) = (· + a) '' ordinary Λ i := by
  have set (X : Set Point) : (· + a) '' X = a +ᵥ X := by
    rw [← Set.image_vadd]
    simp only [vadd_eq_add, add_comm]
  have point (x : Point) : x + a = a +ᵥ x := by rw [vadd_eq_add, add_comm]
  rw [set, set, point, point]
  exact ⟨weight_vadd a Λ i, flux_vadd a Λ i h, ordinary_vadd a Λ i⟩

end Crystal.Volume
