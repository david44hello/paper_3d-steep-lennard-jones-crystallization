-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Propagation

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Patches

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model}

theorem allRetained (h : K.valid C U) (hm : K.m = 0) : U.sites = K.Z.sites := by
  have card : K.Y.n = K.Z.n := Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hm)
  have reps := Finset.eq_of_subset_of_card_le h.2.2.2.2.1 card.le
  rw [← h.1]
  unfold Periodic.sites Periodic.shift
  rw [reps,h.2.2.1]

theorem allRegular (h : K.valid C U) (hi : K.bad = 0) : K.Z.sites ⊆ K.G := by
  have empty : K.exceptional = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hi)
  rintro _ ⟨x,hx,j,rfl⟩
  apply (h.2.2.2.2.2.2.2.1 x j).1.mpr
  by_contra hn
  have bad : x ∈ K.exceptional := Finset.mem_filter.mpr ⟨hx,hn⟩
  simp [empty] at bad

theorem contacts (h : K.valid C U) {x : Point} (hx : x ∈ K.Z.sites)
    (y v : Point) (hv : v ∈ Tiling.L K.Z) :
    y+v ∈ K.nbr (x+v) ↔ y ∈ K.nbr x := by
  have neigh := h.2.2.2.2.2.2.2.2.1
  have here := Tiling.add_shift hx (⟨v,hv⟩ : Tiling.L K.Z)
  have site : y+v ∈ K.Z.sites ↔ y ∈ K.Z.sites := by
    refine ⟨fun hy => ?_,fun hy => Tiling.add_shift hy ⟨v,hv⟩⟩
    have old := Tiling.add_shift hy (⟨-v,neg_mem hv⟩ : Tiling.L K.Z)
    simpa using old
  rw [neigh _ here,neigh _ hx,site,dist_add_right,ne_eq,add_left_inj]

theorem contactPull (h : K.valid C U) {x y : Point} (hx : x ∈ K.Z.sites)
    (hy : y ∈ K.nbr x) :
    ∃ w ∈ K.Z.reps, ∃ z ∈ K.nbr w, ∃ j, x = w + K.Z.shift j ∧ y = z + K.Z.shift j := by
  obtain ⟨w,hw,j,rfl⟩ := hx
  have eq := sub_add_cancel y (K.Z.shift j)
  refine ⟨w,hw,y-K.Z.shift j,?_,j,rfl,eq.symm⟩
  rw [← contacts h (Copies.rep hw) _ (K.Z.shift j) ((Tiling.shifts _ _).mpr ⟨j,rfl⟩),eq]
  exact hy

theorem noChange (h : K.valid C U) (hi : K.bad = 0) (hm : K.M = 0)
    {x y : Point} (hx : x ∈ K.Z.sites) (hy : y ∈ K.nbr x) : K.cubic x = K.cubic y := by
  obtain ⟨w,hw,z,hz,j,rfl,rfl⟩ := contactPull h hx hy
  have per := h.2.2.2.2.2.2.2.1
  rw [(per w j).2,(per z j).2]
  by_contra ne
  have unlike : K.unlike w z := ⟨allRegular h hi (Copies.rep hw),
    allRegular h hi (((h.2.2.2.2.2.2.2.2.1 w (Copies.rep hw) z).mp hz).1),ne⟩
  have pos : 0 < K.M := by
    unfold Cut.M
    apply half_pos
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
    refine ⟨w,hw,Finset.sum_pos' (fun _ _ => by split <;> norm_num) ⟨z,hz,?_⟩⟩
    simp [unlike]
  exact pos.ne hm.symm

theorem noBorder (h : K.valid C U) (hi : K.bad = 0) (hm : K.M = 0) (x : Point) :
    ¬ K.near C x := by
  rintro ⟨y,⟨hy,e | ⟨z,hz,_,_,ne⟩⟩,_⟩
  · exact e (allRegular h hi hy)
  · exact ne (noChange h hi hm hy hz)

def target (K : Cut) (A : Model) (x y : Point) :=
  if K.cubic x then A.zF else if K.basal x y then A.z₁ else A.z₂

theorem exactLengths (h : K.valid C U) (hi : K.bad = 0) (hm : K.M = 0) (hq : K.Q C A = 0)
    {x y : Point} (hx : x ∈ K.Z.sites) (hy : y ∈ K.nbr x) :
    dist x y = target K A x y := by
  obtain ⟨w,hw,z,hz,j,rfl,rfl⟩ := contactPull h hx hy
  have shift := (Tiling.shifts K.Z (K.Z.shift j)).mpr ⟨j,rfl⟩
  have wsite := Copies.rep (X := K.Z) hw
  have basal : K.basal (w+K.Z.shift j) (z+K.Z.shift j) ↔ K.basal w z := by
    constructor
    · rintro ⟨u,hu,hd⟩
      refine ⟨u-K.Z.shift j,?_,?_⟩
      · rwa [← contacts h wsite _ _ shift,sub_add_cancel]
      · rwa [← dist_add_right z _ (K.Z.shift j),sub_add_cancel]
    · rintro ⟨u,hu,hd⟩
      exact ⟨u+K.Z.shift j,(contacts h wsite _ _ shift).mpr hu,by rwa [dist_add_right]⟩
  rw [dist_add_right,target,basal,(h.2.2.2.2.2.2.2.1 _ j).2]
  by_contra ne
  have pos : 0 < K.Q C A := by
    unfold Cut.Q
    apply half_pos
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> positivity))
    refine ⟨w,hw,Finset.sum_pos' (fun _ _ => by split <;> positivity) ⟨z,hz,?_⟩⟩
    rw [ite_eq_left (Or.inl (allRegular h hi wsite)),Cut.reference,
      ite_eq_right (not_or.mpr ⟨noBorder h hi hm w,noBorder h hi hm z⟩)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  exact pos.ne hq.symm

open Propagation

def basic (A : Model) (cubic : Bool) : Set Point :=
  if cubic then fcc A.zF else hcp A.z₁ (Model.layer A.z₁ A.z₂)

def reach (A : Model) : ℝ :=
  1 + (∑ i, ‖(Matrix.toEuclideanLin (Cubic.matrix A.zF)) (Tiling.unitBasis i)‖) +
    ∑ i, ‖(Matrix.toEuclideanLin
      (Hexagonal.matrix A.z₁ (Model.layer A.z₁ A.z₂))) (Tiling.unitBasis i)‖

theorem reach_pos (A : Model) : 0 < reach A := by unfold reach; positivity

theorem net (hc : C.valid) (ha : A.allowed) (hr : A.relaxed C.box) (b : Bool) :
    Propagation.net (basic A b) (reach A) := by
  obtain ⟨hf,h₁,hd⟩ := Physical.dimensions hc ha hr
  cases b
  · change Propagation.net (hcp _ _) _
    rw [← Hexagonal.sites h₁ hd]
    apply latticeNet
    unfold reach
    apply le_add_of_nonneg_left
    positivity
  · change Propagation.net (fcc _) _
    rw [← Cubic.sites hf]
    apply latticeNet
    unfold reach
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left zero_le_one

/-- Finite geometry still needed from the chart argument. Both the test
and its conclusion are confined to bounded neighborhoods, independent of
the period and population. -/
def finiteFit (C : Charts) (A : Model) : Prop :=
  ∀ (U : Periodic) (K : Cut), K.valid C U → ∀ x ∈ K.Z.sites,
    (∀ y ∈ K.Z.sites, dist y x ≤ 8*reach A + C.L + 5 → y ∈ K.G ∧
      ∀ z ∈ K.nbr y, K.cubic y = K.cubic z ∧ dist y z = target K A y z) →
    ∃ e : Point ≃ᵢ Point, agrees (e '' basic A (K.cubic x)) K.Z.sites x (8*reach A)

theorem whole (hc : C.valid) (ha : A.allowed) (hr : A.relaxed C.box) (fit : finiteFit C A)
    (h : K.valid C U) (hm : K.m = 0) (hi : K.bad = 0) (hw : K.M = 0) (hq : K.Q C A = 0)
    (x : Point) (hx : x ∈ K.Z.sites) :
    congruent U.sites (basic A (K.cubic x)) := by
  have loc (y : Point) (hy : y ∈ K.Z.sites) :=
    fit U K h y hy (fun _ hz _ => ⟨allRegular h hi hz,
      fun _ hv => ⟨noChange h hi hw hz hv,exactLengths h hi hw hq hz hv⟩⟩)
  obtain ⟨e,base⟩ := loc x hx
  have origin := (base x (by rw [dist_self]; have := reach_pos A; positivity)).mpr hx
  have eq : e '' basic A (K.cubic x) = K.Z.sites := by
    apply Propagation.global (reach_pos A) (moved (net hc ha hr _) e) origin base
    intro y hy
    obtain ⟨f,patch⟩ := loc y hy
    exact ⟨_,moved (net hc ha hr _) f,patch⟩
  refine ⟨e.symm,?_⟩
  rw [allRetained h hm,← eq,Set.image_image]
  simp

theorem both (hc : C.valid) (ha : A.allowed) (hr : A.relaxed C.box) (fit : finiteFit C A) :
    Physical.rigidity C A ∧ cubicRigidity C A := by
  constructor
  · intro X Z h m i w q
    obtain ⟨x,hx⟩ := Z.Z.inhabitedCell
    have eq := whole hc ha hr fit h m i w q x (Copies.rep hx)
    unfold basic at eq
    split at eq
    · exact Or.inr eq
    · exact Or.inl eq
  · intro X Z h m i w q stars
    obtain ⟨x,hx⟩ := Z.Z.inhabitedCell
    have eq := whole hc ha hr fit h m i w q x (Copies.rep hx)
    simpa only [basic,stars x (Finset.mem_filter.mpr
      ⟨hx,allRegular h i (Copies.rep hx)⟩),ite_true] using eq

end Patches

end Crystal
