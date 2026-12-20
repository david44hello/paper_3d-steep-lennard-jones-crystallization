-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.SurfaceBridge
public import Crystal.Proofs.BoxPadding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Slab

open Surface

variable {b s : ℝ} {S U : Finset Point}

theorem zero (hb : 1 < b) (hs : 0 < s) : lj b s 0 = 0 := by
  have hp : 0 < b := by linarith
  rw [lj,Real.zero_rpow (neg_ne_zero.mpr (mul_pos hp hs).ne'),
    Real.zero_rpow (neg_ne_zero.mpr hs.ne'),mul_zero,sub_zero]

def apart (S U : Finset Point) := ∀ x ∈ S, ∀ y ∈ U, 1 ≤ dist x y

theorem apart.symm (h : apart S U) : apart U S :=
  fun y hy x hx => by rw [dist_comm]; exact h x hx y hy

theorem apart.disjoint (h : apart S U) : Disjoint S U := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hh := h x hx x hy
  rw [dist_self] at hh
  exact zero_lt_one.not_ge hh

theorem rowBound (hb : 1 < b) (hs : 0 < s) (h : apart S U) :
    ∑ x ∈ S, row (lj b s) (S ∪ U) x ≤ ∑ x ∈ S, row (lj b s) S x := by
  apply Finset.sum_le_sum
  intro x hx
  rw [row,Finset.sum_union h.disjoint,row]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun y hy =>
    (PairBounds.negative hb hs (h x hx y hy)).le)

theorem glue (hb : 1 < b) (hs : 0 < s) (h : apart S U) :
    finiteEnergy (lj b s) (S ∪ U) ≤ finiteEnergy (lj b s) S + finiteEnergy (lj b s) U := by
  have one := rowBound hb hs h
  have two := rowBound hb hs h.symm
  rw [Finset.union_comm U] at two
  have both := rows (zero hb hs) (S ∪ U)
  rw [Finset.sum_union h.disjoint] at both
  rw [rows (zero hb hs)] at one two
  linarith only [one,two,both]

theorem trimSubset {W : Potential} (h : W 0 = 0) (lo : lowerInput W)
    {n : ℕ} (m : ℕ) (hc : S.card = n+m) :
    ∃ T ⊆ S, T.card = n ∧
      finiteEnergy W T ≤ finiteEnergy W S + 2 * |bulk W 0| * m := by
  induction m generalizing S with
  | zero => exact ⟨S,Finset.Subset.refl _,hc,by simp⟩
  | succ m ih =>
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    have av : ∑ _x ∈ S, (2 * bulk W 0) ≤ ∑ x ∈ S, row W S x := by
      rw [rows h, Finset.sum_const,nsmul_eq_mul]
      linarith only [baseline lo hs]
    obtain ⟨x,hx,hcost⟩ := Finset.exists_le_of_sum_le hs av
    obtain ⟨T,ht,hc',hu⟩ := ih (S := S.erase x) (by rw [Finset.card_erase_of_mem hx,hc]; omega)
    refine ⟨T,ht.trans (Finset.erase_subset _ _),hc',?_⟩
    rw [delete h hx] at hu
    rw [Nat.cast_succ]
    linarith only [hu, hcost, neg_le_abs (bulk W 0)]

def translate (S : Finset Point) (v : Point) := S.image fun x => x+v

theorem translateCost (W : Potential) (S : Finset Point) (v : Point) :
    finiteEnergy W (translate S v) = finiteEnergy W S := by
  simpa [translate,sub_eq_add_neg] using CompactPairs.translate W S (-v)

theorem addCopies (hb : 1 < b) (hs : 0 < s) {D : Finset Point}
    (separate : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → apart (translate S v) (translate S w)) :
    (D.biUnion (translate S)).card = D.card * S.card ∧
    finiteEnergy (lj b s) (D.biUnion (translate S)) ≤ D.card * finiteEnergy (lj b s) S := by
  induction D using Finset.induction_on with
  | empty =>
    simp [finiteEnergy,pairSum]
  | @insert v D hv ih =>
    have h := ih (fun a ha c hc => separate a (Finset.mem_insert_of_mem ha)
      c (Finset.mem_insert_of_mem hc))
    have gap : apart (translate S v) (D.biUnion (translate S)) := by
      intro x hx y hy
      obtain ⟨w,hw,hy⟩ := Finset.mem_biUnion.mp hy
      exact separate v (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw)
        (fun e => hv (e.symm ▸ hw)) x hx y hy
    have same : (translate S v).card = S.card :=
      Finset.card_image_of_injective _ (fun _ _ e => add_right_cancel e)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint gap.disjoint,
      h.1,same,Nat.cast_add,Nat.cast_one]
    constructor
    · ring
    · apply (glue hb hs gap).trans
      rw [translateCost]
      linarith only [h.2]

/-- A finite pattern inside one lattice cell, separated by a gap of at
least one from every nontrivial translate by the repeat lattice. -/
structure Pattern where
  cell : Periodic
  patch : Finset Point
  positive : 0 < patch.card
  spaced : ∀ v ∈ Tiling.L cell, ∀ w ∈ Tiling.L cell, v ≠ w →
    apart (translate patch v) (translate patch w)

def Pattern.volume (A : Pattern) := A.cell.cellVolume / A.patch.card
def Pattern.energy (A : Pattern) (W : Potential) := finiteEnergy W A.patch / A.patch.card

theorem Pattern.place (A : Pattern) (hb : 1 < b) (hs : 0 < s)
    (lo : lowerInput (lj b s)) {D : Finset Point} (hd : (D : Set Point) ⊆ Tiling.L A.cell)
    (n : ℕ) (hn : n ≤ D.card * A.patch.card) :
    ∃ T ⊆ D.biUnion (translate A.patch), T.card = n ∧
      finiteEnergy (lj b s) T ≤ n * A.energy (lj b s) +
        (|A.energy (lj b s)| + 2 * |bulk (lj b s) 0|) * A.patch.card := by
  have hex : ∃ t : ℕ, n ≤ t * A.patch.card := ⟨_,hn⟩
  let t := Nat.find hex
  have hmin : n ≤ t * A.patch.card := Nat.find_spec hex
  have ht : t ≤ D.card := Nat.find_min' hex hn
  obtain ⟨E,he,hcard⟩ := Finset.exists_subset_card_eq ht
  obtain ⟨hN,hE⟩ := addCopies (S := A.patch) (D := E) hb hs
    (fun v hv w hw => A.spaced v (hd (he hv)) w (hd (he hw)))
  rw [hcard] at hN hE
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hmin
  have hsmall : m ≤ A.patch.card := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h,zero_mul] at hm
      omega
    · have prev := Nat.find_min hex (Nat.sub_lt h (by decide : 0 < (1 : ℕ)))
      change ¬ n ≤ (t-1) * A.patch.card at prev
      rw [Nat.sub_mul,one_mul] at prev
      omega
  obtain ⟨T,hsT,hT,hcost⟩ := trimSubset (zero hb hs) lo m (hN.trans hm)
  refine ⟨T, hsT.trans (Finset.biUnion_subset_biUnion_of_subset_left _ he), hT, ?_⟩
  rw [show finiteEnergy (lj b s) A.patch = A.energy (lj b s) * A.patch.card from
    (div_mul_cancel₀ _ (Nat.cast_pos.mpr A.positive).ne').symm] at hE
  have hEq : (t:ℝ)*A.patch.card = n + (m:ℝ) := by exact_mod_cast hm
  have le : (m:ℝ) ≤ A.patch.card := by exact_mod_cast hsmall
  linarith only [hE,hcost,congrArg (fun r : ℝ => r * A.energy (lj b s)) hEq,
    mul_le_mul_of_nonneg_left le (abs_nonneg (A.energy (lj b s))),
    mul_le_mul_of_nonneg_left le (abs_nonneg (bulk (lj b s) 0)),
    mul_le_mul_of_nonneg_right (le_abs_self (A.energy (lj b s))) (Nat.cast_nonneg (α:=ℝ) m)]

end Slab
end Crystal
