-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Copies
public import Crystal.Proofs.Covering
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Copies
open Tiling

def isolated (X : Periodic) : Prop :=
  ∀ x ∈ X.reps, ∀ z ∈ X.sites, dist x z < 2 → z ∈ X.reps

variable {X : Periodic} {K : Cut} {C : Charts}

theorem subset (h : K.valid C X) : K.Z.sites ⊆ X.sites := by
  rintro _ ⟨y,hy,j,rfl⟩
  rw [← h.1]
  refine ⟨y,h.2.2.2.2.1 hy,j,?_⟩
  rw [Periodic.shift,Periodic.shift,h.2.2.1]

theorem regular (h : K.valid C X) : K.Y.reps.filter (· ∈ K.G) = K.regular := by
  ext x
  simp only [Cut.regular, Finset.mem_filter]
  refine ⟨fun ⟨hx,hg⟩ => ⟨?_,hg⟩, fun ⟨hx,hg⟩ => ⟨h.2.2.2.2.1 hx,hg⟩⟩
  obtain ⟨y,hy,hxy⟩ := split (X := K.Z) (h.2.2.2.2.2.2.1 hg)
  have he : x = y := eq hx (h.2.2.2.2.1 hy) (by
    obtain ⟨j,hj⟩ := (shifts _ _).mp hxy
    apply (shifts _ _).mpr
    exact ⟨j,by rw [Periodic.shift,h.2.2.1]; exact hj⟩)
  exact he.symm ▸ hy

theorem invariantG (h : K.valid C X) (x y : Point) (hxy : x-y ∈ L K.Y) :
    x ∈ K.G ↔ y ∈ K.G := by
  obtain ⟨j,hj⟩ := (shifts _ _).mp hxy
  have hi := (h.2.2.2.2.2.2.2.1 y j).1
  rw [Periodic.shift,h.2.2.1] at hj
  rw [Periodic.shift,← hj,add_sub_cancel] at hi
  exact hi

def retained (K : Cut) (X : Periodic) (u : Point) :=
  (X.reps.filter (fun x => x + u ∈ K.Z.sites)).image (fun x => x + u)
def defects (K : Cut) (X : Periodic) (u : Point) :=
  (retained K X u).filter (· ∉ K.G)

theorem card (K : Cut) (X : Periodic) (u : Point) : (retained K X u).card ≤ X.n :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem account (h : K.valid C X) (u : Point) :
    (retained K X u).card = (X.reps.filter (fun x => x+u ∈ K.G)).card +
      (defects K X u).card := by
  have he : (retained K X u).filter (· ∈ K.G) =
      (X.reps.filter fun x => x+u ∈ K.G).image (fun x => x+u) := by
    ext z
    simp only [retained, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x,⟨hx,_⟩,rfl⟩,hg⟩
      exact ⟨x,⟨hx,hg⟩,rfl⟩
    · rintro ⟨x,⟨hx,hg⟩,rfl⟩
      exact ⟨⟨x,⟨hx,h.2.2.2.2.2.2.1 hg⟩,rfl⟩,hg⟩
  have hh := Finset.card_filter_add_card_filter_not (s := retained K X u)
    (fun x => x ∈ K.G)
  rw [he,Finset.card_image_of_injective _ (fun _ _ heq => add_right_cancel heq)] at hh
  exact hh.symm

theorem surface (hc : C.valid) (h : K.valid C X) (hi : isolated X)
    {u : Point} (hu : u ∈ L X) :
    areaScale (retained K X u).card ≤ 121 * (defects K X u).card := by
  have live : ∀ x ∈ retained K X u, x ∈ K.Z.sites := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  apply Projection.countCopy (U := K.Z.sites) hc
  · intro x hx y hy hne
    apply le_trans _ (h.2.2.2.2.2.1 _ (live _ hx) _ (live _ hy) hne)
    have hp := hc.2.2.1
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith only [hc.2.1, hc.2.2.2.1]
  · intro x hx z hz hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hz' : z-u ∈ X.sites := by
      rw [sub_eq_add_neg]
      exact add_shift (subset h hz) ⟨-u,(L X).neg_mem hu⟩
    have hn : dist y (z-u) < 2 := by
      simpa using (show dist (y+u) (z-u+u) < 2 by simpa using hd)
    have hr := hi y (Finset.mem_filter.mp hy).1 (z-u) hz' hn
    exact Finset.mem_image.mpr ⟨z-u,Finset.mem_filter.mpr
      ⟨hr,by simpa using hz⟩,sub_add_cancel _ _⟩
  · intro x hx hh
    have hg : x ∈ K.G := by
      by_contra hn
      exact hh (Finset.mem_filter.mpr ⟨hx,hn⟩)
    exact ⟨K.cubic x, (h.2.2.2.2.2.2.2.2.2.2.1 x hg).2⟩

/-- Total penalties over all copies of the translated cell, including
copies with no surviving site. -/
theorem counts (hc : C.valid) (h : K.valid C X) (hi : isolated X) :
    ∃ r : ℕ, 0 < r ∧ K.Y.n = r * X.n ∧ ∃ keep bad : Fin r → ℕ,
      (∀ i, keep i ≤ X.n) ∧ (∀ i, areaScale (keep i) ≤ 121 * (bad i : ℝ)) ∧
      (∑ i, (((X.n-keep i : ℕ) : ℝ) + bad i)) = K.m + K.bad := by
  obtain ⟨a,ha⟩ := X.inhabitedCell
  let D := collection X K.Y a
  have sub := normalized h.2.1
  have hn : D.card * X.n = K.Y.n := by
    simpa [D, Periodic.n] using count ha h.1 sub (fun _ => True) (fun _ _ _ => Iff.rfl)
  have hr : 0 < D.card := Nat.pos_of_ne_zero fun hz => by
    have hp := K.Y.n_pos
    rw [← hn,hz,zero_mul,Nat.cast_zero] at hp
    exact lt_irrefl _ hp
  let g (u : Point) := (X.reps.filter (fun x => x+u ∈ K.G)).card
  have hg : ∑ u ∈ D, g u = K.regular.card := by
    rw [← regular h]
    exact count ha h.1 sub (fun x => x ∈ K.G) (invariantG h)
  let f := D.equivFin.symm
  refine ⟨D.card,hr,hn.symm,fun i => (retained K X (f i).val).card,
    fun i => (defects K X (f i).val).card,fun _ => card _ _ _,
    fun i => surface hc h hi (mem.mp (f i).property).1, ?_⟩
  have eqg : (∑ i, (g (f i).val : ℝ)) = K.regular.card := by
    rw [f.sum_comp (fun u => (g u.val : ℝ)), Finset.univ_eq_attach,
      Finset.sum_attach D (fun x => (g x : ℝ)), ← Nat.cast_sum,hg]
  have single (u : Point) :
      (((X.n-(retained K X u).card : ℕ) : ℝ) + (defects K X u).card) =
        (X.n : ℝ) - g u := by
    rw [Nat.cast_sub (card _ _ _), account h, Nat.cast_add]
    unfold g
    ring
  simp_rw [single]
  rw [Finset.sum_sub_distrib, eqg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,← Nat.cast_mul,hn]
  linarith only [K.population]

end Copies
end Crystal
