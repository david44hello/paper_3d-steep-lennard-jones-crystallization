-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compression
public import Crystal.Proofs.PotentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace FreeBounds

def total (S : Finset Point) (f : Point → Point → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, f x y

def kernel (W : Potential) (x y : Point) := W (dist x y)

theorem twice (S : Finset Point) (W : Potential) :
    total S (kernel W) = 2 * finiteEnergy W S := by
  unfold total finiteEnergy pairSum kernel
  rw [Subsingleton.elim (fun x y : Point => Classical.propDecidable (x = y))
        (inferInstance : DecidableEq Point)]
  ring

theorem constant (S : Finset Point) (m : ℝ) :
    total S (fun _ _ => m) = S.card * (((S.card - 1 : ℕ) : ℝ) * m) := by
  unfold total
  have hv (x : Point) (hx : x ∈ S) :
      (∑ _y ∈ S.erase x, m) = ((S.card - 1 : ℕ) : ℝ) * m := by
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]

theorem mono {S : Finset Point} {f g : Point → Point → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x y ≤ f x y) :
    total S g ≤ total S f := by
  exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    h x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm

theorem onePair {S : Finset Point} {f g : Point → Point → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x y ≤ f x y)
    {x y : Point} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    f x y - g x y ≤ total S f - total S g := by
  have hpos (u : Point) (hu : u ∈ S) (v : Point) (hv : v ∈ S.erase u) :
      0 ≤ f u v - g u v := sub_nonneg.mpr
    (h u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm)
  unfold total
  simp only [← Finset.sum_sub_distrib]
  exact (Finset.single_le_sum (hpos x hx) (Finset.mem_erase.mpr ⟨hne.symm, hy⟩)).trans
    (Finset.single_le_sum (fun u hu => Finset.sum_nonneg (hpos u hu)) hx)

theorem mapped (W : Potential) (S : Finset Point) {F : Point → Point}
    (hf : Set.InjOn F (↑S : Set Point)) :
    total S (fun x y => kernel W (F x) (F y)) = 2 * finiteEnergy W (S.image F) := by
  rw [← twice]
  unfold total
  rw [Finset.sum_image hf]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : (S.image F).erase (F x) = (S.erase x).image F := by
    ext z
    constructor
    · intro hz
      obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
        ⟨fun h => hne (congrArg F h), hy⟩, rfl⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_erase.mpr ⟨fun h => hne (hf hh hx h), Finset.mem_image_of_mem F hh⟩
  rw [he, Finset.sum_image (hf.mono (Finset.coe_subset.mpr (Finset.erase_subset x S)))]

variable {b s : ℝ} {n : ℕ}

theorem feasible (hb : 1 < b) (n : ℕ) :
    (freeValues (lj b s) n).Nonempty ∧ BddBelow (freeValues (lj b s) n) := by
  constructor
  · obtain ⟨S, _, hc⟩ := (Set.infinite_univ (α := Point)).exists_subset_card_eq n
    exact ⟨_, S, hc, rfl⟩
  · refine ⟨n * (((n-1 : ℕ) : ℝ) * (1-b)) / 2, ?_⟩
    rintro _ ⟨S, hc, rfl⟩
    have h := mono (S := S) (f := kernel (lj b s)) (g := fun _ _ => 1-b)
      fun _ _ _ _ hne => PairBounds.floorValue hb (dist_pos.mpr hne)
    rw [twice, constant, hc] at h
    linarith

theorem separate (hb : 1 < b) (hs : 0 < s) (n : ℕ) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset Point, S.card = n →
      finiteEnergy (lj b s) S ≤ B → CompactPairs.spaced S δ := by
  let m := 1-b
  let cap := 2*B - n * (((n-1 : ℕ) : ℝ) * m) + m
  have h := (PairBounds.singular hb hs).eventually (eventually_gt_atTop cap)
  obtain ⟨δ, hd, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨δ, hd, ?_⟩
  intro S hc he x hx y hy hne
  have hu := onePair (S := S) (f := kernel (lj b s)) (g := fun _ _ => m)
    (fun _ _ _ _ hxy => PairBounds.floorValue hb (dist_pos.mpr hxy)) hx hy hne
  rw [twice, constant, hc] at hu
  by_contra! hlt
  have hlo : cap < lj b s (dist x y) := hh ⟨dist_pos.mpr hne, hlt⟩
  unfold cap at hlo
  unfold kernel at hu
  linarith only [hlo, hu, he]

theorem noIncrease (hb : 1 < b) (hs : 0 < s) (S : Finset Point)
    (x : Point) (hx : x ∈ S) (y : Point) (hy : y ∈ S) (_ : x ≠ y) :
    kernel (lj b s) (Compression.squeeze S x) (Compression.squeeze S y) ≤
      kernel (lj b s) x y := by
  obtain ⟨hle, he | he⟩ := Compression.distances hx hy
  · exact (congrArg (lj b s) he).le
  · exact PairBounds.tail hb hs he (he.trans hle) hle

/-- Removing coordinate gaps decreases a distant pair's energy by a
uniform amount, with no compensating increase from any other pair. -/
theorem tight (hb : 1 < b) (hs : 0 < s) (hn : 0 < n) :
    ∃ R η : ℝ, 0 < η ∧ ∀ S : Finset Point, S.card = n →
      finiteEnergy (lj b s) S < freeMin (lj b s) n + η →
        ∃ a : Point, ∀ x ∈ S, dist x a ≤ R := by
  let W := lj b s
  let D := 3 * (n : ℝ)
  have hd : 1 ≤ D := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold D
    linarith
  have hneg : W D < 0 := PairBounds.negative hb hs hd
  obtain ⟨R, hr, hfar⟩ := ((eventually_ge_atTop D).and
    ((PairBounds.vanish hb hs).eventually_const_lt (show W D / 2 < 0 by linarith))).exists
  have hR : W D / 2 < W R := hfar
  refine ⟨R, -(W D)/4, by linarith, ?_⟩
  intro S hc hsmin
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by rwa [hc])
  refine ⟨a, ?_⟩
  intro x hx
  by_contra! hlt
  have hne : x ≠ a := dist_pos.mp (lt_trans (by linarith : 0 < R) hlt)
  let F := Compression.squeeze S
  have hj : dist (F x) (F a) ≤ D := by
    simpa [F, hc, D] using Compression.diameter S x a
  have hshort : 1 ≤ dist (F x) (F a) :=
    (Compression.distances hx ha).2.resolve_left
      (fun he => hlt.not_ge (he ▸ hj.trans hr : dist x a ≤ R))
  have hu : W (dist (F x) (F a)) ≤ W D := PairBounds.tail hb hs hshort hd hj
  have hl : W R ≤ W (dist x a) :=
    PairBounds.tail hb hs (hd.trans hr) ((hd.trans hr).trans hlt.le) hlt.le
  have hdiff := onePair (S := S) (f := kernel W) (g := fun u v => kernel W (F u) (F v))
    (noIncrease hb hs S) hx ha hne
  rw [twice, mapped W S (Compression.inj S)] at hdiff
  have hval : finiteEnergy W (S.image F) ∈ freeValues W n :=
    ⟨_, (Finset.card_image_iff.mpr (Compression.inj S)).trans hc, rfl⟩
  have hv : freeMin W n ≤ finiteEnergy W (S.image F) := csInf_le (feasible hb n).2 hval
  unfold kernel at hdiff
  change finiteEnergy W S < freeMin W n + -(W D)/4 at hsmin
  linarith only [hv, hdiff, hsmin, hu, hl, hR]

theorem geometry (hb : 1 < b) (hs : 0 < s) (hn : 0 < n) :
    ∃ R δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ S : Finset Point, S.card = n → finiteEnergy (lj b s) S < freeMin (lj b s) n + η →
        (∃ a : Point, ∀ x ∈ S, dist x a ≤ R) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) := by
  obtain ⟨R, η, he, h⟩ := tight hb hs hn
  obtain ⟨δ, hd, hsep⟩ := separate hb hs n (freeMin (lj b s) n + η)
  exact ⟨R, δ, η, hd, he, fun S hc hv => ⟨h S hc hv, hsep S hc hv.le⟩⟩

end FreeBounds
end Crystal
