-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compact
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Projection

/-- Number of ordered pairs in the same projected fiber, counted by fibers. -/
theorem count {E F : Type} [DecidableEq F] (S : Finset E) (p : E → F) :
    S.card ^ 2 ≤ (S.image p).card *
      ((S ×ˢ S).filter fun v => p v.1 = p v.2).card := by
  let T := S.image p
  let f (a : F) := (S.filter fun x => p x = a).card
  let U := (S ×ˢ S).filter fun v => p v.1 = p v.2
  have h₁ : ∑ a ∈ T, f a = S.card := by
    unfold f
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem]
    exact fun x hx => Finset.mem_image_of_mem _ hx
  have h₂ : ∑ a ∈ T, f a ^ 2 = U.card := by
    have fiber (a : F) :
        f a ^ 2 = (U.filter fun v => p v.1 = a).card := by
      let P := S.filter fun x => p x = a
      have he : (U.filter fun v => p v.1 = a) = P ×ˢ P := by
        ext ⟨x,y⟩
        simp only [P, U, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨⟨⟨hx,hy⟩, heq⟩, hpa⟩ => ⟨⟨hx,hpa⟩, hy, heq.symm.trans hpa⟩,
          fun ⟨⟨hx,hpa⟩,hy,hpb⟩ => ⟨⟨⟨hx,hy⟩,hpa.trans hpb.symm⟩,hpa⟩⟩
      rw [he, Finset.card_product, sq]
    simp_rw [fiber]
    rw [Finset.sum_card_fiberwise_eq_card_filter U T (fun v => p v.1),
      Finset.filter_true_of_mem]
    exact fun _ h => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := f)
  rw [h₁,h₂] at h
  exact h

/-- A form of the three-coordinate Loomis–Whitney bound. Two sites in
one first-second fiber are recovered from their other two projections. -/
theorem three (S : Finset Point) (a b c : Point → ℤ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, a x = a y → b x = b y → c x = c y → x = y) :
    S.card ^ 2 ≤ (S.image (fun x => (a x,b x))).card *
      ((S.image (fun x => (a x,c x))).card * (S.image (fun x => (b x,c x))).card) := by
  apply (count S (fun x => (a x,b x))).trans
  apply Nat.mul_le_mul_left
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun v => ((a v.1,c v.1),(b v.2,c v.2)))
  · intro v hv
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩
  · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hxy huv he
    exact Prod.ext
      (inj x hxy.1.1 u huv.1.1 he.1.1 (hxy.2.2.trans (he.2.1.trans huv.2.2.symm)) he.1.2)
      (inj y hxy.1.2 v huv.1.2 (hxy.2.1.symm.trans (he.1.1.trans huv.2.1)) he.2.1 he.2.2)

def grid (i : Fin 3) (x : Point) := ⌊4 * x i⌋

theorem gridDist {x y : Point} {i : Fin 3} (h : grid i x = grid i y) :
    dist (x i) (y i) ≤ 1/4 := by
  have he : (⌊4 * x i⌋ : ℝ) = ⌊4 * y i⌋ := by exact_mod_cast h
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [Int.floor_le (4 * x i), Int.lt_floor_add_one (4*x i),
    Int.floor_le (4 * y i), Int.lt_floor_add_one (4*y i)]

theorem unique {S : Finset Point} (sep : CompactPairs.spaced S (1/2)) {x y : Point}
    (hx : x ∈ S) (hy : y ∈ S) (a : grid 0 x = grid 0 y)
    (b : grid 1 x = grid 1 y) (c : grid 2 x = grid 2 y) : x = y := by
  by_contra h
  have lo : (1/2 : ℝ)^2 ≤ dist x y ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (sep _ hx _ hy h) _
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at lo
  linarith [pow_le_pow_left₀ dist_nonneg (gridDist a) 2,
    pow_le_pow_left₀ dist_nonneg (gridDist b) 2, pow_le_pow_left₀ dist_nonneg (gridDist c) 2]

def shadow (S I : Finset Point) (i j : Fin 3) : Prop :=
  ∀ x ∈ S, ∃ y ∈ I, dist (x i) (y i) ≤ 1 ∧ dist (x j) (y j) ≤ 1

theorem offset {x y : Point} {i : Fin 3} (h : dist (x i) (y i) ≤ 1) :
    grid i x - grid i y ∈ Finset.Icc (-5 : ℤ) 5 := by
  rw [Real.dist_eq, abs_le] at h
  have le : (-5 : ℝ) ≤ ⌊4*x i⌋ - (⌊4*y i⌋ : ℝ) ∧
      (⌊4*x i⌋ : ℝ) - ⌊4*y i⌋ ≤ 5 := by
    constructor <;> linarith [Int.floor_le (4 * x i), Int.lt_floor_add_one (4*x i),
      Int.floor_le (4 * y i), Int.lt_floor_add_one (4*y i), h.1, h.2]
  rw [Finset.mem_Icc]
  unfold grid
  exact_mod_cast le

theorem projected {S I : Finset Point} {i j : Fin 3} (h : shadow S I i j) :
    (S.image fun x => (grid i x, grid j x)).card ≤ 121 * I.card := by
  let D := Finset.Icc (-5 : ℤ) 5
  let f (v : Point × ℤ × ℤ) := (grid i v.1 + v.2.1, grid j v.1 + v.2.2)
  have cover : (S.image fun x => (grid i x, grid j x)) ⊆
      (I ×ˢ (D ×ˢ D)).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,hi,hj⟩ := h x hx
    refine Finset.mem_image.mpr ⟨(y,grid i x - grid i y,grid j x - grid j y),
      Finset.mem_product.mpr ⟨hy, Finset.mem_product.mpr ⟨offset hi,offset hj⟩⟩,?_⟩
    simp [f]
  apply (Finset.card_le_card cover).trans
  apply Finset.card_image_le.trans
  have hd : D.card = 11 := by norm_num [D, Int.card_Icc]
  rw [Finset.card_product, Finset.card_product, hd]
  exact (Nat.mul_comm _ _).le

theorem surface {S I : Finset Point} (sep : CompactPairs.spaced S (1/2))
    (a : shadow S I 0 1) (b : shadow S I 0 2) (c : shadow S I 1 2) :
    areaScale S.card ≤ 121 * I.card := by
  have h := three S (grid 0) (grid 1) (grid 2)
    (fun _ hx _ hy => unique sep hx hy)
  have nn : S.card ^ 2 ≤ (121 * I.card) ^ 3 := by
    apply h.trans
    rw [show (121*I.card)^3 = 121*I.card * (121*I.card * (121*I.card)) by ring]
    exact Nat.mul_le_mul (projected a) (Nat.mul_le_mul (projected b) (projected c))
  have hh : (S.card : ℝ)^2 ≤ (121 * (I.card : ℝ))^3 := by exact_mod_cast nn
  have r := Real.rpow_le_rpow (by positivity) hh (show (0 : ℝ) ≤ 1/3 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity),
    show (↑(2 : ℕ) * (1/3 : ℝ)) = 2/3 by norm_num,
    show (↑(3 : ℕ) * (1/3 : ℝ)) = 1 by norm_num, Real.rpow_one] at r
  exact r

end Projection
end Crystal
