-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Padded
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Block
open Tiling

abbrev Index := Fin 3 → ℤ
def line (k : ℕ) := Finset.Ico (0 : ℤ) (k : ℤ)
def box (k : ℕ) : Finset Index := Fintype.piFinset fun _ => line k

theorem lineCount (k : ℕ) : (line k).card = k := by simp [line, Int.card_Ico]
theorem boxCount (k : ℕ) : (box k).card = k^3 := by
  rw [box, Fintype.card_piFinset_const, lineCount]

theorem slab (k : ℕ) (i : Fin 3) (J : Finset ℤ) :
    ((box k).filter fun u => u i ∈ J).card ≤ J.card * k^2 := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (box k) J (fun u => u i)]
  have bound (j : ℤ) : ((box k).filter fun u => u i = j).card ≤ k^2 := by
    rw [box, Fintype.card_filter_piFinset_const, lineCount, Fintype.card_fin]
    split <;> simp
  exact (Finset.sum_le_sum fun j _ => bound j).trans (by simp)

theorem rim (k n : ℕ) (v : Index) (hv : ∀ i, |v i| ≤ (n : ℤ)) :
    ((box k).filter fun u => v + u ∉ box k).card ≤ 6 * n * k^2 := by
  let J := Finset.Ico (0 : ℤ) n ∪ Finset.Ico ((k : ℤ) - n) k
  have hj : J.card ≤ 2*n := by
    apply (Finset.card_union_le _ _).trans
    simp [Int.card_Ico, two_mul]
  have hsub : ((box k).filter fun u => v+u ∉ box k) ⊆
      Finset.univ.biUnion fun i => (box k).filter fun u => u i ∈ J := by
    intro u hu
    obtain ⟨hin,hout⟩ := Finset.mem_filter.mp hu
    rw [box,Fintype.mem_piFinset] at hout
    obtain ⟨i,hi⟩ := not_forall.mp hout
    have ha := Fintype.mem_piFinset.mp hin i
    have hb := abs_le.mp (hv i)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hin, ?_⟩⟩
    simp only [J,line,Finset.mem_union,Finset.mem_Ico,Pi.add_apply] at ha hi ⊢
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hle (i : Fin 3) := (slab k i J).trans (Nat.mul_le_mul_right _ hj)
  apply (Finset.sum_le_sum fun i _ => hle i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

def site (X : Periodic) (t : Point × Index) := t.1 + X.shift t.2
def points (X : Periodic) (k : ℕ) := (X.reps ×ˢ box k).image (site X)

theorem shiftAdd (X : Periodic) (u v : Index) : X.shift (u+v) = X.shift u + X.shift v := by
  unfold Periodic.shift
  rw [← map_add]
  congr 1
  ext i
  simp

theorem shiftInj (X : Periodic) : Function.Injective X.shift := by
  intro i j he
  have h := X.frame.injective he
  funext a
  have e : (i a : ℝ) = ↑(j a) := congrArg (fun z : Point => z a) h
  exact_mod_cast e

theorem siteInj (X : Periodic) (k : ℕ) :
    Set.InjOn (site X) ↑(X.reps ×ˢ box k) := by
  rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
  have hx := (Finset.mem_product.mp hxi).1
  have hy := (Finset.mem_product.mp hyj).1
  let v : L X := ⟨X.shift i, (shifts X _).mpr ⟨i,rfl⟩⟩
  let w : L X := ⟨X.shift j, (shifts X _).mpr ⟨j,rfl⟩⟩
  have h : enumerate X (⟨x,hx⟩,v) = enumerate X (⟨y,hy⟩,w) := Subtype.ext he
  have eq := (enumerate X).injective h
  exact Prod.ext (congrArg (fun z => z.1.val) eq)
    (shiftInj X (congrArg (fun z => z.2.val) eq))

theorem size (X : Periodic) (k : ℕ) : (points X k).card = X.n * k^3 := by
  rw [points,Finset.card_image_iff.mpr (siteInj X k),Finset.card_product,boxCount]
  rfl

/-- Cells with a missing partner are confined to a union of boundary slabs.
The width is controlled by distance in the physical crystal. -/
theorem missing (X : Periodic) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ X.reps, ∀ y ∈ X.sites, ∀ k : ℕ,
      (((box k).filter (fun u => y + X.shift u ∉ points X k)).card : ℝ) ≤
        (k : ℝ)^2 * (6 * (2 + A * dist x y)) := by
  obtain ⟨A,hA,hbound⟩ := SemilinearMapClass.bound_of_continuous
    X.frame.symm.toLinearMap X.frame.symm.toLinearMap.continuous_of_finiteDimensional
  refine ⟨A,hA,?_⟩
  intro x hx y hy k
  obtain ⟨z,hz,v,rfl⟩ := hy
  let y := z + X.shift v
  let r := 1 + A * dist x y
  let n := ⌈r⌉₊
  have hn : r ≤ (n : ℝ) := Nat.le_ceil r
  have hv (i : Fin 3) : |v i| ≤ (n : ℤ) := by
    have hx' := X.inCell x hx i
    have hz' := X.inCell z hz i
    have hm : |X.frame.symm (y-x) i| ≤ A * dist x y := by
      rw [dist_comm, dist_eq_norm]
      exact (PiLp.norm_apply_le (X.frame.symm (y-x)) i).trans (hbound _)
    have he : X.frame.symm (y-x) i =
        X.frame.symm (z-X.origin) i - X.frame.symm (x-X.origin) i + v i := by
      rw [show y-x = (z-X.origin) - (x-X.origin) + X.shift v by unfold y; abel]
      rw [map_add,map_sub,Periodic.shift,LinearEquiv.symm_apply_apply]
      rfl
    rw [he,abs_le] at hm
    have hh : |(v i : ℝ)| ≤ r := by
      unfold r
      rw [abs_le]
      constructor <;> linarith [hx'.1,hx'.2,hz'.1,hz'.2,hm.1,hm.2]
    exact_mod_cast hh.trans hn
  have hsub : ((box k).filter fun u => y + X.shift u ∉ points X k) ⊆
      ((box k).filter fun u => v+u ∉ box k) := by
    intro u hu
    obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hi,fun h => ho ?_⟩
    exact Finset.mem_image.mpr ⟨(z,v+u),Finset.mem_product.mpr ⟨hz,h⟩,
      by unfold site y; simp only [shiftAdd,add_assoc]⟩
  have nat := (Finset.card_le_card hsub).trans (rim k n v hv)
  have hreal := (Nat.cast_le (α := ℝ)).mpr nat
  push_cast at hreal
  apply hreal.trans
  have hh : (n : ℝ) ≤ 2 + A * dist x y := by
    have hr : 0 ≤ r := by unfold r; positivity
    have h := Nat.ceil_lt_add_one hr
    change (n : ℝ) < r+1 at h
    unfold r at h
    linarith only [h]
  rw [mul_comm ((k : ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)

end Block
end Crystal
