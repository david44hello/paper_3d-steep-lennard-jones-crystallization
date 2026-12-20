-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Tiling
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Copies
open Tiling

theorem rep {X : Periodic} {x : Point} (hx : x ∈ X.reps) : x ∈ X.sites := by
  exact ⟨x,hx,0,by simp [Periodic.shift, show (WithLp.toLp 2 (fun _ : Fin 3 => (0 : ℝ)) : Point) = 0 by rfl]⟩

theorem split {X : Periodic} {z : Point} (hz : z ∈ X.sites) :
    ∃ y ∈ X.reps, z - y ∈ L X := by
  obtain ⟨y,hy,j,rfl⟩ := hz
  exact ⟨y,hy,by rw [add_sub_cancel_left]; exact (shifts _ _).mpr ⟨j,rfl⟩⟩

theorem eq {X : Periodic} {x y : Point} (hx : x ∈ X.reps)
    (hy : y ∈ X.reps) (h : x-y ∈ L X) : x = y := by
  let v : L X := ⟨x-y,h⟩
  have e : enumerate X (⟨x,hx⟩,0) = enumerate X (⟨y,hy⟩,v) := by
    apply Subtype.ext
    change x + 0 = y + (x-y)
    abel
  exact congrArg (fun p => p.1.val) ((enumerate X).injective e)

theorem normalized {X Y : Periodic} (h : ∀ j, ∃ i, Y.shift j = X.shift i) :
    L Y ≤ L X := by
  intro x hx
  obtain ⟨j,rfl⟩ := (shifts _ _).mp hx
  exact (shifts _ _).mpr (h j)

def collection (X Y : Periodic) (a : Point) :=
  (Y.reps.filter fun x => x-a ∈ L X).image (fun x => x-a)

theorem mem {X Y : Periodic} {a u : Point} :
    u ∈ collection X Y a ↔ u ∈ L X ∧ a+u ∈ Y.reps := by
  unfold collection
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    simpa only [add_sub_cancel] using (and_comm.mp (Finset.mem_filter.mp hy))
  · rintro ⟨hu,hy⟩
    exact Finset.mem_image.mpr ⟨a+u, Finset.mem_filter.mpr
      ⟨hy, by rwa [add_sub_cancel_left]⟩, add_sub_cancel_left _ _⟩

/-- A representative of the enlarged cell corresponds to exactly one
original site and one copy. The two period bases need not be aligned. -/
theorem count {X Y : Periodic} {a : Point} (ha : a ∈ X.reps)
    (same : Y.sites = X.sites) (sub : L Y ≤ L X) (P : Point → Prop)
    (inv : ∀ x y, x-y ∈ L Y → (P x ↔ P y)) :
    ∑ u ∈ collection X Y a, (X.reps.filter (fun x => P (x+u))).card =
      (Y.reps.filter P).card := by
  let D := collection X Y a
  let S := D ×ˢ X.reps
  have reduce (p : Point × Point) (hp : p ∈ S) :
      ∃ y ∈ Y.reps, (p.2+p.1)-y ∈ L Y := by
    obtain ⟨hu,hx⟩ := Finset.mem_product.mp hp
    apply split
    rw [same]
    exact located (X := X) ⟨_,hx⟩ ⟨_,(mem.mp hu).1⟩
  choose f hf hmod using reduce
  have unique : ∀ p (hp : p ∈ S) q (hq : q ∈ S), f p hp = f q hq → p = q := by
    rintro ⟨u,x⟩ hp ⟨v,y⟩ hq he
    obtain ⟨hu,hx⟩ := Finset.mem_product.mp hp
    obtain ⟨hv,hy⟩ := Finset.mem_product.mp hq
    obtain ⟨h₁,h₂⟩ := mem.mp hu
    obtain ⟨h₃,h₄⟩ := mem.mp hv
    have hd : (x+u) - (y+v) ∈ L Y := by
      have h := (L Y).sub_mem (hmod _ hp) (hmod _ hq)
      rw [he, sub_sub_sub_cancel_right] at h
      exact h
    have ex : x = y := eq hx hy (by
      convert (L X).sub_mem (sub hd) ((L X).sub_mem h₁ h₃) using 1
      abel)
    subst y
    have ea : a+u = a+v := eq h₂ h₄ (by simpa using hd)
    exact Prod.ext (add_left_cancel ea) rfl
  have onto (y : Point) (hy : y ∈ Y.reps) : ∃ p, ∃ hp : p ∈ S, f p hp = y := by
    obtain ⟨x,hx,hshift⟩ := split (X := X) (z := y) (same ▸ rep hy)
    have hya : a+(y-x) ∈ Y.sites := by
      rw [same]
      exact located (X := X) ⟨a,ha⟩ ⟨y-x,hshift⟩
    obtain ⟨z,hz,hz'⟩ := split hya
    have hu : z-a ∈ D := mem.mpr ⟨by
      convert (L X).sub_mem hshift (sub hz') using 1
      abel, by simpa using hz⟩
    have hp : (z-a,x) ∈ S := Finset.mem_product.mpr ⟨hu,hx⟩
    refine ⟨_,hp,eq (hf _ hp) hy ?_⟩
    have hm : x+(z-a)-f (z-a,x) hp ∈ L Y := hmod _ hp
    convert (L Y).neg_mem ((L Y).add_mem hm hz') using 1
    abel
  have sum : (∑ p ∈ S, if P (p.2+p.1) then 1 else 0) =
      ∑ y ∈ Y.reps, if P y then 1 else 0 := by
    refine Finset.sum_bij f hf unique onto ?_
    intro p hp
    simp only [inv _ _ (hmod _ hp)]
  unfold S D at sum
  rw [Finset.sum_product] at sum
  simpa [← Finset.sum_filter] using sum

end Copies
end Crystal
