-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Winners
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- Relabel all sites, including nonzero images of the root. The scalar
identity is required only on distinct pairs. -/
theorem changePointed {W V : Potential} {S U : Set Point}
    {x : Point} {m : ℝ} (f : Point ≃ Point) (hf : f '' S = U)
    (cost : ∀ y : Point, y ≠ x → V (dist (f x) (f y)) = m * W (dist x y)) :
    pointedEnergy V U (f x) = m * pointedEnergy W S x := by
  let e : {y // y ∈ S ∧ y ≠ x} ≃ {z // z ∈ U ∧ z ≠ f x} := f.subtypeEquiv
    (fun y => by
      rw [← hf, f.injective.ne_iff]
      refine and_congr_left' ⟨fun hy => Set.mem_image_of_mem f hy, ?_⟩
      rintro ⟨z,hz,eq⟩
      exact f.injective eq ▸ hz)
  unfold pointedEnergy
  rw [← e.tsum_eq (fun z => V (dist (f x) z.val)), ← mul_div_assoc, ← tsum_mul_left]
  exact congrArg (· / 2) (tsum_congr fun y => cost y.val y.property.2)

namespace Dilate

variable {t m : ℝ} {W V : Potential}

def scale (ht : 0 < t) : Point ≃ₗ[ℝ] Point where
  toFun x := t • x
  invFun x := t⁻¹ • x
  left_inv x := inv_smul_smul₀ ht.ne' x
  right_inv x := smul_inv_smul₀ ht.ne' x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

def cloud (t : ℝ) (S : Set Point) := (fun x : Point => t • x) '' S

def cell (ht : 0 < t) (X : Periodic) : Periodic where
  origin := t • X.origin
  frame := X.frame.trans (scale ht)
  reps := X.reps.image (fun x => t • x)
  inhabitedCell := X.inhabitedCell.image _
  inCell := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    change X.frame.symm (t⁻¹ • (t • x - t • X.origin)) i ∈ _
    rw [← smul_sub, inv_smul_smul₀ ht.ne']
    exact X.inCell x hx i

theorem population (ht : 0 < t) (X : Periodic) : (cell ht X).n = X.n :=
  Finset.card_image_of_injective _ (smul_right_injective Point ht.ne')

theorem volume (ht : 0 < t) (X : Periodic) : (cell ht X).volume = t^3 * X.volume := by
  have frame : (cell ht X).frame.toLinearMap = t • X.frame.toLinearMap := by
    ext x : 1
    rfl
  unfold Periodic.volume Periodic.cellVolume
  rw [population,frame,LinearMap.det_smul,finrank_euclideanSpace_fin,abs_mul,
    abs_of_pos (pow_pos ht _),mul_div_assoc]

theorem sites (ht : 0 < t) (X : Periodic) : (cell ht X).sites = cloud t X.sites := by
  ext y
  constructor
  · rintro ⟨z,hz,j,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x + X.shift j, ⟨x,hx,j,rfl⟩, smul_add t x (X.shift j)⟩
  · rintro ⟨_,⟨x,hx,j,rfl⟩,rfl⟩
    exact ⟨t • x,Finset.mem_image_of_mem _ hx,j,smul_add t x (X.shift j)⟩

def relates (W V : Potential) (t m : ℝ) : Prop := ∀ r, 0 < r → V (t*r) = m * W r

theorem pointed (ht : 0 < t) (rel : relates W V t m) (S : Set Point) (x : Point) :
    pointedEnergy V (cloud t S) (t • x) = m * pointedEnergy W S x := by
  apply changePointed (scale ht).toEquiv rfl
  intro y hy
  change V (dist (t • x) (t • y)) = _
  rw [dist_smul₀,Real.norm_of_nonneg ht.le,rel _ (dist_pos.mpr hy.symm)]

theorem energy (ht : 0 < t) (rel : relates W V t m) (X : Periodic) :
    (cell ht X).energy V = m * X.energy W := by
  unfold Periodic.energy Periodic.total
  rw [population,sites,← mul_div_assoc]
  congr 1
  change (∑ y ∈ X.reps.image (fun x => t • x), _) = _
  rw [Finset.sum_image (smul_right_injective Point ht.ne').injOn, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => pointed ht rel X.sites x)

theorem changeUnits (ht : 0 < t) (hm : 0 < m) (rel : relates W V t m) (X : Periodic)
    (P : ℝ) : enthalpy V P (cell ht X) = m * enthalpy W (P*t^3/m) X := by
  rw [enthalpy,enthalpy,energy ht rel,volume ht]
  field_simp

theorem fcc_image (ht : 0 < t) (z : ℝ) : cloud t (fcc z) = fcc (t*z) := by
  ext x
  constructor
  · rintro ⟨y,⟨j,hj,hy⟩,rfl⟩
    refine ⟨j,hj,fun i => ?_⟩
    change t * y i = _
    rw [hy]
    ring
  · rintro ⟨j,hj,hx⟩
    refine ⟨t⁻¹ • x,⟨j,hj,fun i => ?_⟩,smul_inv_smul₀ ht.ne' x⟩
    change t⁻¹ * x i = _
    rw [hx]
    field_simp

theorem equivariant (ht : 0 < t) {S U : Set Point} (h : congruent (cloud t S) (cloud t U)) :
    congruent S U := by
  obtain ⟨f,hf⟩ := h
  let g := (scale ht).toEquiv.trans (f.toEquiv.trans (scale ht).symm.toEquiv)
  have iso : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (t⁻¹ • f (t • x)) (t⁻¹ • f (t • y)) = _
    rw [dist_smul₀,f.dist_eq,dist_smul₀,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_cancel_left₀ ht.ne']
  refine ⟨⟨g,iso⟩,?_⟩
  change g '' S = U
  have key : g '' S = (fun x : Point => t⁻¹ • x) '' (f '' cloud t S) := by
    rw [cloud,Set.image_image,Set.image_image]
    rfl
  rw [key,hf,cloud,Set.image_image]
  simp [inv_smul_smul₀ ht.ne']

theorem fcc_site (ht : 0 < t) (rel : relates W V t m) (z : ℝ) :
    siteEnergy V (fcc (t*z)) = m * siteEnergy W (fcc z) := by
  simpa only [siteEnergy,smul_zero,fcc_image ht] using pointed ht rel (fcc z) 0

end Dilate

end Crystal
