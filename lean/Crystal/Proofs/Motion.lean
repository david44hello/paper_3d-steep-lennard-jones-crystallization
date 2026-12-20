-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Tiling
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Motion
variable (f : Point ≃ᵢ Point) (X : Periodic)

def rotation := f.toRealAffineIsometryEquiv.linearIsometryEquiv

theorem map_diff (x y : Point) : rotation f (x-y) = f x - f y :=
  f.toRealAffineIsometryEquiv.map_vsub x y

theorem map_sum (x y : Point) : f (x+y) = f x + rotation f y := by
  rw [add_comm,add_comm (f x)]
  exact f.toRealAffineIsometryEquiv.map_vadd x y

def move : Periodic where
  origin := f X.origin
  frame := X.frame.trans (rotation f).toLinearEquiv
  reps := X.reps.image f
  inhabitedCell := X.inhabitedCell.image _
  inCell := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    change X.frame.symm ((rotation f).symm (f x - f X.origin)) i ∈ _
    rw [← map_diff,LinearIsometryEquiv.symm_apply_apply]
    exact X.inCell x hx i

theorem pop : (move f X).n = X.n := Finset.card_image_of_injective _ f.injective

theorem sites : (move f X).sites = f '' X.sites := by
  ext y
  constructor
  · rintro ⟨a,ha,j,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x+X.shift j,⟨x,hx,j,rfl⟩,map_sum f x (X.shift j)⟩
  · rintro ⟨_,⟨x,hx,j,rfl⟩,rfl⟩
    exact ⟨f x,Finset.mem_image_of_mem _ hx,j,map_sum f x (X.shift j)⟩

theorem volume : (move f X).volume = X.volume := by
  have det : |LinearMap.det (rotation f).toLinearIsometry.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det, LinearIsometry.normDet_eq_one]
  have frame : (move f X).frame.toLinearMap =
      (rotation f).toLinearIsometry.toLinearMap.comp X.frame.toLinearMap := rfl
  unfold Periodic.volume Periodic.cellVolume
  rw [pop,frame,LinearMap.det_comp,abs_mul,det,one_mul]

theorem energy (W : Potential) : (move f X).energy W = X.energy W := by
  unfold Periodic.energy Periodic.total
  rw [pop,sites]
  congr 1
  change (∑ z ∈ X.reps.image f, _) = _
  rw [Finset.sum_image f.injective.injOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : pointedEnergy W (f '' X.sites) (f x) = 1 * pointedEnergy W X.sites x :=
    changePointed f.toEquiv rfl fun y _ => by
      change W (dist (f x) (f y)) = _
      rw [f.dist_eq,one_mul]
  exact h.trans (one_mul _)

theorem invariant {U V : Periodic} (h : congruent U.sites V.sites) (W : Potential) :
    U.volume = V.volume ∧ U.energy W = V.energy W := by
  obtain ⟨g,hg⟩ := h
  have eq := (sites g U).trans hg
  exact ⟨(volume g U).symm.trans (Tiling.sameVolume eq),
    (energy g U W).symm.trans (Tiling.sameEnergy eq W)⟩

end Motion

end Crystal
