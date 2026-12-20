-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Normalized
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Tiling
open MeasureTheory Module
open scoped Pointwise ENNReal

abbrev unitBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
abbrev basis (X : Periodic) := unitBasis.map X.frame
abbrev L (X : Periodic) := Submodule.span ℤ (Set.range (basis X))
abbrev domain (X : Periodic) := ZSpan.fundamentalDomain (basis X)

theorem coord (X : Periodic) (x : Point) (i : Fin 3) :
    (basis X).repr x i = X.frame.symm x i := by
  rw [basis,Basis.map_repr]
  rfl

theorem shifts (X : Periodic) (x : Point) : x ∈ L X ↔ ∃ j, x = X.shift j := by
  rw [L, Basis.mem_span_iff_repr_mem]
  simp only [coord,Set.mem_range]
  constructor
  · intro h
    choose j hj using h
    refine ⟨j,X.frame.symm.injective ?_⟩
    rw [Periodic.shift,LinearEquiv.symm_apply_apply]
    ext i
    exact (hj i).symm
  · rintro ⟨j,rfl⟩ i
    rw [Periodic.shift,LinearEquiv.symm_apply_apply]
    exact ⟨j i,rfl⟩

theorem volume_formula (X : Periodic) :
    volume.real (domain X) = X.cellVolume * volume.real (ZSpan.fundamentalDomain unitBasis) := by
  rw [domain,ZSpan.measureReal_fundamentalDomain _ _ unitBasis]
  change |unitBasis.det (X.frame.toLinearMap ∘ unitBasis)| * _ = _
  rw [Basis.det_comp, Basis.det_self,mul_one]
  rfl

theorem located {X : Periodic} (x : X.reps) (v : L X) :
    (x.val + v.val) ∈ X.sites := by
  obtain ⟨j,hj⟩ := (shifts X v.val).mp v.property
  exact ⟨x.val,x.property,j,congrArg (x.val + ·) hj⟩

theorem recover {X : Periodic} (x : X.reps) (v : L X) :
    ZSpan.fract (basis X) ((x.val + v.val) - X.origin) = x.val - X.origin := by
  rw [add_sub_right_comm,ZSpan.fract_add_ZSpan _ _ v.property, ZSpan.fract_eq_self]
  intro i
  rw [coord]
  exact X.inCell _ x.property i

def enumerate (X : Periodic) : (X.reps × L X) ≃ X.sites :=
  Equiv.ofBijective (fun (x : X.reps × L X) => ⟨x.1.val + x.2.val,located x.1 x.2⟩) (by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ h
      have eq : x.val + v.val = y.val + w.val := congrArg Subtype.val h
      have hxy : x = y := by
        apply Subtype.ext
        suffices x.val - X.origin = y.val - X.origin from sub_left_inj.mp this
        rw [← recover x v,eq,recover]
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
    · rintro ⟨z,x,hx,j,rfl⟩
      exact ⟨(⟨x,hx⟩,⟨X.shift j,(shifts X _).mpr ⟨j,rfl⟩⟩),rfl⟩)

theorem sumSites (X : Periodic) (f : Point → ℝ≥0∞) :
    ∑' z : X.sites, f z = ∑ x ∈ X.reps, ∑' v : L X, f (x + v.val) := by
  rw [← (enumerate X).tsum_eq (fun z : X.sites => f z), ENNReal.tsum_prod',tsum_fintype]
  exact Finset.sum_attach X.reps (fun x => ∑' v : L X, f (x + v.val))

/-- The volume of overlap of two fundamental cells, with the second
translated by a site. It can be summed in either periodic representation. -/
def overlap (X Y : Periodic) (x : Point) : ℝ≥0∞ :=
  volume ((x +ᵥ domain Y) ∩ domain X)

theorem count (X : Periodic) : Countable (L X).toAddSubgroup := by
  change Set.Countable (L X : Set Point)
  apply (Set.countable_range X.shift).mono
  intro x hx
  obtain ⟨j,hj⟩ := (shifts X x).mp hx
  exact Set.mem_range.mpr ⟨j,hj.symm⟩

theorem first (X Y : Periodic) (x : Point) :
    ∑' v : L X, overlap X Y (x + v.val) = volume (domain Y) := by
  let _ := count X
  have h := (ZSpan.isAddFundamentalDomain' (basis X) volume).measure_eq_tsum (x +ᵥ domain Y)
  rw [measure_vadd] at h
  refine Eq.trans (tsum_congr fun v => ?_) h.symm
  change overlap X Y (x + v.val) = volume ((v.val +ᵥ (x +ᵥ domain Y)) ∩ domain X)
  rw [overlap, vadd_vadd, add_comm]

theorem second (X Y : Periodic) (x : Point) :
    ∑' v : L Y, overlap X Y (x + v.val) = volume (domain X) := by
  let _ := count Y
  have h := (ZSpan.isAddFundamentalDomain' (basis Y) volume).measure_eq_tsum'
    ((-x) +ᵥ domain X)
  rw [measure_vadd] at h
  refine Eq.trans (tsum_congr fun v => ?_) h.symm
  change overlap X Y (x + v.val) = volume (((-x) +ᵥ domain X) ∩ (v.val +ᵥ domain Y))
  rw [← measure_vadd volume x, Set.vadd_set_inter, vadd_vadd, vadd_vadd, add_neg_cancel,
    zero_vadd,Set.inter_comm]
  rfl

def constantOnCopies (X : Periodic) {E : Type} (w : Point → E) : Prop :=
  ∀ x ∈ X.reps, ∀ v : L X, w (x + v.val) = w x

theorem weighed (X : Periodic) (w kernel : Point → ℝ≥0∞)
    (hw : constantOnCopies X w) (mass : ℝ≥0∞)
    (tile : ∀ x, ∑' v : L X, kernel (x + v.val) = mass) :
    ∑' z : X.sites, w z * kernel z = (∑ x ∈ X.reps, w x) * mass := by
  rw [sumSites X (fun z => w z * kernel z),Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [hw x hx,ENNReal.tsum_mul_left,tile]

theorem balance {X Y : Periodic} (h : X.sites = Y.sites) (w : Point → ℝ≥0∞)
    (hx : constantOnCopies X w) (hy : constantOnCopies Y w) :
    (∑ x ∈ X.reps, w x) * volume (domain Y) = (∑ y ∈ Y.reps, w y) * volume (domain X) := by
  rw [← weighed X _ _ hx _ (first X Y), ← weighed Y _ _ hy _ (second X Y)]
  exact congrArg (fun S : Set Point => ∑' z : S, w z * overlap X Y z) h

theorem unit_positive : 0 < volume.real (ZSpan.fundamentalDomain unitBasis) :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero unitBasis)
    (ZSpan.fundamentalDomain_isBounded unitBasis).measure_lt_top.ne

theorem positive_balance {X Y : Periodic} (h : X.sites = Y.sites) (w : Point → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hx : constantOnCopies X w) (hy : constantOnCopies Y w) :
    (∑ x ∈ X.reps, w x) * Y.cellVolume = (∑ y ∈ Y.reps, w y) * X.cellVolume := by
  have raw := balance h (fun x => ENNReal.ofReal (w x))
    (fun x h₁ v => congrArg ENNReal.ofReal (hx x h₁ v))
    (fun y h₂ v => congrArg ENNReal.ofReal (hy y h₂ v))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x),
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x)] at raw
  have val := congrArg ENNReal.toReal raw
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hw x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hw x),
    ← measureReal_def, ← measureReal_def,volume_formula,volume_formula,
    ← mul_assoc,← mul_assoc] at val
  exact mul_right_cancel₀ unit_positive.ne' val

theorem real_balance {X Y : Periodic} (h : X.sites = Y.sites) (w : Point → ℝ)
    (hx : constantOnCopies X w) (hy : constantOnCopies Y w) :
    (∑ x ∈ X.reps, w x) * Y.cellVolume = (∑ y ∈ Y.reps, w y) * X.cellVolume := by
  have pos := positive_balance h (fun x => max (w x) 0) (fun _ => le_max_right _ _)
    (fun x h₁ v => by simp only [hx x h₁ v]) (fun y h₂ v => by simp only [hy y h₂ v])
  have neg := positive_balance h (fun x => max (-w x) 0) (fun _ => le_max_right _ _)
    (fun x h₁ v => by simp only [hx x h₁ v]) (fun y h₂ v => by simp only [hy y h₂ v])
  have split (S : Finset Point) : ∑ x ∈ S, w x =
      ∑ x ∈ S, max (w x) 0 - ∑ x ∈ S, max (-w x) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total 0 (w x) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  rw [split X.reps,split Y.reps,sub_mul,sub_mul,pos,neg]

theorem sameVolume {X Y : Periodic} (h : X.sites = Y.sites) : X.volume = Y.volume := by
  have ones := real_balance h (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at ones
  apply (div_eq_div_iff X.n_pos.ne' Y.n_pos.ne').mpr
  rw [mul_comm,mul_comm Y.cellVolume]
  exact ones.symm

theorem add_shift {X : Periodic} {x : Point} (hx : x ∈ X.sites)
    (v : L X) : x + v.val ∈ X.sites := by
  obtain ⟨y,hy,j,rfl⟩ := hx
  rw [add_assoc]
  exact located (X := X) ⟨y,hy⟩ (⟨X.shift j,(shifts X _).mpr ⟨j,rfl⟩⟩ + v)

theorem along_periods (X : Periodic) (W : Potential) :
    constantOnCopies X (pointedEnergy W X.sites) := by
  intro x _ v
  let f := Equiv.addRight v.val
  have hf : f '' X.sites = X.sites := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact add_shift hz v
    · intro hy
      exact ⟨y+(-v).val,add_shift hy (-v),neg_add_cancel_right _ _⟩
  have h : pointedEnergy W X.sites (f x) = 1 * pointedEnergy W X.sites x :=
    changePointed f hf fun y _ => by
      change W (dist (x+v.val) (y+v.val)) = _
      rw [dist_add_right,one_mul]
  rw [one_mul] at h
  exact h

theorem cell_pos (X : Periodic) : 0 < X.cellVolume := by
  unfold Periodic.cellVolume
  rw [← LinearEquiv.coe_det]
  exact abs_pos.mpr (Units.ne_zero _)

/-- Fundamental-cell independence, without any divisibility restriction
on the two presentations of the same site set. -/
theorem sameEnergy {X Y : Periodic} (h : X.sites = Y.sites) (W : Potential) :
    X.energy W = Y.energy W := by
  have hy : constantOnCopies Y (pointedEnergy W X.sites) := by
    rw [h]
    exact along_periods Y W
  have balance' := real_balance h _ (along_periods X W) hy
  have hE : X.total W * Y.cellVolume = Y.total W * X.cellVolume := by
    unfold Periodic.total
    rw [← h]
    exact balance'
  have ones := (div_eq_div_iff X.n_pos.ne' Y.n_pos.ne').mp (sameVolume h)
  apply (div_eq_div_iff X.n_pos.ne' Y.n_pos.ne').mpr
  apply mul_right_cancel₀ (cell_pos X).ne'
  rw [mul_assoc,mul_comm (Y.n : ℝ),ones,← mul_assoc,hE]
  ring

theorem invariant (W : Potential) : repeatInvariant W :=
  fun _ _ h _ => ⟨sameEnergy h W,sameVolume h⟩

end Tiling

end Crystal
