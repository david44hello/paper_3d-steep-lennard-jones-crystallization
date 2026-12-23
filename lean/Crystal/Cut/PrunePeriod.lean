-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Blocks
public import Mathlib

/-!
# Larger periods and maximal separated subsets

A periodic set is represented with a period whose nonzero shifts are long. In such a cell there
is a maximal set of representatives whose periodic copies are separated.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Pruning
open Filter Topology
open scoped Classical
open Block (Index)

/-- All translates of a set of points by the period. -/
def orbit (X : Periodic) (T : Finset Point) : Set Point :=
  {x | ∃ y ∈ T, ∃ j, x = y + X.shift j}

theorem shift_zero (X : Periodic) : X.shift 0 = 0 := by
  have h := Block.shiftAdd X 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem shift_neg (X : Periodic) (j : Index) : X.shift (-j) = -X.shift j := by
  have h := Block.shiftAdd X (-j) j
  rw [neg_add_cancel,shift_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem shift_sub (X : Periodic) (i j : Index) : X.shift (i-j) = X.shift i - X.shift j := by
  rw [sub_eq_add_neg,Block.shiftAdd,shift_neg,← sub_eq_add_neg]

theorem orbit_base {X : Periodic} {T : Finset Point} {x : Point} (hx : x ∈ T) : x ∈ orbit X T :=
  ⟨x,hx,0,by rw [shift_zero,add_zero]⟩

theorem orbit_shift {X : Periodic} {T : Finset Point} {x : Point} (hx : x ∈ orbit X T)
    (j : Index) : x + X.shift j ∈ orbit X T := by
  obtain ⟨y,hy,i,rfl⟩ := hx
  exact ⟨y,hy,i+j,by rw [Block.shiftAdd,add_assoc]⟩

theorem orbit_sites {X : Periodic} {T : Finset Point} (hT : T ⊆ X.reps) :
    orbit X T ⊆ X.sites := by
  rintro _ ⟨y,hy,j,rfl⟩
  exact ⟨y,hT hy,j,rfl⟩

/-- Representatives and shifts are determined by a site. -/
theorem orbit_unique {X : Periodic} {x y : Point} (hx : x ∈ X.reps) (hy : y ∈ X.reps)
    {i j : Index} (h : x + X.shift i = y + X.shift j) : x = y ∧ i = j := by
  have e : x = y := Copies.eq hx hy ((Tiling.shifts X _).mpr ⟨j-i,by
    rw [shift_sub,sub_eq_sub_iff_add_eq_add,h,add_comm]⟩)
  subst e
  exact ⟨rfl,Block.shiftInj X (add_left_cancel h)⟩

/-- A cell with the same period and fewer representatives. -/
def restrict (X : Periodic) (T : Finset Point) (hn : T.Nonempty) (hT : T ⊆ X.reps) :
    Periodic where
  origin := X.origin
  frame := X.frame
  reps := T
  inhabitedCell := hn
  inCell x hx := X.inCell x (hT hx)

/-- The same sites with all periods multiplied by a natural number. -/
def multiple (X : Periodic) (N : ℕ) (hN : (0:ℝ) < N) : Periodic where
  origin := X.origin
  frame := X.frame.trans (Dilate.scale hN)
  reps := Block.points X N
  inhabitedCell := by
    refine (X.inhabitedCell.product ⟨0,?_⟩).image _
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ⟨le_rfl,?_⟩
    change (0:ℤ) < N
    exact_mod_cast hN
  inCell := by
    intro y hy i
    obtain ⟨⟨x,u⟩,hxu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx,hu⟩ := Finset.mem_product.mp hxu
    have hu' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu i)
    have hc := X.inCell x hx i
    have e : (X.frame.trans (Dilate.scale hN)).symm (Block.site X (x,u) - X.origin) i =
        (N:ℝ)⁻¹ * (X.frame.symm (x - X.origin) i + u i) := by
      change X.frame.symm ((N:ℝ)⁻¹ • (x + X.shift u - X.origin)) i = _
      rw [map_smul,add_sub_right_comm,map_add,Periodic.shift,LinearEquiv.symm_apply_apply]
      rfl
    rw [e]
    have lo : (0:ℝ) ≤ u i := by exact_mod_cast hu'.1
    have hi : (u i : ℝ) + 1 ≤ N := by exact_mod_cast hu'.2
    refine ⟨mul_nonneg (inv_nonneg.mpr hN.le) (add_nonneg hc.1 lo),?_⟩
    rw [inv_mul_lt_iff₀ hN,mul_one]
    linarith only [hc.2,hi]

theorem multiple_shift (X : Periodic) (N : ℕ) (hN : (0:ℝ) < N) (j : Index) :
    (multiple X N hN).shift j = X.shift fun i => (N:ℤ) * j i := by
  change (N:ℝ) • X.frame _ = X.frame _
  rw [← map_smul]
  congr 1
  ext i
  simp

theorem multiple_smul (X : Periodic) (N : ℕ) (hN : (0:ℝ) < N) (j : Index) :
    (multiple X N hN).shift j = (N:ℝ) • X.shift j := rfl

theorem multiple_sites (X : Periodic) (N : ℕ) (hN : (0:ℝ) < N) :
    (multiple X N hN).sites = X.sites := by
  have hN' : 0 < (N:ℤ) := by exact_mod_cast hN
  ext y
  constructor
  · rintro ⟨z,hz,j,rfl⟩
    obtain ⟨⟨x,u⟩,hxu,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨x,(Finset.mem_product.mp hxu).1,u + fun i => (N:ℤ) * j i,?_⟩
    rw [multiple_shift,Block.shiftAdd,← add_assoc]
    rfl
  · rintro ⟨x,hx,k,rfl⟩
    refine ⟨x + X.shift (fun i => k i % N),Finset.mem_image.mpr ⟨(x,fun i => k i % N),
      Finset.mem_product.mpr ⟨hx,Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr
        ⟨Int.emod_nonneg _ hN'.ne',Int.emod_lt_of_pos _ hN'⟩⟩,rfl⟩,fun i => k i / N,?_⟩
    rw [multiple_shift,add_assoc,← Block.shiftAdd]
    congr 2
    funext i
    exact (Int.emod_add_mul_ediv (k i) N).symm

/-- The period can be enlarged until all nonzero shifts are long. -/
theorem enlarge (X : Periodic) (R : ℝ) : ∃ Y : Periodic, Y.sites = X.sites ∧
    (∀ j, ∃ i, Y.shift j = X.shift i) ∧ ∀ j, j ≠ 0 → R ≤ ‖Y.shift j‖ := by
  obtain ⟨M,hM,hbound⟩ := SemilinearMapClass.bound_of_continuous
    X.frame.symm.toLinearMap X.frame.symm.toLinearMap.continuous_of_finiteDimensional
  let N := ⌈|R| * M⌉₊ + 1
  have hN : (0:ℝ) < N := by positivity
  refine ⟨multiple X N hN,multiple_sites X N hN,fun j => ⟨_,multiple_shift X N hN j⟩,
    fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := Padded.normShift hj
  have one : 1 ≤ M * ‖X.shift j‖ := by
    have h := hbound (X.shift j)
    have e : X.frame.symm.toLinearMap (X.shift j) = WithLp.toLp 2 fun i => (j i : ℝ) :=
      X.frame.symm_apply_apply _
    rw [e] at h
    exact hi.trans ((PiLp.norm_apply_le (WithLp.toLp 2 fun i => (j i : ℝ) : Point) i).trans h)
  have big : |R| * M ≤ N := by
    have h := Nat.le_ceil (|R| * M)
    have e : (N:ℝ) = ⌈|R| * M⌉₊ + 1 := by unfold N; push_cast; rfl
    linarith only [h,e]
  rw [multiple_smul,norm_smul,Real.norm_of_nonneg hN.le]
  calc R ≤ |R| * 1 := by rw [mul_one]; exact le_abs_self R
    _ ≤ |R| * (M * ‖X.shift j‖) := mul_le_mul_of_nonneg_left one (abs_nonneg R)
    _ = |R| * M * ‖X.shift j‖ := by ring
    _ ≤ N * ‖X.shift j‖ := mul_le_mul_of_nonneg_right big (norm_nonneg _)

theorem dist_shift (X : Periodic) (x y : Point) (i j : Index) :
    dist (x + X.shift i) (y + X.shift j) = dist x (y + X.shift (j-i)) := by
  rw [shift_sub,dist_eq_norm,dist_eq_norm]
  congr 1
  abel

/-- Distinct translates of one point are as far apart as the shortest period. -/
theorem single_sep {X : Periodic} {t : ℝ} (large : ∀ j, j ≠ 0 → t ≤ ‖X.shift j‖) (x : Point)
    {i j : Index} (h : x + X.shift i ≠ x + X.shift j) :
    t ≤ dist (x + X.shift i) (x + X.shift j) := by
  rw [dist_shift,dist_eq_norm,← norm_neg,neg_sub,add_sub_cancel_left]
  exact large _ fun e => h (by rw [sub_eq_zero.mp e])

/-- A maximal set of representatives with separated orbit. -/
theorem maximal_orbit (X : Periodic) {t : ℝ} (large : ∀ j, j ≠ 0 → t ≤ ‖X.shift j‖) :
    ∃ T ⊆ X.reps, T.Nonempty ∧ (∀ x ∈ orbit X T, ∀ y ∈ orbit X T, x ≠ y → t ≤ dist x y) ∧
      ∀ y ∈ X.reps, y ∉ T → ∃ z ∈ orbit X T, dist y z < t := by
  let good (T : Finset Point) : Prop :=
    T.Nonempty ∧ ∀ x ∈ orbit X T, ∀ y ∈ orbit X T, x ≠ y → t ≤ dist x y
  obtain ⟨x₀,hx₀⟩ := X.inhabitedCell
  have start : {x₀} ∈ X.reps.powerset.filter good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀),
      Finset.singleton_nonempty _,?_⟩
    rintro _ ⟨a,ha,i,rfl⟩ _ ⟨c,hc,j,rfl⟩ hne
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hc] at hne ⊢
    exact single_sep large x₀ hne
  obtain ⟨T,hT,max⟩ := Finset.exists_max_image _ Finset.card ⟨_,start⟩
  obtain ⟨hsub,hne,hsep⟩ := Finset.mem_filter.mp hT
  refine ⟨T,Finset.mem_powerset.mp hsub,hne,hsep,fun y hy hyT => ?_⟩
  by_contra! far
  have mem : insert y T ∈ X.reps.powerset.filter good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hy (Finset.mem_powerset.mp hsub)),Finset.insert_nonempty _ _,?_⟩
    rintro _ ⟨a,ha,i,rfl⟩ _ ⟨c,hc,j,rfl⟩ hac
    rcases Finset.mem_insert.mp ha with ea | ha'
    · rcases Finset.mem_insert.mp hc with ec | hc'
      · rw [ea,ec] at hac ⊢
        exact single_sep large _ hac
      · rw [ea,dist_shift]
        exact far _ ⟨c,hc',_,rfl⟩
    · rcases Finset.mem_insert.mp hc with ec | hc'
      · rw [ec,dist_comm,dist_shift]
        exact far _ ⟨a,ha',_,rfl⟩
      · exact hsep _ ⟨a,ha',i,rfl⟩ _ ⟨c,hc',j,rfl⟩ hac
  have h := max _ mem
  rw [Finset.card_insert_of_notMem hyT] at h
  omega

end Crystal.Defect.Pruning
