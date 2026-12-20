-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.PurePatches
public import Crystal.Proofs.Layers
public import Crystal.Proofs.BoxPadding

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Defects

open Tiling
variable {C : Charts} {A : Model} {K : Cut} {X : Periodic}

def spoke (K : Cut) (A : Model) (C : Charts) (x y : Point) : ℝ :=
  (if K.unlike x y then 1 else 0) +
    if x ∈ K.G ∨ y ∈ K.G then (dist x y - K.reference C A x y)^2 else 0

/-- Each retained site carries its incident strain and interface costs.
Deleted, exceptional and losing roots also carry their own penalties. -/
def price (K : Cut) (A : Model) (C : Charts) (x : Point) : ℝ :=
  if x ∈ K.Z.reps then
    (if x ∈ K.G then (if K.cubic x then A.gF else A.gH) - A.best else 1) +
      ∑ y ∈ K.nbr x, spoke K A C x y
  else 1

theorem nn (K : Cut) (A : Model) (C : Charts) (x : Point) :
    0 ≤ price K A C x := by
  unfold price
  split
  · apply add_nonneg
    · split
      · apply sub_nonneg.mpr
        unfold Model.best
        split
        · exact min_le_left _ _
        · exact min_le_right _ _
      · exact zero_le_one
    · apply Finset.sum_nonneg
      intro y _
      unfold spoke
      split_ifs <;> positivity
  · exact zero_le_one

theorem total (hv : K.valid C X) (A : Model) :
    ∑ x ∈ K.Y.reps, price K A C x =
      K.m + K.bad + K.gaps A + 2 * K.M + 2 * K.Q C A := by
  have part : K.Y.reps.filter (· ∈ K.Z.reps) = K.Z.reps := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hv.2.2.2.2.1]
  have other : ((K.Y.reps.filter (· ∉ K.Z.reps)).card : ℝ) = K.m := by
    have h := Finset.card_filter_add_card_filter_not (s := K.Y.reps) (fun x => x ∈ K.Z.reps)
    rw [part] at h
    rw [Cut.m,eq_sub_iff_add_eq,← Nat.cast_add,Nat.add_comm,Periodic.n,Periodic.n,h]
  rw [← Finset.sum_filter_add_sum_filter_not K.Y.reps (· ∈ K.Z.reps),part]
  have gone : (∑ x ∈ K.Y.reps.filter (· ∉ K.Z.reps), price K A C x) = K.m := by
    rw [← other]
    simpa using (Finset.sum_congr rfl (fun x (hx : x ∈ K.Y.reps.filter (· ∉ K.Z.reps)) =>
      show price K A C x = 1 from ite_eq_right (Finset.mem_filter.mp hx).2))
  rw [gone]
  have left : ∑ x ∈ K.Z.reps, price K A C x =
      (∑ x ∈ K.Z.reps, if x ∈ K.G then (if K.cubic x then A.gF else A.gH) - A.best else 1) +
      ∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, spoke K A C x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hx => ite_eq_left hx
  rw [left,Finset.sum_ite]
  simp only [spoke,Finset.sum_add_distrib,Cut.m,Cut.bad,Cut.exceptional,Cut.gaps,
    Cut.regular,Cut.M,Cut.Q,Finset.sum_const,nsmul_eq_mul,mul_one]
  ring

def coefficient (c : ℝ) (A : Model) := min (min (c/2) (c*A.J/2)) (1/2)

theorem coeff_pos {c : ℝ} (hc : 0 < c) (hj : 0 < A.J) : 0 < coefficient c A :=
  lt_min (lt_min (half_pos hc) (half_pos (mul_pos hc hj))) (by norm_num)

theorem pays {c : ℝ} (hv : K.valid C X) (hp : 0 ≤ A.P) (hc : 0 < c)
    (bound : K.bound C A c) : coefficient c A * (∑ x ∈ K.Y.reps, price K A C x) ≤ K.excess A := by
  rw [total hv]
  have eq : coefficient c A ≤ c/2 := (min_le_left _ _).trans (min_le_left _ _)
  have ew : coefficient c A ≤ c*A.J/2 := (min_le_left _ _).trans (min_le_right _ _)
  have eg : coefficient c A ≤ 1/2 := min_le_right _ _
  have hk : coefficient c A * 2 ≤ c * (1 + A.P) := by
    linarith only [eq,mul_nonneg hc.le hp]
  have hl : coefficient c A ≤ c * (1 + A.P) := by linarith only [eq,hc,mul_nonneg hc.le hp]
  unfold Cut.bound at bound
  linarith only [bound,mul_le_mul_of_nonneg_right hk (K.Q_nonneg C A),
    mul_le_mul_of_nonneg_right hl (add_nonneg (Cut.removed_nonneg hv) K.bad_nonneg),
    mul_le_mul_of_nonneg_right ew K.M_nonneg,mul_le_mul_of_nonneg_right eg (K.gap_nonneg A)]

def alarms (K : Cut) (A : Model) (C : Charts) (δ : ℝ) :=
  K.Y.reps.filter fun x => δ ≤ price K A C x

theorem count (K : Cut) (A : Model) (C : Charts) (δ : ℝ) :
    ((alarms K A C δ).card : ℝ) * δ ≤ ∑ x ∈ K.Y.reps, price K A C x := by
  have h := Finset.sum_le_sum (s := alarms K A C δ)
    fun x hx => (show δ ≤ price K A C x from (Finset.mem_filter.mp hx).2)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => nn _ _ _ _)

end Defects

end Crystal
