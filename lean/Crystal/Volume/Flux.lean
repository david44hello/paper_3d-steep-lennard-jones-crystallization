-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Partition
import Mathlib

/-!
# The balance of volumes and transfers

The volume of an ordinary cell is the volume of the modified cell minus the net volume received,
because both families of cells partition space. The shares of a simplex at its four vertices
have sum zero.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical Function

/-- The volume of a set is the sum over the members of a partition that meet it. -/
theorem sum_partition {Λ : Set Point} {A : Point → Set Point}
    (part : ∀ᵐ x : Point, ∃! h, h ∈ Λ ∧ x ∈ A h) (meas : ∀ h ∈ Λ, NullMeasurableSet (A h))
    {B : Set Point} (hB : NullMeasurableSet B) (fin : volume B ≠ ⊤) {F : Finset Point}
    (sub : ↑F ⊆ Λ) (out : ∀ h ∈ Λ, h ∉ F → B ∩ A h = ∅) :
    ∑ h ∈ F, volume.real (B ∩ A h) = volume.real B := by
  have disj : Set.Pairwise (↑F : Set Point) (AEDisjoint volume on fun h => B ∩ A h) := by
    intro a ha b hb ne
    refine measure_mono_null ?_ (ae_iff.mp part)
    intro x hx uniq
    exact ne (uniq.unique ⟨sub ha, hx.1.2⟩ ⟨sub hb, hx.2.2⟩)
  rw [← measureReal_biUnion_finset₀ disj (fun h hh => hB.inter (meas h (sub hh)))
    fun h _ => measure_ne_top_of_subset Set.inter_subset_left fin]
  refine measureReal_congr ?_
  filter_upwards [part] with x hx
  refine propext ⟨fun mem => ?_, fun mem => ?_⟩
  · obtain ⟨h, -, hh⟩ := Set.mem_iUnion₂.mp mem
    exact hh.1
  · obtain ⟨h, ⟨hh, hA⟩, -⟩ := hx
    refine Set.mem_iUnion₂.mpr ⟨h, ?_, mem, hA⟩
    by_contra not
    have := out h hh not
    exact Set.notMem_empty x (this ▸ ⟨mem, hA⟩)

/-- The transfers are given by one formula, also on the diagonal. -/
theorem flux_eq (Λ : Set Point) (i h : Point) : flux Λ i h =
    reassigned Λ h i - reassigned Λ i h +
      (∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)) / 4 := by
  unfold flux
  split_ifs with eq
  · subst eq
    simp
  · rfl

section
variable {Λ : Set Point} (sat : Saturated (double Λ))
include sat

theorem inter_empty {a b : Point} (ha : a ∈ Λ) (far : 3 < dist a b) :
    ordinary Λ a ∩ modified Λ b = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h h'
  have h1 := Metric.mem_closedBall.mp ((ordinary_partition sat).2.2 a ha h)
  have h2 := Metric.mem_closedBall.mp (modified_bounded Λ b h')
  have := dist_triangle_left a b x
  linarith only [h1, h2, this, far, root_three]

theorem near_finite (i : Point) : {h | h ∈ Λ ∧ dist i h ≤ 3}.Finite := by
  have inj := smul_right_injective Point (two_ne_zero' ℝ)
  refine ((sat.1.finite ((2:ℝ) • i) 6).preimage inj.injOn).subset fun h hh => ?_
  refine ⟨⟨h, hh.1, rfl⟩, ?_⟩
  rw [dist_smul₀, Real.norm_ofNat, dist_comm]
  linarith only [hh.2]

theorem ordinary_finite {i : Point} (hi : i ∈ Λ) : volume (ordinary Λ i) ≠ ⊤ :=
  measure_ne_top_of_subset ((ordinary_partition sat).2.2 i hi) measure_closedBall_lt_top.ne

omit sat in
theorem modified_finite (Λ : Set Point) (i : Point) : volume (modified Λ i) ≠ ⊤ :=
  measure_ne_top_of_subset (modified_bounded Λ i) measure_closedBall_lt_top.ne

/-- The parts of an ordinary cell. -/
theorem sum_lost {i : Point} (hi : i ∈ Λ) :
    ∑ h ∈ (near_finite sat i).toFinset, reassigned Λ i h = volume.real (ordinary Λ i) := by
  refine sum_partition (modified_partition sat).1 (modified_partition sat).2
    ((ordinary_partition sat).2.1 i hi).nullMeasurableSet (ordinary_finite sat hi)
    (fun h hh => ((near_finite sat i).mem_toFinset.mp hh).1) fun h hh not => ?_
  refine inter_empty sat hi (not_le.mp fun d => not ?_)
  exact (near_finite sat i).mem_toFinset.mpr ⟨hh, d⟩

/-- The parts of a modified cell. -/
theorem sum_gained {i : Point} (hi : i ∈ Λ) :
    ∑ h ∈ (near_finite sat i).toFinset, reassigned Λ h i = volume.real (modified Λ i) := by
  simp only [reassigned, Set.inter_comm _ (modified Λ i)]
  refine sum_partition (ordinary_partition sat).1
    (fun h hh => ((ordinary_partition sat).2.1 h hh).nullMeasurableSet)
    ((modified_partition sat).2 i hi) (modified_finite Λ i)
    (fun h hh => ((near_finite sat i).mem_toFinset.mp hh).1) fun h hh not => ?_
  rw [Set.inter_comm]
  refine inter_empty sat hh (not_le.mp fun d => not ?_)
  exact (near_finite sat i).mem_toFinset.mpr ⟨hh, by rwa [dist_comm]⟩

/-- One simplex contributes four times its share at `i`. -/
theorem sum_simplex (bal : TransferBalance) {i : Point} {S : Finset Point}
    (hS : S ∈ simplices Λ i) :
    ∑ h ∈ (near_finite sat i).toFinset,
      (if S ∈ simplices Λ h then share Λ S i - share Λ S h else 0) = 4 * share Λ S i := by
  have b := QSystem.basic hS.1
  have inj := smul_right_injective Point (two_ne_zero' ℝ)
  have moved : ∑ h ∈ (near_finite sat i).toFinset with S ∈ simplices Λ h,
      (share Λ S i - share Λ S h) = ∑ x ∈ S, (share Λ S i - share Λ S ((2:ℝ)⁻¹ • x)) := by
    refine Finset.sum_bij (fun h _ => (2:ℝ) • h) ?_ ?_ ?_ ?_
    · exact fun h hh => (Finset.mem_filter.mp hh).2.2
    · exact fun a _ b _ eq => inj eq
    · intro x hx
      obtain ⟨h, hh, rfl⟩ := b.1 hx
      refine ⟨h, Finset.mem_filter.mpr ⟨?_, hS.1, hx⟩, rfl⟩
      refine (near_finite sat i).mem_toFinset.mpr ⟨hh, ?_⟩
      have := b.2.2 _ hS.2 _ hx
      rw [dist_smul₀, Real.norm_ofNat] at this
      linarith only [this, root_eight]
    · intro h _
      rw [inv_smul_smul₀ (two_ne_zero' ℝ)]
  rw [← Finset.sum_filter, moved, Finset.sum_sub_distrib, share_balance bal sat hS.1,
    Finset.sum_const, b.2.1, sub_zero, nsmul_eq_mul]
  norm_num

theorem sum_shares (bal : TransferBalance) (i : Point) :
    ∑ h ∈ (near_finite sat i).toFinset,
      (∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)) =
        4 * ∑ᶠ S ∈ simplices Λ i, share Λ S i := by
  have fin := simplices_finite sat i
  have inner (h : Point) :
      (∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)) =
        ∑ S ∈ fin.toFinset, if S ∈ simplices Λ h then share Λ S i - share Λ S h else 0 := by
    rw [← Finset.sum_filter]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    congr 1
    ext S
    simp only [Set.mem_inter_iff, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  simp only [inner]
  rw [Finset.sum_comm, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => sum_simplex sat bal (fin.mem_toFinset.mp hS)

/-- The balance of Lemma 5.2. The sum is finite, since transfers have range at most three. -/
theorem flux_balance (bal : TransferBalance) {i : Point} (hi : i ∈ Λ) :
    volume.real (ordinary Λ i) =
      1 / Real.sqrt 2 + weight Λ i - ∑ᶠ h ∈ Λ, flux Λ i h := by
  have total : ∑ᶠ h ∈ Λ, flux Λ i h = ∑ h ∈ (near_finite sat i).toFinset, flux Λ i h := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext h
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset, Set.mem_ofPred_eq,
      Function.mem_support]
    refine ⟨fun hh => ⟨⟨hh.1, not_lt.mp fun far => hh.2 (flux_range sat far)⟩, hh.2⟩,
      fun hh => ⟨hh.1.1, hh.2⟩⟩
  have shares : weight Λ i = cellVolume Λ i + (∑ᶠ S ∈ simplices Λ i, share Λ S i) -
      1 / Real.sqrt 2 := rfl
  rw [total, shares]
  simp only [flux_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, sum_lost sat hi,
    sum_gained sat hi, sum_shares sat bal i, modified_volume]
  ring

end

end Crystal.Volume
