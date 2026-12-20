-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.DefectCost

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Defects
open Tiling
variable {C : Charts} {A : Model} {K : Cut} {X : Periodic} {R : ℝ}

def cover (T : Finset Point) (R : ℝ) :=
  ∀ x : Point, ‖x‖ ≤ R → ∃ t ∈ T, dist x t < 1/4

theorem finiteCover (R : ℝ) : ∃ T, cover T R := by
  obtain ⟨s,_,hs,h⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:Point) R)
    (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨hs.toFinset,fun x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (h (show x ∈ Metric.closedBall 0 R by
    simpa [Metric.mem_closedBall] using hx))
  exact ⟨y,hs.mem_toFinset.mpr hy,hd⟩

def near (Y : Periodic) (x y : Point) (R : ℝ) :=
  ∃ v : L Y, dist x (y+v.val) ≤ R

theorem nearby (hc : C.valid) (hv : K.valid C X) {T : Finset Point}
    (ht : cover T R) (y : Point) :
    (K.Z.reps.filter (fun x => near K.Y x y R)).card ≤ T.card := by
  let S := K.Z.reps.filter (fun x => near K.Y x y R)
  have witness (x : S) : ∃ v : L K.Z, ∃ t ∈ T, dist (x.val - v.val - y) t < 1/4 := by
    obtain ⟨v,hd⟩ := (Finset.mem_filter.mp x.property).2
    have hl : v.val ∈ L K.Z := by
      obtain ⟨j,hj⟩ := (shifts _ _).mp v.property
      apply (shifts _ _).mpr
      exact ⟨j,by rw [hj,Periodic.shift,Periodic.shift,hv.2.2.1]⟩
    refine ⟨⟨v.val,hl⟩,ht _ ?_⟩
    rw [dist_eq_norm,add_comm y,← sub_sub] at hd
    exact hd
  choose v t ht' hd using witness
  have inject : Function.Injective t := by
    intro x z he
    have close : dist (x.val - (v x).val) (z.val - (v z).val) < 1/2 := by
      have hx := hd x
      rw [he] at hx
      rw [← dist_sub_right _ _ y]
      apply lt_of_le_of_lt (dist_triangle _ (t z) _)
      rw [dist_comm (t z)]
      linarith only [hx,hd z]
    have keep (u : S) : u.val - (v u).val ∈ K.Z.sites :=
      add_shift (Copies.rep (Finset.mem_filter.mp u.property).1) (-(v u))
    have eq : x.val - (v x).val = z.val - (v z).val := by
      by_contra ne
      have sep := hv.2.2.2.2.2.1 _ (keep x) _ (keep z) ne
      have small : 1/2 ≤ 1/(1+C.η) := by
        rw [le_div_iff₀ (by linarith only [hc.2.2.1] : 0 < 1+C.η)]
        linarith only [hc.2.1,hc.2.2.2.1]
      exact close.not_ge (small.trans sep)
    apply Subtype.ext
    apply Copies.eq (X := K.Z) (Finset.mem_filter.mp x.property).1
      (Finset.mem_filter.mp z.property).1
    rw [sub_eq_sub_iff_sub_eq_sub.mp eq]
    exact (L K.Z).sub_mem (v x).property (v z).property
  have bound := Finset.card_le_card (show Finset.univ.image t ⊆ T from
    fun _ hu => by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu; exact ht' x)
  rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_coe] at bound
  exact bound

theorem affected (hc : C.valid) (hv : K.valid C X) {T : Finset Point}
    (ht : cover T R) {δ : ℝ} (hδ : δ ≤ 1) (bad : Point → Prop)
    (witness : ∀ x ∈ K.Z.reps, bad x → ∃ y ∈ alarms K A C δ, near K.Y x y R) :
    ((K.Y.reps.filter bad).card : ℝ) * δ ≤
      (1 + T.card : ℝ) * (∑ x ∈ K.Y.reps, price K A C x) := by
  let N := fun y => K.Z.reps.filter fun x => near K.Y x y R
  let F := alarms K A C δ
  have sub : K.Y.reps.filter bad ⊆ F ∪ F.biUnion N := by
    intro x hx
    obtain ⟨hx,hbad⟩ := Finset.mem_filter.mp hx
    by_cases kept : x ∈ K.Z.reps
    · obtain ⟨y,hy,hd⟩ := witness _ kept hbad
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y,hy,Finset.mem_filter.mpr ⟨kept,hd⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,by simpa [price,kept] using hδ⟩)
  have bound : (K.Y.reps.filter bad).card ≤ (1 + T.card) * F.card := by
    apply (Finset.card_le_card sub).trans
    apply (Finset.card_union_le _ _).trans
    have h := Finset.card_biUnion_le.trans (Finset.sum_le_sum (s := F)
      (fun y _ => show (N y).card ≤ T.card from nearby hc hv ht y))
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (by simpa [mul_comm] using h) _
  rcases le_total δ 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h).trans
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => nn _ _ _ _))
  · have b' : ((K.Y.reps.filter bad).card : ℝ) ≤ (1 + T.card : ℝ) * F.card := by
      exact_mod_cast bound
    exact (mul_le_mul_of_nonneg_right b' h).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (count K A C δ) (by positivity))

/-- A particle event defined modulo the smaller cell has the same
frequency in every enlarged cell. -/
def event (X : Periodic) (miss : Point → Prop) (y : Point) :=
  ∃ x ∈ X.reps, miss x ∧ y-x ∈ L X

theorem inCell (X : Periodic) (miss : Point → Prop) {x : Point} (hx : x ∈ X.reps) :
    event X miss x ↔ miss x := by
  constructor
  · rintro ⟨z,hz,bad,eq⟩
    rwa [Copies.eq hx hz eq]
  · exact fun h => ⟨x,hx,h,by simp⟩

theorem share {Y : Periodic} (same : Y.sites = X.sites)
    (sub : L Y ≤ L X) (miss : Point → Prop) :
    ((Y.reps.filter (event X miss)).card : ℝ) / Y.n =
      ((X.reps.filter miss).card : ℝ) / X.n := by
  let w := fun y => if event X miss y then (1:ℝ) else 0
  have inv (Z : Periodic) (h : L Z ≤ L X) : constantOnCopies Z w := by
    intro x _ v
    have iff : event X miss (x+v.val) ↔ event X miss x := by
      constructor
      · rintro ⟨y,hy,hm,hv⟩
        refine ⟨y,hy,hm,?_⟩
        rw [add_sub_right_comm] at hv
        exact ((L X).add_mem_iff_left (h v.property)).mp hv
      · rintro ⟨y,hy,hm,hv⟩
        exact ⟨y,hy,hm,by rw [add_sub_right_comm]; exact add_mem hv (h v.property)⟩
    simp only [w,iff]
  have f := Tiling.real_balance same w (inv Y sub) (inv X le_rfl)
  have eq : X.reps.filter (event X miss) = X.reps.filter miss :=
    Finset.filter_congr fun _ hx => inCell X miss hx
  simp only [w,Finset.sum_boole,eq] at f
  have vol := (div_eq_div_iff Y.n_pos.ne' X.n_pos.ne').mp (sameVolume same)
  apply (div_eq_div_iff Y.n_pos.ne' X.n_pos.ne').mpr
  apply mul_right_cancel₀ (cell_pos Y).ne'
  rw [mul_assoc, mul_comm (X.n : ℝ), vol,← mul_assoc,f]
  ring

theorem physicalFrequency {t : ℝ} (ht : 0 < t) (X : Periodic) (miss : Point → Prop) :
    ((Dilate.cell ht X).reps.filter (fun z => miss (t⁻¹ • z))).card =
      (X.reps.filter miss).card := by
  change ((X.reps.image (fun x => t • x)).filter _).card = _
  rw [Finset.filter_image,Finset.card_image_of_injective _ (smul_right_injective Point ht.ne')]
  simp only [inv_smul_smul₀ ht.ne']

end Defects

end Crystal
