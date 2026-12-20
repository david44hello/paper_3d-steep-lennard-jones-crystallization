-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Pattern
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Slab

open MeasureTheory Tiling
open scoped Pointwise ENNReal

abbrev Axis := Fin 3 → ℝ

def rect (a d : Axis) : Set Point :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (a i + d i)}

theorem rectVolume (a d : Axis) (hd : ∀ i, 0 ≤ d i) :
    volume.real (rect a d) = ∏ i, d i := by
  have eq : rect a d = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' (Set.Icc a (a+d)) := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  have le : a ≤ a+d := fun i => le_add_of_nonneg_right (hd i)
  rw [measureReal_def,eq,(PiLp.volume_preserving_ofLp _).measure_preimage
    measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi_toReal le]
  simp

theorem unitVolume : volume.real (ZSpan.fundamentalDomain unitBasis) = 1 := by
  let Q := Set.univ.pi (fun _ : Fin 3 => Set.Ico (0:ℝ) 1)
  have hm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have eq : ZSpan.fundamentalDomain unitBasis = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Q := by
    ext x
    rw [ZSpan.mem_fundamentalDomain]
    exact ⟨fun h i _ => h i,fun h i => h i (Set.mem_univ _)⟩
  rw [measureReal_def,eq,(PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet]
  unfold Q
  rw [volume_pi_pi]
  simp

theorem countCells (X : Periodic) (B : Set Point) (D : Finset Point)
    (cover : B ⊆ ⋃ v ∈ D, v +ᵥ domain X) :
    volume.real B ≤ D.card * X.cellVolume := by
  have hv (v : Point) : volume.real (v +ᵥ domain X) = X.cellVolume := by
    rw [measureReal_def,measure_vadd,← measureReal_def,volume_formula,unitVolume,mul_one]
  have hfin : volume (⋃ v ∈ D, v +ᵥ domain X) < ⊤ := by
    apply measure_biUnion_lt_top D.finite_toSet
    intro i _
    rw [measure_vadd]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  apply (measureReal_mono cover hfin.ne).trans
  apply (measureReal_biUnion_finset_le (μ := volume) D (fun v => v +ᵥ domain X)).trans
  simp_rw [hv]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem Pattern.sizeBound (P : Pattern) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ P.patch, ∀ y ∈ domain P.cell, ∀ i, |x i - y i| ≤ R := by
  obtain ⟨p,hp⟩ := isBounded_iff_forall_norm_le.mp P.patch.finite_toSet.isBounded
  obtain ⟨d,hd⟩ := isBounded_iff_forall_norm_le.mp
    (ZSpan.fundamentalDomain_isBounded (basis P.cell))
  refine ⟨|p|+|d|+1,by positivity,?_⟩
  intro x hx y hy i
  have hxy := (PiLp.dist_apply_le x y i).trans (dist_le_norm_add_norm x y)
  rw [Real.dist_eq] at hxy
  linarith only [hxy,hp x hx,hd y hy,le_abs_self p,le_abs_self d]

def innerOrigin (a : Axis) (R : ℝ) := fun i => a i + R
def innerWidth (d : Axis) (R : ℝ) := fun i => d i - 2*R

/-- Fill an arbitrary axis-aligned rectangle by complete translated
patterns. Only a collar of fixed width is reserved at its boundary. -/
theorem fit (P : Pattern) {R : ℝ}
    (margin : ∀ x ∈ P.patch, ∀ y ∈ domain P.cell, ∀ i, |x i - y i| ≤ R)
    {n : ℕ} (a d : Axis) (hd : ∀ i, 0 ≤ innerWidth d R i)
    (enough : n * P.volume ≤ ∏ i, innerWidth d R i) :
    ∃ D : Finset Point, (D : Set Point) ⊆ L P.cell ∧
      n ≤ D.card * P.patch.card ∧ (↑(D.biUnion (translate P.patch)) : Set Point) ⊆ rect a d := by
  let V := {v : Point | v ∈ L P.cell ∧ ∀ x ∈ P.patch, x+v ∈ rect a d}
  have send (D : Finset Point) (h : (D : Set Point) ⊆ V) :
      (↑(D.biUnion (translate P.patch)) : Set Point) ⊆ rect a d := by
    intro x hx
    obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (h hv).2 _ hy
  rcases Set.finite_or_infinite V with h | h
  · obtain ⟨D,he⟩ := h.exists_finset_coe
    have hsub : (D : Set Point) ⊆ V := he.subset
    refine ⟨D, fun _ hv => (hsub hv).1,?_,send D hsub⟩
    let B := rect (innerOrigin a R) (innerWidth d R)
    have cover : B ⊆ ⋃ v ∈ D, v +ᵥ domain P.cell := by
      intro z hz
      let v : Point := (ZSpan.floor (basis P.cell) z).val
      have hy : z-v ∈ domain P.cell := ZSpan.fract_mem_fundamentalDomain (basis P.cell) z
      have hv : v ∈ V := by
        refine ⟨(ZSpan.floor (basis P.cell) z).property,?_⟩
        intro x hx i
        have hxy : |x i - (z i - v i)| ≤ R := margin x hx _ hy i
        have hz' : a i + R ≤ z i ∧ z i ≤ a i + R + (d i - 2*R) := hz i
        change a i ≤ x i + v i ∧ x i + v i ≤ a i + d i
        constructor <;> linarith only [(abs_le.mp hxy).1,(abs_le.mp hxy).2,hz'.1,hz'.2]
      exact Set.mem_iUnion₂.mpr ⟨v, show v ∈ (D : Set Point) by rwa [he],
        Set.mem_vadd_set.mpr ⟨z-v,hy,add_sub_cancel _ _⟩⟩
    have hvol := countCells _ B D cover
    rw [rectVolume _ _ hd] at hvol
    have hh := enough.trans hvol
    unfold Pattern.volume at hh
    have hp := Tiling.cell_pos P.cell
    have hn : (0:ℝ) < P.patch.card := Nat.cast_pos.mpr P.positive
    have ed : (n:ℝ) ≤ (D.card:ℝ)*P.patch.card := by
      apply le_of_mul_le_mul_right _ hp
      rw [← mul_div_assoc,div_le_iff₀ hn] at hh
      linarith only [hh]
    exact_mod_cast ed
  · obtain ⟨D,hd',hc⟩ := h.exists_subset_card_eq n
    exact ⟨D,fun _ hv => (hd' hv).1,by rw [hc]; exact Nat.le_mul_of_pos_right _ P.positive,
      send D hd'⟩

end Slab
end Crystal
