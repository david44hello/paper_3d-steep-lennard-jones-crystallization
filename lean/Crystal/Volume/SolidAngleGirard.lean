-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.SolidAngleWedge
public import Crystal.Volume.RadialCone
import Mathlib

/-!
# The area of a spherical triangle

Girard's formula in terms of the angles between the inner normals of the three planes.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The part of the unit ball in a cone with three faces. -/
theorem inBall_cone {l m n : Point} (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (lm : 0 < Real.sin (InnerProductGeometry.angle l m))
    (ln : 0 < Real.sin (InnerProductGeometry.angle l n))
    (mn : 0 < Real.sin (InnerProductGeometry.angle m n)) :
    3 * inBall.real (half l ∩ half m ∩ half n) =
      2 * Real.pi - InnerProductGeometry.angle l m - InnerProductGeometry.angle m n -
        InnerProductGeometry.angle l n := by
  have w₁ := inBall_wedge hl hm lm
  have w₂ := inBall_wedge hl hn ln
  have w₃ := inBall_wedge hm hn mn
  have s₁ := inBall_split hm (half l)
  have s₂ := inBall_split hn (half l ∩ half (-m))
  have s₃ := inBall_split hm (half l ∩ half n)
  have s₄ := inBall_split hl (half m ∩ half n)
  have flip : Neg.neg ⁻¹' (half m ∩ half n ∩ half (-l)) = half l ∩ half (-m) ∩ half (-n) := by
    ext x
    simp only [half, mem_preimage, mem_inter_iff, mem_ofPred_eq, inner_neg_left, inner_neg_right,
      neg_neg]
    tauto
  have opposite := inBall_neg (((half_measurable m).inter (half_measurable n)).inter
    (half_measurable (-l)))
  rw [flip] at opposite
  have e₁ : half l ∩ half n ∩ half m = half l ∩ half m ∩ half n := inter_right_comm _ _ _
  have e₂ : half m ∩ half n ∩ half l = half l ∩ half m ∩ half n := by
    rw [inter_comm, inter_assoc]
  have e₃ : half l ∩ half n ∩ half (-m) = half l ∩ half (-m) ∩ half n := inter_right_comm _ _ _
  rw [e₁, e₃] at s₃
  rw [e₂] at s₄
  have total := inBall_half hl
  linarith only [w₁, w₂, w₃, s₁, s₂, s₃, s₄, opposite, total]

theorem inBall_cone_le {l m n : Point} (hl : l ≠ 0) :
    3 * inBall.real (half l ∩ half m ∩ half n) ≤ 2 * Real.pi := by
  have := measureReal_mono (μ := inBall) (inter_subset_left.trans inter_subset_left :
    half l ∩ half m ∩ half n ⊆ half l)
  rw [inBall_half hl] at this
  linarith only [this]

/-- The area of a triangle is three times the volume of its cone in the unit ball. -/
theorem area_eq (b : Basis (Fin 3) ℝ Point) {n : Fin 3 → Point} {κ : ℝ} (hκ : 0 < κ)
    (dual : ∀ m x, ⟪n m, x⟫ = κ * b.coord m x) :
    ((volume : Measure Point).toSphere (closedTri b)).toReal =
      3 * inBall.real (half (n 0) ∩ half (n 1) ∩ half (n 2)) := by
  have ne (m : Fin 3) : n m ≠ 0 := by
    intro zero
    have := dual m (b m)
    rw [zero, inner_zero_left, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      mul_one] at this
    exact hκ.ne this
  rw [Measure.toSphere_apply' _ (isClosed_closedTri b).measurableSet, ENNReal.toReal_mul]
  congr 1
  · simp
  refine congrArg ENNReal.toReal ?_
  have inside : Ioo (0 : ℝ) 1 • ((↑) '' closedTri b : Set Point) ⊆ Metric.ball 0 1 := by
    rintro _ ⟨s, hs, _, ⟨e, -, rfl⟩, rfl⟩
    have one : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    change s • e.val ∈ _
    rw [mem_ball_zero_iff, norm_smul, one, mul_one, Real.norm_of_nonneg hs.1.le]
    exact hs.2
  rw [← Measure.restrict_eq_self volume inside]
  change inBall _ = inBall _
  refine measure_congr ?_
  have away (m : Fin 3) := measure_eq_zero_iff_ae_notMem.mp (inBall_plane (ne m))
  filter_upwards [away 0, away 1, away 2,
    ae_restrict_mem (μ := volume) (Metric.isOpen_ball.measurableSet)] with x h₀ h₁ h₂ ball
  have sign (m : Fin 3) : 0 < ⟪n m, x⟫ ↔ 0 < b.coord m x := by
    rw [dual, mul_pos_iff_of_pos_left hκ]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨s, hs, _, ⟨e, he, rfl⟩, rfl⟩
    have nonneg (m : Fin 3) : 0 ≤ ⟪n m, s • e.val⟫ := by
      rw [dual, map_smul, smul_eq_mul]
      exact mul_nonneg hκ.le (mul_nonneg hs.1.le (he m))
    exact ⟨⟨lt_of_le_of_ne (nonneg 0) (Ne.symm h₀), lt_of_le_of_ne (nonneg 1) (Ne.symm h₁)⟩,
      lt_of_le_of_ne (nonneg 2) (Ne.symm h₂)⟩
  · rintro ⟨⟨p₀, p₁⟩, p₂⟩
    have zero : x ≠ 0 := by
      rintro rfl
      exact h₀ (inner_zero_right _)
    have pos : 0 < ‖x‖ := norm_pos_iff.mpr zero
    refine ⟨‖x‖, ⟨pos, mem_ball_zero_iff.mp ball⟩, _, ⟨ray x zero, fun m => ?_, rfl⟩,
      smul_inv_smul₀ pos.ne' x⟩
    rw [ray_coord]
    refine mul_nonneg (inv_norm_pos zero).le ?_
    fin_cases m
    · exact ((sign 0).mp p₀).le
    · exact ((sign 1).mp p₁).le
    · exact ((sign 2).mp p₂).le

end Crystal.Volume
