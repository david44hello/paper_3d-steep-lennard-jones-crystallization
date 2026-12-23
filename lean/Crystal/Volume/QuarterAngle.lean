-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuarterVolume
import Mathlib

/-!
# Volume and solid angle at the ideal quarter

At each vertex of the ideal quarter the solid angle is `3 δoct` times the volume of the Voronoi
part. The difference is a differentiable function of the edge lengths, so near the ideal quarter
it is bounded by a multiple of the distance.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical

theorem sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem sqrt_gram_ideal : Real.sqrt 128 = 8 * Real.sqrt 2 := by
  rw [show (128:ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem gram_tip : gram tipEdges = 128 := by
  have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  simp only [gram, tipEdges,Matrix.cons_val, root]
  norm_num [Delta]

theorem gram_side : gram sideEdges = 128 := by
  have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  simp only [gram, sideEdges,Matrix.cons_val, root]
  norm_num [Delta]

theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)

/-- The density constant in terms of one arctangent. -/
theorem density_eq : δoct * Real.sqrt 2 * 2 = 12 * Real.arctan (Real.sqrt 2) - 3 * Real.pi := by
  have pos : (0:ℝ) < Real.sqrt 8 := by positivity
  have cancel : δoct * Real.sqrt 8 = -3 * Real.pi + 12 * Real.arccos (1 / Real.sqrt 3) :=
    div_mul_cancel₀ _ pos.ne'
  rw [sqrt_eight_eq, arccos_eq] at cancel
  linarith only [cancel]

theorem angle_tip : angle tipEdges = 2 * Real.arctan (Real.sqrt 2) - Real.pi / 2 := by
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have pos : (0:ℝ) < Real.sqrt 2 := by positivity
  have gt := one_lt_sqrt_two
  have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have value : 2 * corner tipEdges / Real.sqrt (gram tipEdges) = 3 + 2 * Real.sqrt 2 := by
    rw [gram_tip, sqrt_gram_ideal, div_eq_iff (by positivity)]
    simp only [corner, tipEdges,Matrix.cons_val, root]
    rw [sqrt_eight_eq]
    linarith only [sq]
  have sum : Real.arctan (Real.sqrt 2) + Real.arctan (3 + 2 * Real.sqrt 2) =
      Real.arctan (-1) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by nlinarith only [sq, gt]) pos]
    congr 2
    rw [div_eq_iff (by nlinarith only [sq, gt])]
    linarith only [sq]
  rw [Real.arctan_neg, Real.arctan_one] at sum
  unfold angle
  rw [value]
  linarith only [sum]

theorem angle_side : angle sideEdges = 4 * Real.arctan (Real.sqrt 2) - Real.pi := by
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have pos : (0:ℝ) < Real.sqrt 2 := by positivity
  have gt := one_lt_sqrt_two
  have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have value : 2 * corner sideEdges / Real.sqrt (gram sideEdges) = 2 * Real.sqrt 2 := by
    rw [gram_side, sqrt_gram_ideal, div_eq_iff (by positivity)]
    simp only [corner, sideEdges,Matrix.cons_val, root]
    linarith only [sq]
  have sum : Real.arctan (Real.sqrt 2) + Real.arctan (Real.sqrt 2) =
      Real.arctan (-(2 * Real.sqrt 2)) + Real.pi := by
    rw [Real.arctan_add_eq_add_pi (by rw [sq]; norm_num) pos]
    congr 2
    rw [div_eq_iff (by rw [sq]; norm_num), sq]
    ring
  rw [Real.arctan_neg] at sum
  unfold angle
  rw [value]
  linarith only [sum]

/-- The solid angle minus the fraction `f` of the volume. -/
def margin (f : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  angle y / (3 * δoct) - f * (Real.sqrt (gram y) / 12)

theorem margin_tip : margin (1 / 6) tipEdges = 0 := by
  have hd := δoct_pos
  have density := density_eq
  unfold margin
  rw [gram_tip, sqrt_gram_ideal, angle_tip]
  field_simp
  linarith only [density]

theorem margin_side : margin (1 / 3) sideEdges = 0 := by
  have hd := δoct_pos
  have density := density_eq
  unfold margin
  rw [gram_side, sqrt_gram_ideal, angle_side]
  field_simp
  linarith only [density]

theorem gram_differentiable : Differentiable ℝ gram := by
  unfold gram Delta
  fun_prop

theorem corner_differentiable : Differentiable ℝ corner := by
  unfold corner
  fun_prop

theorem margin_differentiable (f : ℝ) {z : Fin 6 → ℝ} (h : gram z = 128) :
    DifferentiableAt ℝ (margin f) z := by
  have ne : gram z ≠ 0 := by rw [h]; norm_num
  have root : DifferentiableAt ℝ (fun y => Real.sqrt (gram y)) z :=
    (gram_differentiable z).sqrt ne
  have ne' : (fun y => Real.sqrt (gram y)) z ≠ 0 := by
    simp only [h]
    positivity
  have top : DifferentiableAt ℝ (fun y => 2 * corner y) z :=
    (corner_differentiable z).const_mul 2
  have inv : DifferentiableAt ℝ (fun y => (Real.sqrt (gram y))⁻¹) z := root.fun_inv ne'
  have quotient : DifferentiableAt ℝ (fun y => 2 * corner y / Real.sqrt (gram y)) z := by
    simp only [div_eq_mul_inv]
    exact top.fun_mul inv
  have eq : margin f = fun y => 2 * (Real.pi / 2 -
      Real.arctan (2 * corner y / Real.sqrt (gram y))) * (3 * δoct)⁻¹ -
        f * (Real.sqrt (gram y) * (12 : ℝ)⁻¹) := by
    ext y
    simp only [margin, angle, div_eq_mul_inv]
  rw [eq]
  exact (((quotient.arctan.const_sub _).const_mul 2).mul_const _).fun_sub
    ((root.mul_const _).const_mul f)

/-- Near an ideal quarter the solid angle is nearly `3 δoct` times the fraction of the volume. -/
theorem margin_bound {f : ℝ} {z : Fin 6 → ℝ} (h : gram z = 128) (zero : margin f z = 0) :
    ∃ K ≥ 0, ∃ ε > 0, ∀ y : Fin 6 → ℝ, ∀ e ≤ ε, (∀ k, |y k - z k| ≤ e) →
      0 < gram y ∧ gram y < 144 ∧ -(K * e) ≤ margin f y := by
  obtain ⟨K, hK, big⟩ := (margin_differentiable f h).hasFDerivAt.isBigO_sub.exists_nonneg
  have low : ∀ᶠ y in 𝓝 z, 0 < gram y :=
    gram_differentiable.continuous.continuousAt.eventually_const_lt (by rw [h]; norm_num)
  have high : ∀ᶠ y in 𝓝 z, gram y < 144 :=
    gram_differentiable.continuous.continuousAt.eventually_lt_const (by rw [h]; norm_num)
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp (big.bound.and (low.and high))
  refine ⟨K, hK, ε / 2, half_pos hε, fun y e he box => ?_⟩
  have e₀ : 0 ≤ e := (abs_nonneg _).trans (box 0)
  have close : ‖y - z‖ ≤ e := (pi_norm_le_iff_of_nonneg e₀).mpr box
  obtain ⟨bound, pos, small⟩ := near (y := y) (by
    rw [dist_eq_norm]
    linarith only [close, he, hε])
  rw [zero, sub_zero, Real.norm_eq_abs] at bound
  have size := mul_le_mul_of_nonneg_left close hK
  exact ⟨pos, small, by linarith only [(abs_le.mp bound).1, size]⟩

end Crystal.Volume
