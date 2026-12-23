-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.CompressionVolume
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib

/-!
# Derivatives at the regular tetrahedron

The derivative of the compression at the regular tetrahedron of edge two is a negative multiple
of the sum of the six coordinates.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical

/-- The sum of the six coordinates. -/
def total : (Fin 6 → ℝ) →L[ℝ] ℝ := ∑ k, ContinuousLinearMap.proj k

theorem total_apply (h : Fin 6 → ℝ) : total h = h 0 + h 1 + h 2 + h 3 + h 4 + h 5 := by
  simp [total, Fin.sum_univ_six]

theorem coord (k : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k) (ContinuousLinearMap.proj (R := ℝ) k) two :=
  hasFDerivAt_apply k two

theorem square (k : Fin 6) : HasFDerivAt (fun y : Fin 6 → ℝ => y k ^ 2)
    ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) k) two := by
  refine ((coord k).pow 2).congr_fderiv ?_
  ext h
  norm_num [two]

theorem gram_deriv : HasFDerivAt gram ((64 : ℝ) • total) two := by
  have x := square
  have a := ((x 0).mul (x 3)).mul
    (((((x 0).neg.add (x 1)).add (x 2)).sub (x 3)).add (x 4) |>.add (x 5))
  have b := ((x 1).mul (x 4)).mul
    (((((x 0).sub (x 1)).add (x 2)).add (x 3)).sub (x 4) |>.add (x 5))
  have c := ((x 2).mul (x 5)).mul
    (((((x 0).add (x 1)).sub (x 2)).add (x 3)).add (x 4) |>.sub (x 5))
  have big := (((((a.add b).add c).sub (((x 1).mul (x 2)).mul (x 3))).sub
    (((x 0).mul (x 2)).mul (x 4))).sub (((x 0).mul (x 1)).mul (x 5))).sub
    (((x 3).mul (x 4)).mul (x 5))
  refine HasFDerivAt.congr_fderiv (f := gram) big ?_
  ext h
  simp [two, total_apply]
  ring

/-- The derivative of the polynomial a for any numbering of the edges. -/
theorem corner_deriv (i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ => corner ![y i₀, y i₁, y i₂, y i₃, y i₄, y i₅])
      ((14 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i₀ +
          ContinuousLinearMap.proj (R := ℝ) i₁ + ContinuousLinearMap.proj (R := ℝ) i₂) -
        (4 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i₃ +
          ContinuousLinearMap.proj (R := ℝ) i₄ + ContinuousLinearMap.proj (R := ℝ) i₅)) two := by
  have c := coord
  have x := square
  have big := ((((c i₀).mul (c i₁)).mul (c i₂)).add
    (((c i₀).mul (((x i₁).add (x i₂)).sub (x i₃))).mul_const (2 : ℝ)⁻¹)).add
    (((c i₁).mul (((x i₀).add (x i₂)).sub (x i₄))).mul_const (2 : ℝ)⁻¹) |>.add
    (((c i₂).mul (((x i₀).add (x i₁)).sub (x i₅))).mul_const (2 : ℝ)⁻¹)
  refine HasFDerivAt.congr_fderiv (f := fun y : Fin 6 → ℝ =>
    corner ![y i₀, y i₁, y i₂, y i₃, y i₄, y i₅]) big ?_
  ext h
  simp [two]
  ring

theorem gram_two : gram two = 128 := by norm_num [gram, two, Delta]

/-- The derivative of a solid angle. -/
theorem angle_deriv {c : (Fin 6 → ℝ) → ℝ} {c' : (Fin 6 → ℝ) →L[ℝ] ℝ} (hc : HasFDerivAt c c' two)
    (val : c two = 20) :
    HasFDerivAt (fun y => 2 * (Real.pi / 2 - Real.arctan (2 * c y / Real.sqrt (gram y))))
      ((-(4 / 27) / Real.sqrt 128) • ((2 : ℝ) • c' - (10 : ℝ) • total)) two := by
  have pos : (0:ℝ) < Real.sqrt 128 := by positivity
  have root := gram_deriv.sqrt (by rw [gram_two]; norm_num)
  have ne : Real.sqrt (gram two) ≠ 0 := by rw [gram_two]; exact pos.ne'
  have inv := (hasDerivAt_inv ne).comp_hasFDerivAt two root
  have big := (((hc.const_mul 2).mul inv).arctan.const_sub (Real.pi / 2)).const_mul 2
  refine HasFDerivAt.congr_fderiv (f := fun y =>
    2 * (Real.pi / 2 - Real.arctan (2 * c y / Real.sqrt (gram y)))) big ?_
  ext h
  have sq : Real.sqrt 128 ^ 2 = 128 := Real.sq_sqrt (by norm_num)
  simp only [Function.comp, gram_two, val, smul_apply, add_apply, sub_apply, neg_apply,
    smul_eq_mul, Pi.mul_apply]
  generalize Real.sqrt 128 = s at *
  have e : 1 / (1 + (2 * 20 * s⁻¹) ^ 2) = 2 / 27 := by
    rw [mul_pow, inv_pow, sq]
    norm_num
  rw [e, sq]
  field_simp
  ring

/-- The first solid angle is differentiable at the regular tetrahedron. -/
theorem angle_differentiable : DifferentiableAt ℝ angle two := by
  have a := angle_deriv (corner_deriv 0 1 2 3 4 5) (by norm_num [corner, two])
  have eq : angle = fun y : Fin 6 → ℝ => 2 * (Real.pi / 2 - Real.arctan
      (2 * corner ![y 0, y 1, y 2, y 3, y 4, y 5] / Real.sqrt (gram y))) := by
    ext y
    have self : ![y 0, y 1, y 2, y 3, y 4, y 5] = y := by
      ext k; fin_cases k <;> rfl
    rw [self]
    rfl
  rw [eq]
  exact a.differentiableAt

/-- The derivative of the compression is negative in each edge length. -/
theorem press_deriv : HasFDerivAt press ((-(8 / 3 * δoct / Real.sqrt 128)) • total) two := by
  have a₀ := angle_deriv (corner_deriv 0 1 2 3 4 5) (by norm_num [corner, two])
  have a₁ := angle_deriv (corner_deriv 0 5 4 3 2 1) (by norm_num [corner, two])
  have a₂ := angle_deriv (corner_deriv 1 5 3 4 2 0) (by norm_num [corner, two])
  have a₃ := angle_deriv (corner_deriv 2 4 3 5 1 0) (by norm_num [corner, two])
  have root := gram_deriv.sqrt (by rw [gram_two]; norm_num)
  have big := ((root.mul_const (12 : ℝ)⁻¹).const_mul (-δoct)).add
    ((((a₀.add a₁).add a₂).add a₃).mul_const (3 : ℝ)⁻¹)
  have eq : press = fun y => -δoct * (Real.sqrt (gram y) * (12 : ℝ)⁻¹) +
      (2 * (Real.pi / 2 - Real.arctan (2 * corner ![y 0, y 1, y 2, y 3, y 4, y 5] /
          Real.sqrt (gram y))) +
        2 * (Real.pi / 2 - Real.arctan (2 * corner ![y 0, y 5, y 4, y 3, y 2, y 1] /
          Real.sqrt (gram y))) +
        2 * (Real.pi / 2 - Real.arctan (2 * corner ![y 1, y 5, y 3, y 4, y 2, y 0] /
          Real.sqrt (gram y))) +
        2 * (Real.pi / 2 - Real.arctan (2 * corner ![y 2, y 4, y 3, y 5, y 1, y 0] /
          Real.sqrt (gram y)))) * (3 : ℝ)⁻¹ := by
    ext y
    have self : ![y 0, y 1, y 2, y 3, y 4, y 5] = y := by
      ext k; fin_cases k <;> rfl
    unfold press angle
    rw [gram_turn₁, gram_turn₂, gram_turn₃, self]
    simp only [turn₁, turn₂, turn₃]
    ring
  rw [eq]
  refine HasFDerivAt.congr_fderiv big ?_
  ext h
  have pos : (0:ℝ) < Real.sqrt 128 := by positivity
  simp only [gram_two, smul_apply, add_apply, sub_apply, smul_eq_mul, total_apply,
    ContinuousLinearMap.proj_apply]
  field_simp
  ring

/-- The solid angle of the regular tetrahedron. -/
theorem angle_two : angle two = 2 * Real.arctan (Real.sqrt 2 / 5) := by
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have root : Real.sqrt 128 = 8 * Real.sqrt 2 := by
    rw [show (128:ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have val : corner two = 20 := by norm_num [corner, two]
  unfold angle
  rw [gram_two, val, root, ← Real.arctan_inv_of_pos (by positivity)]
  congr 2
  field_simp
  linarith only [sq]

theorem press_two : press two = pt := by
  have t₁ : turn₁ two = two := by ext k; fin_cases k <;> rfl
  have t₂ : turn₂ two = two := by ext k; fin_cases k <;> rfl
  have t₃ : turn₃ two = two := by ext k; fin_cases k <;> rfl
  have e := eight_pt
  have root : Real.sqrt 128 = 2 * Real.sqrt 32 := by
    rw [show (128:ℝ) = 2 ^ 2 * 32 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  unfold press
  rw [t₁, t₂, t₃, angle_two, gram_two, root]
  have p : pt = 4 * Real.arctan (Real.sqrt 2 / 5) - Real.pi / 3 := rfl
  linarith only [e, p]

end Crystal.Volume
