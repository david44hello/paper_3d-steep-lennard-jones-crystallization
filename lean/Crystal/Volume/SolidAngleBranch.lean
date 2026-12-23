-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib

/-!
# The angle sum of a spherical triangle in terms of its edges

The three edge vectors have lengths `u`, `v`, `w` and inner products `x`, `y`, `z`, and `D` is the
absolute value of their determinant. The angles between the normals of the three faces are
given by their cosines and sines.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume

/-- The product of three complex numbers whose arguments are the angles between the normals. -/
theorem normal_product {u v w x y z D : ℝ}
    (gram : D ^ 2 = u ^ 2 * v ^ 2 * w ^ 2 + 2 * x * y * z - u ^ 2 * x ^ 2 - v ^ 2 * y ^ 2 -
      w ^ 2 * z ^ 2) :
    (((x * y - z * w ^ 2 : ℝ) : ℂ) - (D * w : ℝ) * Complex.I) *
        (((y * z - x * u ^ 2 : ℝ) : ℂ) - (D * u : ℝ) * Complex.I) *
        (((x * z - y * v ^ 2 : ℝ) : ℂ) - (D * v : ℝ) * Complex.I) =
      (((v * w - x) * (u * w - y) * (u * v - z) / 2 : ℝ) : ℂ) *
        (((u * v * w + u * x + v * y + w * z : ℝ) : ℂ) + (D : ℝ) * Complex.I) ^ 2 := by
  have re : (x * y - z * w ^ 2) * (y * z - x * u ^ 2) * (x * z - y * v ^ 2) -
      D ^ 2 * ((x * y - z * w ^ 2) * (u * v) + (y * z - x * u ^ 2) * (w * v) +
        (x * z - y * v ^ 2) * (w * u)) =
      (v * w - x) * (u * w - y) * (u * v - z) / 2 *
        ((u * v * w + u * x + v * y + w * z) ^ 2 - D ^ 2) := by
    linear_combination ((v * w - x) * (u * w - y) * (u * v - z) / 2 -
      ((x * y - z * w ^ 2) * (u * v) + (y * z - x * u ^ 2) * (w * v) +
        (x * z - y * v ^ 2) * (w * u))) * gram
  have im : D * (D ^ 2 * (u * v * w) - ((x * y - z * w ^ 2) * (y * z - x * u ^ 2) * v +
      (x * y - z * w ^ 2) * (x * z - y * v ^ 2) * u +
        (y * z - x * u ^ 2) * (x * z - y * v ^ 2) * w)) =
      (v * w - x) * (u * w - y) * (u * v - z) / 2 *
        (2 * (u * v * w + u * x + v * y + w * z) * D) := by
    linear_combination D * (u * v * w) * gram
  generalize x * y - z * w ^ 2 = p₁ at *
  generalize y * z - x * u ^ 2 = p₂ at *
  generalize x * z - y * v ^ 2 = p₃ at *
  generalize (v * w - x) * (u * w - y) * (u * v - z) / 2 = l at *
  generalize u * v * w + u * x + v * y + w * z = A at *
  have re' := congrArg (fun t : ℝ => (t : ℂ)) re
  have im' := congrArg (fun t : ℝ => (t : ℂ)) im
  push_cast at re' im' ⊢
  linear_combination re' + Complex.I * im' +
    ((D : ℂ) ^ 2 * (p₁ * (u * v) + p₂ * (w * v) + p₃ * (w * u)) -
      Complex.I * D ^ 3 * (u * v * w) - l * D ^ 2) * Complex.I_sq

/-- An angle with a known sine and cosine as an argument. -/
theorem exp_angle {θ M c s : ℝ} (hc : Real.cos θ * M = c) (hs : Real.sin θ * M = s) :
    Complex.exp ((-θ : ℝ) * Complex.I) * M = (c : ℂ) - s * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    ← hc, ← hs]
  push_cast
  ring

/-- The polar form of a point of the upper half plane. -/
theorem exp_arccot (A : ℝ) {D : ℝ} (hD : 0 < D) :
    Complex.exp ((Real.pi / 2 - Real.arctan (A / D) : ℝ) * Complex.I) *
      (Real.sqrt (A ^ 2 + D ^ 2) : ℝ) = (A : ℂ) + D * Complex.I := by
  have root : Real.sqrt (1 + (A / D) ^ 2) = Real.sqrt (A ^ 2 + D ^ 2) / D := by
    rw [show 1 + (A / D) ^ 2 = (A ^ 2 + D ^ 2) / D ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  have pos : 0 < Real.sqrt (A ^ 2 + D ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : Real.cos (Real.pi / 2 - Real.arctan (A / D)) * Real.sqrt (A ^ 2 + D ^ 2) = A := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, root]
    field_simp
  have hs : Real.sin (Real.pi / 2 - Real.arctan (A / D)) * Real.sqrt (A ^ 2 + D ^ 2) = D := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, root]
    field_simp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_mul, mul_right_comm,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hc, hs]

/-- Angles in an interval of length less than one turn are determined by their argument. -/
theorem angle_unique {φ ψ M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (h : Complex.exp ((φ : ℝ) * Complex.I) * M = Complex.exp ((ψ : ℝ) * Complex.I) * N)
    (near : |φ - ψ| < 2 * Real.pi) : φ = ψ := by
  have norms := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM.le,
    Real.norm_of_nonneg hN.le] at norms
  subst norms
  have eq := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hM.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have real : φ = ψ + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have turn : (0 : ℝ) < 2 * Real.pi := by linarith only [Real.pi_pos]
  have small : |(n : ℝ)| < 1 := by
    rw [real, add_sub_cancel_left, abs_mul, abs_of_pos turn] at near
    exact (mul_lt_iff_lt_one_left turn).mp near
  have zero : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast small)
  rw [real, zero, Int.cast_zero, zero_mul, add_zero]

/-- The angle sum in terms of the edges. -/
theorem angle_sum {u v w x y z D θ₁ θ₂ θ₃ M₁ M₂ M₃ : ℝ} (hD : 0 < D)
    (gram : D ^ 2 = u ^ 2 * v ^ 2 * w ^ 2 + 2 * x * y * z - u ^ 2 * x ^ 2 - v ^ 2 * y ^ 2 -
      w ^ 2 * z ^ 2)
    (hx : x < v * w) (hy : y < u * w) (hz : z < u * v)
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃)
    (c₁ : Real.cos θ₁ * M₁ = x * y - z * w ^ 2) (s₁ : Real.sin θ₁ * M₁ = D * w)
    (c₂ : Real.cos θ₂ * M₂ = y * z - x * u ^ 2) (s₂ : Real.sin θ₂ * M₂ = D * u)
    (c₃ : Real.cos θ₃ * M₃ = x * z - y * v ^ 2) (s₃ : Real.sin θ₃ * M₃ = D * v)
    (low : 0 ≤ 2 * Real.pi - θ₁ - θ₂ - θ₃) (high : 2 * Real.pi - θ₁ - θ₂ - θ₃ ≤ 2 * Real.pi) :
    2 * Real.pi - θ₁ - θ₂ - θ₃ =
      2 * (Real.pi / 2 - Real.arctan ((u * v * w + u * x + v * y + w * z) / D)) := by
  set A := u * v * w + u * x + v * y + w * z with hA
  set R := Real.sqrt (A ^ 2 + D ^ 2) with hR
  have pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have factor : 0 < (v * w - x) * (u * w - y) * (u * v - z) / 2 := by
    have := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) (sub_pos.mpr hz)
    linarith only [this]
  refine angle_unique (M := M₁ * M₂ * M₃)
    (N := (v * w - x) * (u * w - y) * (u * v - z) / 2 * R ^ 2)
    (mul_pos (mul_pos h₁ h₂) h₃) (mul_pos factor (by positivity)) ?_ ?_
  · have product := normal_product gram
    rw [← exp_angle c₁ s₁, ← exp_angle c₂ s₂, ← exp_angle c₃ s₃, ← hA, ← exp_arccot A hD] at product
    have turn : Complex.exp ((2 * Real.pi - θ₁ - θ₂ - θ₃ : ℝ) * Complex.I) =
        Complex.exp ((-θ₁ : ℝ) * Complex.I) * Complex.exp ((-θ₂ : ℝ) * Complex.I) *
          Complex.exp ((-θ₃ : ℝ) * Complex.I) := by
      have split : ((2 * Real.pi - θ₁ - θ₂ - θ₃ : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I +
          ((-θ₁ : ℝ) * Complex.I + (-θ₂ : ℝ) * Complex.I + (-θ₃ : ℝ) * Complex.I) := by
        push_cast
        ring
      rw [split, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_add,
        Complex.exp_add]
    have double : Complex.exp ((2 * (Real.pi / 2 - Real.arctan (A / D)) : ℝ) * Complex.I) =
        Complex.exp ((Real.pi / 2 - Real.arctan (A / D) : ℝ) * Complex.I) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [turn, double]
    push_cast at product ⊢
    linear_combination product
  · have l := Real.neg_pi_div_two_lt_arctan (A / D)
    have r := Real.arctan_lt_pi_div_two (A / D)
    rw [abs_lt]
    constructor <;> linarith only [l, r, low, high]

end Crystal.Volume
