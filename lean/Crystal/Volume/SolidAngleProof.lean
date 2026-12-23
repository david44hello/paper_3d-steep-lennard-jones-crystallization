-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialScore
public import Crystal.Volume.RadialSigns
public import Crystal.Volume.SolidAngle
public import Crystal.Volume.SolidAngleBranch
public import Crystal.Volume.SolidAngleGirard
import Mathlib

/-!
# The solid angle of a simplex

The solid angle at a vertex of a nondegenerate simplex in terms of the six edge lengths.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module MeasureTheory
open scoped RealInnerProductSpace

/-! ### Normals of the faces -/

/-- The vector product. -/
def normal (y z : Point) : Point :=
  !₂[y 1 * z 2 - y 2 * z 1, y 2 * z 0 - y 0 * z 2, y 0 * z 1 - y 1 * z 0]

theorem inner_coord (x y : Point) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem normal_zero (y z : Point) : normal y z 0 = y 1 * z 2 - y 2 * z 1 := rfl
theorem normal_one (y z : Point) : normal y z 1 = y 2 * z 0 - y 0 * z 2 := rfl
theorem normal_two (y z : Point) : normal y z 2 = y 0 * z 1 - y 1 * z 0 := rfl

theorem inner_normal (x y z : Point) : ⟪normal y z, x⟫ = det x y z := by
  rw [inner_coord, normal_zero, normal_one, normal_two, det]
  ring

theorem det_cycle (x y z : Point) : det x y z = det y z x := by
  unfold det
  ring

theorem normal_inner_normal (x y z : Point) :
    ⟪normal x y, normal y z⟫ = ⟪x, y⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ⟪y, y⟫ := by
  simp only [inner_coord, normal_zero, normal_one, normal_two]
  ring

theorem normal_self (x y : Point) :
    ⟪normal x y, normal x y⟫ = ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2 := by
  simp only [inner_coord, normal_zero, normal_one, normal_two]
  ring

theorem normal_gram (x y z : Point) :
    ⟪normal x y, normal x y⟫ * ⟪normal y z, normal y z⟫ -
      ⟪normal x y, normal y z⟫ * ⟪normal x y, normal y z⟫ = det x y z ^ 2 * ⟪y, y⟫ := by
  simp only [inner_coord, normal_zero, normal_one, normal_two, det]
  ring

theorem det_gram (x y z : Point) : det x y z ^ 2 =
    ⟪x, x⟫ * ⟪y, y⟫ * ⟪z, z⟫ + 2 * ⟪y, z⟫ * ⟪x, z⟫ * ⟪x, y⟫ - ⟪x, x⟫ * ⟪y, z⟫ ^ 2 -
      ⟪y, y⟫ * ⟪x, z⟫ ^ 2 - ⟪z, z⟫ * ⟪x, y⟫ ^ 2 := by
  simp only [inner_coord, det]
  ring

section
variable {x y z : Point} (hD : det x y z ≠ 0)
include hD

theorem normal_ne : normal y z ≠ 0 := by
  intro zero
  rw [← inner_normal, zero, inner_zero_left] at hD
  exact hD rfl

theorem inner_lt : ⟪y, z⟫ < ‖y‖ * ‖z‖ := by
  have pos := real_inner_self_pos.mpr (normal_ne hD)
  rw [normal_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at pos
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (sub_pos.mp pos)

omit hD in
/-- The angle between the normals of two faces with the common edge `y`. -/
theorem normal_angle :
    Real.cos (InnerProductGeometry.angle (normal x y) (normal y z)) *
        (‖normal x y‖ * ‖normal y z‖) = ⟪x, y⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ‖y‖ ^ 2 ∧
      Real.sin (InnerProductGeometry.angle (normal x y) (normal y z)) *
        (‖normal x y‖ * ‖normal y z‖) = |det x y z| * ‖y‖ := by
  constructor
  · rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, normal_inner_normal,
      real_inner_self_eq_norm_sq]
  · rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, normal_gram, real_inner_self_eq_norm_sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)]

theorem edge_ne : y ≠ 0 := by
  rintro rfl
  exact hD (by simp [det])

theorem normal_sin_pos :
    0 < Real.sin (InnerProductGeometry.angle (normal x y) (normal y z)) := by
  have value := (normal_angle (x := x) (y := y) (z := z)).2
  have right : 0 < |det x y z| * ‖y‖ :=
    mul_pos (abs_pos.mpr hD) (norm_pos_iff.mpr (edge_ne hD))
  rw [← value] at right
  exact pos_of_mul_pos_left right (by positivity)

end

/-! ### The area in terms of the edge vectors -/

/-- The area of the triangle spanned by three edge vectors. -/
theorem area_formula (b : Basis (Fin 3) ℝ Point) (hD : det (b 0) (b 1) (b 2) ≠ 0) :
    ((volume : Measure Point).toSphere (closedTri b)).toReal =
      2 * (Real.pi / 2 - Real.arctan
        ((‖b 0‖ * ‖b 1‖ * ‖b 2‖ + ‖b 0‖ * ⟪b 1, b 2⟫ + ‖b 1‖ * ⟪b 0, b 2⟫ + ‖b 2‖ * ⟪b 0, b 1⟫) /
          |det (b 0) (b 1) (b 2)|)) := by
  set x := b 0 with hx
  set y := b 1 with hy
  set z := b 2 with hz
  set D := det x y z with hDdef
  have h₁ : det y z x ≠ 0 := by rwa [← det_cycle]
  have h₂ : det z x y ≠ 0 := by rwa [← det_cycle]
  have area := area_eq b (n := ![D • normal y z, D • normal z x, D • normal x y])
    (κ := D ^ 2) (by positivity) (by
      intro m t
      have eq := expand b t
      rw [← hx, ← hy, ← hz] at eq
      fin_cases m
      · change ⟪D • normal y z, t⟫ = D ^ 2 * b.coord 0 t
        rw [real_inner_smul_left, inner_normal]
        nth_rewrite 1 [eq]
        rw [det_first]
        ring
      · change ⟪D • normal z x, t⟫ = D ^ 2 * b.coord 1 t
        rw [real_inner_smul_left, inner_normal, det_cycle, det_cycle]
        nth_rewrite 1 [eq]
        rw [det_second]
        ring
      · change ⟪D • normal x y, t⟫ = D ^ 2 * b.coord 2 t
        rw [real_inner_smul_left, inner_normal, det_cycle]
        nth_rewrite 1 [eq]
        rw [det_third]
        ring)
  change _ = 3 * inBall.real (half (D • normal y z) ∩ half (D • normal z x) ∩
    half (D • normal x y)) at area
  have n₀ : D • normal y z ≠ 0 := smul_ne_zero hD (normal_ne hD)
  have n₁ : D • normal z x ≠ 0 := smul_ne_zero hD (normal_ne h₁)
  have n₂ : D • normal x y ≠ 0 := smul_ne_zero hD (normal_ne h₂)
  have a₀ := InnerProductGeometry.angle_smul_smul hD (normal y z) (normal z x)
  have a₁ := InnerProductGeometry.angle_smul_smul hD (normal z x) (normal x y)
  have a₂ := InnerProductGeometry.angle_smul_smul hD (normal y z) (normal x y)
  have a₃ := InnerProductGeometry.angle_comm (normal y z) (normal x y)
  have cone := inBall_cone n₀ n₁ n₂ (by rw [a₀]; exact normal_sin_pos h₁)
    (by rw [a₂, a₃]; exact normal_sin_pos hD) (by rw [a₁]; exact normal_sin_pos h₂)
  have upper := inBall_cone_le (m := D • normal z x) (n := D • normal x y) n₀
  rw [a₀, a₁, a₂, a₃] at cone
  rw [area, cone]
  rw [cone] at upper
  have lower : 0 ≤ 3 * inBall.real (half (D • normal y z) ∩ half (D • normal z x) ∩
      half (D • normal x y)) := mul_nonneg (by norm_num) measureReal_nonneg
  rw [cone] at lower
  have pos {s t : Point} (hs : s ≠ 0) (ht : t ≠ 0) : 0 < ‖s‖ * ‖t‖ :=
    mul_pos (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)
  have e₀ := normal_angle (x := y) (y := z) (z := x)
  have e₁ := normal_angle (x := z) (y := x) (z := y)
  have e₂ := normal_angle (x := x) (y := y) (z := z)
  rw [← det_cycle, ← hDdef] at e₀
  rw [det_cycle, ← hDdef] at e₁
  have gram := det_gram x y z
  simp only [real_inner_self_eq_norm_sq] at gram
  have yx := real_inner_comm x y
  have zx := real_inner_comm x z
  have zy := real_inner_comm y z
  refine angle_sum (abs_pos.mpr hD) ?_ (inner_lt hD) ?_ (inner_lt h₂)
    (pos (normal_ne hD) (normal_ne h₁)) (pos (normal_ne h₁) (normal_ne h₂))
    (pos (normal_ne h₂) (normal_ne hD)) ?_ e₀.2 ?_ e₁.2 ?_ e₂.2 lower upper
  · rw [sq_abs]
    exact gram
  · rw [← zx, mul_comm]
    exact inner_lt h₁
  · rw [e₀.1, zx, yx]
  · rw [e₁.1, zx, zy]
  · rw [e₂.1]
    ring

/-! ### The formula in terms of the edge lengths -/

theorem dist_sq_coord (x y : Point) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- The polynomial Δ is four times the square of the determinant of the edge vectors. -/
theorem delta_eq_det (v p q r : Point) :
    Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2) (dist p r ^ 2)
      (dist p q ^ 2) = 4 * det (p - v) (q - v) (r - v) ^ 2 := by
  simp only [dist_sq_coord, Delta, det, PiLp.sub_apply]
  ring

theorem inner_of_dist (v p q : Point) :
    ⟪p - v, q - v⟫ = (dist v p ^ 2 + dist v q ^ 2 - dist p q ^ 2) / 2 := by
  simp only [dist_sq_coord, inner_coord, PiLp.sub_apply]
  ring

/-- The formula for the solid angle of a nondegenerate simplex. -/
theorem solidAngle : SolidAngle := by
  intro v p q r pos
  rw [delta_eq_det] at pos ⊢
  have hD : det (p - v) (q - v) (r - v) ≠ 0 := by
    intro zero
    rw [zero] at pos
    norm_num at pos
  set b := basisOfLinearIndependentOfCardEqFinrank (independent_of_det hD) (by simp) with hb
  have b₀ : b 0 = p - v := by simp [hb]
  have b₁ : b 1 = q - v := by simp [hb]
  have b₂ : b 2 = r - v := by simp [hb]
  have area := sol_eq_area b₀ b₁ b₂
  rw [area_formula b (by rwa [b₀, b₁, b₂]), b₀, b₁, b₂] at area
  simp only [Finset.coe_insert, Finset.coe_singleton] at area
  have root : Real.sqrt (4 * det (p - v) (q - v) (r - v) ^ 2) =
      2 * |det (p - v) (q - v) (r - v)| := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_two]
  rw [area, root, mul_div_mul_left _ _ two_ne_zero, inner_of_dist, inner_of_dist, inner_of_dist,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm p v, dist_comm q v, dist_comm r v]
  congr 4
  ring

end Crystal.Volume
