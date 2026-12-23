-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Compression
import Mathlib

/-!
# The circumradius of a nearly regular tetrahedron

The circumcenter solves a linear system with the Gram matrix of three edge vectors. Its distance
to the vertices is a continuous function of the edge lengths, with square 3/2 at the regular
tetrahedron of edge two.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical RealInnerProductSpace

/-- The determinant of the symmetric matrix with diagonal `a, b, c`. -/
def det₃ (a b c p q r : ℝ) : ℝ := a * (b * c - r ^ 2) - p * (p * c - r * q) + q * (p * r - b * q)

/-- The numerators in Cramer's rule for half the diagonal as right-hand side. -/
def num₁ (a b c p q r : ℝ) : ℝ :=
  a / 2 * (b * c - r ^ 2) - p * (b / 2 * c - r * (c / 2)) + q * (b / 2 * r - b * (c / 2))
def num₂ (a b c p q r : ℝ) : ℝ :=
  a * (b / 2 * c - r * (c / 2)) - a / 2 * (p * c - r * q) + q * (p * (c / 2) - b / 2 * q)
def num₃ (a b c p q r : ℝ) : ℝ :=
  a * (b * (c / 2) - b / 2 * r) - p * (p * (c / 2) - b / 2 * q) + a / 2 * (p * r - b * q)

/-- The square of the circumradius. -/
def rad (a b c p q r : ℝ) : ℝ :=
  (num₁ a b c p q r * a + num₂ a b c p q r * b + num₃ a b c p q r * c) / (2 * det₃ a b c p q r)

/-- A point with the same distance from the origin and from three given points. -/
theorem exists_center {u₁ u₂ u₃ : Point} {a b c p q r : ℝ} (ha : ⟪u₁, u₁⟫ = a) (hb : ⟪u₂, u₂⟫ = b)
    (hc : ⟪u₃, u₃⟫ = c) (hp : ⟪u₁, u₂⟫ = p) (hq : ⟪u₁, u₃⟫ = q) (hr : ⟪u₂, u₃⟫ = r)
    (hd : det₃ a b c p q r ≠ 0) :
    ∃ x : Point, ‖x‖ ^ 2 = rad a b c p q r ∧ ‖x - u₁‖ = ‖x‖ ∧ ‖x - u₂‖ = ‖x‖ ∧ ‖x - u₃‖ = ‖x‖ := by
  set d := det₃ a b c p q r with hdef
  set x := (num₁ a b c p q r / d) • u₁ + (num₂ a b c p q r / d) • u₂ +
    (num₃ a b c p q r / d) • u₃ with hx
  have hp' : ⟪u₂, u₁⟫ = p := by rw [real_inner_comm, hp]
  have hq' : ⟪u₃, u₁⟫ = q := by rw [real_inner_comm, hq]
  have hr' : ⟪u₃, u₂⟫ = r := by rw [real_inner_comm, hr]
  have x₁ : ⟪x, u₁⟫ = a / 2 := by
    rw [hx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, ha, hp', hq']
    field_simp
    rw [hdef]
    unfold num₁ num₂ num₃ det₃
    ring
  have x₂ : ⟪x, u₂⟫ = b / 2 := by
    rw [hx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hp, hb, hr']
    field_simp
    rw [hdef]
    unfold num₁ num₂ num₃ det₃
    ring
  have x₃ : ⟪x, u₃⟫ = c / 2 := by
    rw [hx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hq, hr, hc]
    field_simp
    rw [hdef]
    unfold num₁ num₂ num₃ det₃
    ring
  have same {u : Point} {s : ℝ} (h : ⟪x, u⟫ = s / 2) (hu : ⟪u, u⟫ = s) : ‖x - u‖ = ‖x‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_sub_sq_real, h, ← real_inner_self_eq_norm_sq u, hu]
    ring
  refine ⟨x, ?_, same x₁ ha, same x₂ hb, same x₃ hc⟩
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [hx]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, x₁, x₂, x₃]
  unfold rad
  rw [← hdef]
  field_simp

/-- The square of the circumradius as a function of the edge lengths. -/
def radEdges (y : Fin 6 → ℝ) : ℝ :=
  rad (y 0 ^ 2) (y 1 ^ 2) (y 2 ^ 2) ((y 0 ^ 2 + y 1 ^ 2 - y 5 ^ 2) / 2)
    ((y 0 ^ 2 + y 2 ^ 2 - y 4 ^ 2) / 2) ((y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) / 2)

def detEdges (y : Fin 6 → ℝ) : ℝ :=
  det₃ (y 0 ^ 2) (y 1 ^ 2) (y 2 ^ 2) ((y 0 ^ 2 + y 1 ^ 2 - y 5 ^ 2) / 2)
    ((y 0 ^ 2 + y 2 ^ 2 - y 4 ^ 2) / 2) ((y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) / 2)

theorem circum_le {v p q r : Point} (hd : detEdges (edges v p q r) ≠ 0) :
    circum {v, p, q, r} ≤ Real.sqrt (radEdges (edges v p q r)) := by
  have inner (a b : Point) : ⟪a - v, b - v⟫ = (dist v a ^ 2 + dist v b ^ 2 - dist a b ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, dist_comm v a, dist_comm v b, dist_eq_norm, dist_eq_norm,
      dist_eq_norm]
    ring
  have self (a : Point) : ⟪a - v, a - v⟫ = dist v a ^ 2 := by
    rw [inner, dist_self]
    ring
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := exists_center (self p) (self q) (self r) (inner p q) (inner p r)
    (inner q r) hd
  have root : ‖x‖ = Real.sqrt (radEdges (edges v p q r)) := by
    rw [← Real.sqrt_sq (norm_nonneg x), hx]
    rfl
  rw [← root]
  refine csInf_le ⟨0, ?_⟩ ⟨v + x, ?_⟩
  · rintro R ⟨c, hc⟩
    rw [← hc v (by simp)]
    exact dist_nonneg
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [dist_eq_norm, add_sub_cancel_left]
    · rw [dist_eq_norm, ← h₁]
      congr 1
      abel
    · rw [dist_eq_norm, ← h₂]
      congr 1
      abel
    · rw [dist_eq_norm, ← h₃]
      congr 1
      abel

/-- The circumradius of a nearly regular tetrahedron is less than 1.41. -/
theorem circum_near : ∀ᶠ y in 𝓝 two, ∀ v p q r : Point, edges v p q r = y →
    circum {v, p, q, r} < 1.41 := by
  have contd : Continuous detEdges := by
    unfold detEdges det₃
    fun_prop
  have valued : detEdges two = 32 := by norm_num [detEdges, det₃, two]
  have cont : ContinuousAt radEdges two := by
    unfold radEdges rad
    refine ContinuousAt.div ?_ ?_ ?_
    · unfold num₁ num₂ num₃
      fun_prop
    · exact (continuous_const.mul contd).continuousAt
    · have : (2 : ℝ) * detEdges two ≠ 0 := by rw [valued]; norm_num
      exact this
  have value : radEdges two = 3 / 2 := by
    norm_num [radEdges, rad, num₁, num₂, num₃, det₃, two]
  have h₁ : ∀ᶠ y in 𝓝 two, radEdges y < 1.41 ^ 2 :=
    cont.eventually_lt_const (by rw [value]; norm_num)
  have h₂ : ∀ᶠ y in 𝓝 two, detEdges y ≠ 0 :=
    contd.continuousAt.eventually_ne (by rw [valued]; norm_num)
  filter_upwards [h₁, h₂] with y small ne v p q r eq
  subst eq
  exact (circum_le ne).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr small)

end Crystal.Volume
