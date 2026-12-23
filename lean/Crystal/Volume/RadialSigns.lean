-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Shells
import Mathlib

/-!
# Signs of determinants in the two stars

Finite facts about the triangles of contacts in the ideal stars, and their stability under small
displacements of the sites.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Geo Filter Topology

/-- The determinant of three integer triples. -/
def idet (a b c : Z3) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The determinant of three vectors. -/
def det (x y z : E3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The sites of the first two shells. -/
def shell (ε ε' : ℤ) : Finset Z3 := Star ε ε' ∪ Far ε ε'

/-- The triangles of mutual contacts in a star. -/
def triangles (ε ε' : ℤ) : Finset (Finset Z3) :=
  ((Star ε ε').powersetCard 3).filter fun F => ∀ a ∈ F, ∀ b ∈ F, a ≠ b → N (a - b) = 9

/-! ### Finite checks -/

theorem card_triangles : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (triangles ε ε').card = 8 := by decide +kernel

/-- Every contact lies in a triangle. -/
theorem triangles_cover : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∃ F ∈ triangles ε ε', a ∈ F := by decide +kernel

/-- The vectors of a triangle are independent, and every other site of the first two shells
lies strictly beyond one of its three planes. -/
theorem triangle_signs : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', N (a - b) = 9 → ∀ c ∈ Star ε ε', N (b - c) = 9 →
      N (c - a) = 9 → idet a b c ≠ 0 ∧ ∀ p ∈ shell ε ε', p = a ∨ p = b ∨ p = c ∨
        idet p b c * idet a b c < 0 ∨ idet a p c * idet a b c < 0 ∨
          idet a b p * idet a b c < 0 := by decide +kernel

/-! ### Stability -/

theorem det_pos (a b c : Z3) :
    det (pos a) (pos b) (pos c) = 1 / 3 * (√3 / 6) * √(2 / 3) * (idet a b c : ℝ) := by
  simp only [det, idet, pos, Matrix.cons_val]
  push_cast
  ring

theorem det_continuous : Continuous fun x : E3 × E3 × E3 => det x.1 x.2.1 x.2.2 := by
  unfold det
  fun_prop

/-- For small displacements a nonzero determinant keeps its sign. -/
theorem det_stable (a b c : Z3) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y z : E3, dist x (pos a) ≤ ε →
    dist y (pos b) ≤ ε → dist z (pos c) ≤ ε → idet a b c ≠ 0 →
      0 < (idet a b c : ℝ) * det x y z := by
  by_cases zero : idet a b c = 0
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ not => absurd zero not
  have cont : Continuous fun x : E3 × E3 × E3 => (idet a b c : ℝ) * det x.1 x.2.1 x.2.2 :=
    continuous_const.mul det_continuous
  have start : 0 < (idet a b c : ℝ) * det (pos a) (pos b) (pos c) := by
    rw [det_pos]
    have : (0 : ℝ) < (idet a b c : ℝ) ^ 2 := by positivity
    have root : 0 < 1 / 3 * (√3 / 6) * √(2 / 3) := by positivity
    calc (0 : ℝ) < 1 / 3 * (√3 / 6) * √(2 / 3) * (idet a b c : ℝ) ^ 2 := mul_pos root this
      _ = _ := by ring
  have near : ∀ᶠ x : E3 × E3 × E3 in 𝓝 (pos a, pos b, pos c),
      0 < (idet a b c : ℝ) * det x.1 x.2.1 x.2.2 :=
    (cont.tendsto (pos a, pos b, pos c)).eventually_const_lt start
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε x y z hx hy hz _
  refine ball (y := (x, y, z)) ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt (hx.trans_lt hε.2) (max_lt (hy.trans_lt hε.2) (hz.trans_lt hε.2))

theorem det_stable_finset (I : Finset Z3) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I,
    ∀ x y z : E3, dist x (pos a) ≤ ε → dist y (pos b) ≤ ε → dist z (pos c) ≤ ε →
      idet a b c ≠ 0 → 0 < (idet a b c : ℝ) * det x y z :=
  (eventually_all_finset I).mpr fun a _ => (eventually_all_finset I).mpr fun b _ =>
    (eventually_all_finset I).mpr fun c _ => det_stable a b c

/-- One tolerance serves all four stars. -/
theorem shell_stable : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ ({1, -1} : Finset ℤ),
    ∀ e' ∈ ({1, -1} : Finset ℤ), ∀ a ∈ shell e e', ∀ b ∈ shell e e', ∀ c ∈ shell e e',
      ∀ x y z : E3, dist x (pos a) ≤ ε → dist y (pos b) ≤ ε → dist z (pos c) ≤ ε →
        idet a b c ≠ 0 → 0 < (idet a b c : ℝ) * det x y z :=
  (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr fun _ _ =>
    det_stable_finset _

/-! ### Determinants and coordinates -/

theorem det_first (α β γ : ℝ) (x y z : E3) :
    det (α • x + β • y + γ • z) y z = α * det x y z := by
  simp only [det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det_second (α β γ : ℝ) (x y z : E3) :
    det x (α • x + β • y + γ • z) z = β * det x y z := by
  simp only [det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det_third (α β γ : ℝ) (x y z : E3) :
    det x y (α • x + β • y + γ • z) = γ * det x y z := by
  simp only [det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Vectors with nonzero determinant are independent. -/
theorem independent_of_det {x y z : E3} (h : det x y z ≠ 0) :
    LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val] at hg
  have zero (y z : E3) : det 0 y z = 0 := by simp [det]
  have zero' (x z : E3) : det x 0 z = 0 := by simp [det]
  have zero'' (x y : E3) : det x y 0 = 0 := by simp [det]
  have h₀ := det_first (g 0) (g 1) (g 2) x y z
  have h₁ := det_second (g 0) (g 1) (g 2) x y z
  have h₂ := det_third (g 0) (g 1) (g 2) x y z
  rw [hg, zero] at h₀
  rw [hg, zero'] at h₁
  rw [hg, zero''] at h₂
  intro m
  fin_cases m
  · exact (mul_eq_zero.mp h₀.symm).resolve_right h
  · exact (mul_eq_zero.mp h₁.symm).resolve_right h
  · exact (mul_eq_zero.mp h₂.symm).resolve_right h

end Crystal.Volume
