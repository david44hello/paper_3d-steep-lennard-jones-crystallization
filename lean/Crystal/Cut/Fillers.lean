-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs
public import Crystal.Defs.Contacts
import Mathlib.Tactic

/-!
# Added sites near a chart

Close-packed layers leave no hole of radius `3/4`. Hence a separated set which contains an accurate
chart has no further points in the inner region of the chart.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace Filler

/-- One vertex of a unit triangle is within `1/√3` of a given point of the triangle. -/
theorem triangle {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    ∃ m n : ℤ, (u - m) ^ 2 + (u - m) * (v - n) + (v - n) ^ 2 ≤ 1 / 3 := by
  by_contra far
  push Not at far
  have h₀ := far 0 0
  have h₁ := far 1 0
  have h₂ := far 0 1
  push_cast at h₀ h₁ h₂
  have hw : 0 ≤ 1 - u - v := by linarith only [h]
  nlinarith only [mul_nonneg hw (sub_nonneg.mpr h₀.le), mul_nonneg hu (sub_nonneg.mpr h₁.le),
    mul_nonneg hv (sub_nonneg.mpr h₂.le), h₀, h₁, h₂, hu, hv, hw, sq_nonneg (u - v),
    sq_nonneg (u - 1 / 3), sq_nonneg (v - 1 / 3), sq_nonneg (u + v - 2 / 3)]

/-- The planar covering radius of the triangular lattice. -/
theorem planar (u v : ℝ) :
    ∃ m n : ℤ, (u - m) ^ 2 + (u - m) * (v - n) + (v - n) ^ 2 ≤ 1 / 3 := by
  have hu := Int.floor_add_fract u
  have hv := Int.floor_add_fract v
  rcases le_total (Int.fract u + Int.fract v) 1 with h | h
  · obtain ⟨m, n, le⟩ := triangle (Int.fract_nonneg u) (Int.fract_nonneg v) h
    refine ⟨⌊u⌋ + m, ⌊v⌋ + n, le_of_eq_of_le ?_ le⟩
    push_cast
    rw [show u - (⌊u⌋ + m) = Int.fract u - m by linarith only [hu],
      show v - (⌊v⌋ + n) = Int.fract v - n by linarith only [hv]]
  · obtain ⟨m, n, le⟩ := triangle (u := 1 - Int.fract u) (v := 1 - Int.fract v)
      (by linarith only [Int.fract_lt_one u]) (by linarith only [Int.fract_lt_one v])
      (by linarith only [h])
    refine ⟨⌊u⌋ + 1 - m, ⌊v⌋ + 1 - n, le_of_eq_of_le ?_ le⟩
    push_cast
    rw [show u - (⌊u⌋ + 1 - m) = -(1 - Int.fract u - m) by linarith only [hu],
      show v - (⌊v⌋ + 1 - n) = -(1 - Int.fract v - n) by linarith only [hv]]
    ring

/-- Every point of space is within `3/4` of the layers, already of the nearest one. -/
theorem cover (σ : ℤ → ZMod 3) (z : Geo.E3) : ∃ b ∈ Geo.Bar σ, dist z b ≤ 3 / 4 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := by positivity
  have h2 : √(2 / 3) ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2' : (√(2 / 3) : ℝ) ≠ 0 := by positivity
  set k : ℤ := round (z 2 / √(2 / 3)) with hk
  set s : ℤ := ((σ k).val : ℤ) with hs
  have cast : (s : ZMod 3) = σ k := by
    rw [hs]
    push_cast
    exact ZMod.natCast_zmod_val _
  set v : ℝ := z 1 * 2 / √3 - s / 3 with hv
  set u : ℝ := z 0 - s / 2 - (v / 2) with hu
  obtain ⟨m, n, le⟩ := planar u v
  refine ⟨Geo.pos (3 * m + s, 3 * n + s, k), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · push_cast
    rw [cast, show (3 : ZMod 3) = 0 from rfl]
    ring
  · push_cast
    rw [cast, show (3 : ZMod 3) = 0 from rfl]
    ring
  have ex : z 0 - ((3 * m + s : ℝ) + (3 * n + s) / 2) / 3 = (u - m) + (v - n) / 2 := by
    rw [hu]
    ring
  have ey : z 1 - √3 / 6 * (3 * n + s) = √3 / 2 * (v - n) := by
    rw [hv]
    field_simp
    ring
  have ez : z 2 - √(2 / 3) * k = √(2 / 3) * (z 2 / √(2 / 3) - k) := by
    field_simp
  have height : (z 2 / √(2 / 3) - k) ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp (abs_sub_round (z 2 / √(2 / 3)))
    rw [← hk] at h
    nlinarith only [h.1, h.2]
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  have c₀ : (Geo.pos (3 * m + s, 3 * n + s, k)) 0 = ((3 * m + s : ℝ) + (3 * n + s) / 2) / 3 := by
    simp [Geo.pos]
  have c₁ : (Geo.pos (3 * m + s, 3 * n + s, k)) 1 = √3 / 6 * (3 * n + s) := by
    simp [Geo.pos]
  have c₂ : (Geo.pos (3 * m + s, 3 * n + s, k)) 2 = √(2 / 3) * k := by
    simp [Geo.pos]
  rw [c₀, c₁, c₂, ex, ey, ez, mul_pow, mul_pow, div_pow, h3, h2]
  nlinarith only [le, height]

end Filler

/-- Added sites are close to deficient sites. -/
theorem filler_near {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ (Λ Z : Set Point) (R : ℝ), 0 < R →
    Z ⊆ Λ → (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 1 ≤ dist x y) → ∀ z ∈ Z,
      (∃ σ g A f, Geo.IsChart Z z (R + 2) ε σ g A f) → ∀ w ∈ Λ, dist w z ≤ R → w ∈ Z := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  rintro Λ Z R - sub sep z - ⟨σ, g, A, f, chart⟩ w hw near
  obtain ⟨b, hb, hd⟩ := Filler.cover σ (g (w - z))
  have size : dist b 0 ≤ R + 2 := by
    have h₁ : dist (g (w - z)) 0 = dist w z := by
      rw [dist_zero_right, g.norm_map, dist_eq_norm]
    linarith only [dist_triangle_left b 0 (g (w - z)), h₁, near, hd]
  obtain ⟨a, ha, rfl⟩ := chart.onto ⟨hb, size⟩
  have ha' : a ∈ Z := (chart.dom ha).1
  have close : dist w a < 1 := by
    have h₁ : dist (g (w - z)) (g (a - z)) = dist w a := by
      rw [g.dist_map, dist_sub_right]
    linarith only [dist_triangle_right (g (w - z)) (g (a - z)) (f a), h₁, hd, chart.disp a ha]
  by_contra out
  have := sep w hw a (sub ha') fun e => out (e ▸ ha')
  linarith only [this, close]

end Crystal.Defect
