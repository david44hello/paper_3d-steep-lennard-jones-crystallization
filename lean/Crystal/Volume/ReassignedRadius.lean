-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Shares
public import Crystal.Cells.OuterRadius
import Mathlib

/-!
# The outer radius of an ordinary cell on an accurate patch

A chart of the packing at a vertex gives a chart from the ideal layers to a rigid copy of the
packing. The rigidity of the cells at one site bounds the outer radius by the excess lengths.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The inverse of a chart, as a map from the ideal layers to a rigid copy of the packing. -/
theorem inverse_chart {Λ : Set Point} {i : Point} {r ε : ℝ} {σ : ℤ → ZMod 3}
    {g : Geo.E3 ≃ₗᵢ[ℝ] Geo.E3} {A : Set Geo.E3} {f : Geo.E3 → Geo.E3}
    (chart : Geo.IsChart Λ i r ε σ g A f) :
    ∃ φ : Point → Point, (∀ a ∈ A, φ (f a) = g (a - i)) ∧
      Cells.AChart ((fun a => g (a - i)) '' Λ) 0 r ε σ φ (f '' A) := by
  let φ : Point → Point := fun y => g (Function.invFunOn f A y - i)
  have value : ∀ a ∈ A, φ (f a) = g (a - i) := fun a ha =>
    congrArg (fun b => g (b - i)) (chart.inj.leftInvOn_invFunOn ha)
  refine ⟨φ, value, chart.adj, ?_, chart.cod, chart.onto, ?_, ?_⟩
  · exact (chart.cod ⟨i, chart.root.1, chart.root.2⟩).1
  · rintro _ ⟨a, ha, rfl⟩
    rw [value a ha]
    exact ⟨⟨a, (chart.dom ha).1, rfl⟩, chart.disp a ha⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, near⟩
    have mem : a ∈ A := by
      refine chart.full ⟨ha, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, g.norm_map, ← dist_eq_norm] at near
      exact near
    exact ⟨f a, ⟨a, mem, rfl⟩, value a mem⟩

/-- On an accurate patch the ordinary cell lies in a ball of radius close to `1/√2`. -/
theorem ordinary_radius : ∃ τ > 0, ∃ C > 0, ∀ r ε : ℝ, 2 ≤ r → ε ≤ τ → ∀ Λ,
    Packing (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε → ∀ x ∈ ordinary Λ i,
      dist x i ≤ 1 / Real.sqrt 2 + C * excess Λ i r := by
  obtain ⟨τ, hτ, C, hC, bound⟩ := Cells.vor_subset_of_chart
  refine ⟨min τ (1 / 100), lt_min hτ (by norm_num), C, hC, ?_⟩
  intro r ε hr hε Λ pack i hi acc x hx
  have hε' : ε ≤ 1 / 100 := hε.trans (min_le_right _ _)
  obtain ⟨σ, g, A, f, chart⟩ := acc
  obtain ⟨φ, value, chart'⟩ := inverse_chart chart
  have center : φ 0 = 0 := by
    have := value i chart.root.1
    rwa [chart.root.2, sub_self, map_zero] at this
  have root : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have lift : ∀ K ∈ Cells.cells (Geo.Bar σ), 0 ∈ K → ∀ y ∈ K, ∃ a ∈ A, f a = y ∧ dist a i ≤ r := by
    intro K hK h0 y hy
    have small : dist y 0 ≤ Real.sqrt 2 := Cells.dist_le_of_mem_cell hK.2 hy h0
    obtain ⟨a, ha, rfl⟩ := chart.onto ⟨hK.1 hy,
      Metric.mem_closedBall.mpr (small.trans (root.trans (by linarith only [hr])))⟩
    refine ⟨a, ha, rfl, ?_⟩
    have tri := dist_triangle (g (a - i)) (f a) 0
    rw [dist_zero_right (g (a - i)), g.norm_map, ← dist_eq_norm] at tri
    linarith only [tri, small, root, chart.disp a ha, hε', hr]
  have edges : ∀ K ∈ Cells.cells (Geo.Bar σ), 0 ∈ K → ∀ y ∈ K, ∀ z ∈ K, dist y z = 1 →
      |dist (φ y) (φ z) - 1| ≤ excess Λ i r := by
    intro K hK h0 y hy z hz one
    obtain ⟨a, ha, rfl, -⟩ := lift K hK h0 y hy
    obtain ⟨b, hb, rfl, near⟩ := lift K hK h0 z hz
    have ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at one
      exact zero_ne_one one
    have length : dist (φ (f a)) (φ (f b)) = dist a b := by
      rw [value a ha, value b hb, g.dist_map, dist_sub_right]
    have close := (abs_le.mp (chart_dist chart ha hb)).2
    have low := packing_half pack (chart.dom ha).1 (chart.dom hb).1 ne
    have high := contact_le_excess pack (chart.dom hb).1 (chart.dom ha).1 near ne
      (by linarith only [close, one, hε'])
    rw [length, abs_of_nonneg (sub_nonneg.mpr low)]
    exact high
  have cell := bound chart' hr (hε.trans (min_le_left _ _)) _ (excess_nonneg pack i r) edges
  rw [center] at cell
  have mem : g (x - i) ∈ Cells.Vor ((fun a => g (a - i)) '' Λ) 0 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [dist_zero_right, g.norm_map, ← dist_eq_norm, g.dist_map, dist_sub_right]
    exact hx a ha
  have final := cell mem
  rwa [Metric.mem_closedBall, dist_zero_right, g.norm_map, ← dist_eq_norm] at final

end Crystal.Volume
