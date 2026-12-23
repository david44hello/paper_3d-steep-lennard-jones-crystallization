-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Shares
public import Crystal.Geo.Coordinates
import Mathlib

/-!
# Charts at nearby sites

A chart of a packing at one site gives charts of smaller radius at all sites near by. The layers
seen from one of their sites are the layers of a shifted word.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales

/-- The word of the layers as seen from layer `k`. -/
def shiftWord (σ : ℤ → ZMod 3) (k : ℤ) : ℤ → ZMod 3 := fun j => σ (j + k) - σ k

theorem shiftWord_adj {σ : ℤ → ZMod 3} (adj : Geo.Adj σ) (k : ℤ) : Geo.Adj (shiftWord σ k) := by
  intro j eq
  refine adj (j + k) ?_
  have eq' : σ (j + k) = σ (j + 1 + k) := sub_left_injective eq
  rw [eq', add_right_comm]

theorem site_shift {σ : ℤ → ZMod 3} {H P : Geo.Z3} (hH : H ∈ Geo.Site σ) :
    P ∈ Geo.Site (shiftWord σ H.2.2) ↔ P + H ∈ Geo.Site σ := by
  have first : (H.1 : ZMod 3) = σ H.2.2 := hH.1
  have second : (H.2.1 : ZMod 3) = σ H.2.2 := hH.2
  change ((P.1 : ZMod 3) = σ (P.2.2 + H.2.2) - σ H.2.2 ∧
      (P.2.1 : ZMod 3) = σ (P.2.2 + H.2.2) - σ H.2.2) ↔
    (((P.1 + H.1 : ℤ) : ZMod 3) = σ (P.2.2 + H.2.2) ∧
      ((P.2.1 + H.2.1 : ℤ) : ZMod 3) = σ (P.2.2 + H.2.2))
  rw [Int.cast_add, Int.cast_add, first, second, eq_sub_iff_add_eq, eq_sub_iff_add_eq]

/-- The layers moved by one of their sites to the origin are again layers. -/
theorem bar_shift {σ : ℤ → ZMod 3} (adj : Geo.Adj σ) {b : Point} (hb : b ∈ Geo.Bar σ) :
    ∃ σ', Geo.Adj σ' ∧ ∀ x, x ∈ Geo.Bar σ' ↔ x + b ∈ Geo.Bar σ := by
  obtain ⟨H, hH, rfl⟩ := hb
  refine ⟨shiftWord σ H.2.2, shiftWord_adj adj _, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P + H, (site_shift hH).mp hP, Geo.pos_add P H⟩
  · rintro ⟨P, hP, eq⟩
    refine ⟨P - H, (site_shift hH).mpr (by rwa [sub_add_cancel]), ?_⟩
    rw [Geo.pos_sub, eq, add_sub_cancel_right]

/-- A chart at `i` gives a chart at a nearby site `h`. The radius decreases by the distance and
the tolerance doubles. -/
theorem recenter {Λ : Set Point} {i h : Point} {r₁ ε₁ R r ε : ℝ} (acc : accurate Λ i r₁ ε₁)
    (hh : h ∈ Λ) (near : dist h i ≤ R) (hr : -1 ≤ r) (radius : R + r + 2 ≤ r₁)
    (small : 2 * ε₁ ≤ 1) (tol : 2 * ε₁ ≤ ε) : accurate Λ h r ε := by
  obtain ⟨σ, g, A, f, chart⟩ := acc
  have hA : h ∈ A := chart.full ⟨hh, Metric.mem_closedBall.mpr (by linarith only [near, hr, radius])⟩
  obtain ⟨σ', adj', shift⟩ := bar_shift chart.adj (chart.cod ⟨h, hA, rfl⟩).1
  have close {a : Point} (ha : a ∈ A) : |dist a h - dist (f a) (f h)| ≤ 2 * ε₁ :=
    chart_dist chart ha hA
  have base : ‖f h‖ ≤ R + 1 / 2 := by
    have moved := chart.disp h hA
    have size : ‖g (h - i)‖ = dist h i := by rw [g.norm_map, dist_eq_norm]
    have triangle := dist_triangle_left (f h) 0 (g (h - i))
    rw [dist_zero_right, dist_zero_right, size] at triangle
    linarith only [moved, triangle, near, small]
  refine ⟨σ', g, {a | a ∈ A ∧ dist a h ≤ r + 1 ∧ dist (f a) (f h) ≤ r + 1}, fun a => f a - f h,
    adj', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha => ⟨(chart.dom ha.1).1, ha.2.1⟩
  · rintro a ⟨haΛ, hah⟩
    have hah' : dist a h ≤ r := hah
    have ha : a ∈ A := by
      refine chart.full ⟨haΛ, Metric.mem_closedBall.mpr ?_⟩
      linarith only [dist_triangle a h i, hah', near, radius]
    have bound := abs_le.mp (close ha)
    exact ⟨ha, by linarith only [hah'], by linarith only [bound.1, hah', small]⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(shift _).mpr ?_, ?_⟩
    · rw [sub_add_cancel]
      exact (chart.cod ⟨a, ha.1, rfl⟩).1
    · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact ha.2.2
  · rintro y ⟨hy, size⟩
    rw [mem_closedBall_zero_iff] at size
    have inside : y + f h ∈ Geo.Bar σ ∩ Metric.closedBall 0 r₁ := by
      refine ⟨(shift y).mp hy, mem_closedBall_zero_iff.mpr ?_⟩
      linarith only [norm_add_le y (f h), size, base, radius]
    obtain ⟨a, ha, eq⟩ := chart.onto inside
    have same : f a - f h = y := by rw [eq, add_sub_cancel_right]
    have length : dist (f a) (f h) ≤ r := by rwa [dist_eq_norm, same]
    have bound := abs_le.mp (close ha)
    exact ⟨a, ⟨ha, by linarith only [bound.2, length, small], by linarith only [length]⟩, same⟩
  · exact fun a ha b hb eq => chart.inj ha.1 hb.1 (sub_left_injective eq)
  · intro a ha
    have split : g (a - h) = g (a - i) - g (h - i) := by
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [split]
    have := dist_sub_sub_le (g (a - i)) (g (h - i)) (f a) (f h)
    linarith only [this, chart.disp a ha.1, chart.disp h hA, tol]
  · have zero : 0 ≤ r + 1 := by linarith only [hr]
    exact ⟨⟨hA, by rwa [dist_self], by rwa [dist_self]⟩, sub_self _⟩

end Crystal.Volume
