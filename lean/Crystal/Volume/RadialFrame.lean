-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialSigns
public import Crystal.Volume.Shares
import Mathlib

/-!
# The near vertices of an accurate patch

In an accurate patch of the packing with doubled lengths, the vertices at distance at most `√8`
from the center correspond to the first two shells of the ideal star. All distances and all signs
of determinants that are used later agree with those of the ideal star.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical

/-- The vertices of the packing `M` near `v`, labelled by the first two shells of an ideal star. -/
structure Frame (M : Set Point) (v : Point) (τ : ℝ) (e e' : ℤ) (y : Geo.Z3 → Point) : Prop where
  up : e ∈ ({1, -1} : Finset ℤ)
  dn : e' ∈ ({1, -1} : Finset ℤ)
  center : v ∈ M
  mem : ∀ a ∈ shell e e', y a ∈ M ∧ y a ≠ v
  inj : Set.InjOn y (shell e e')
  cover : ∀ x ∈ M, x ≠ v → dist x v ≤ Real.sqrt 8 → ∃ a ∈ shell e e', y a = x
  star : ∀ a ∈ Geo.Star e e', dist (y a) v ≤ 2 + τ
  far : ∀ a ∈ Geo.Far e e', 2 * t₀ < dist (y a) v
  near : ∀ a ∈ Geo.Star e e', ∀ b ∈ Geo.Star e e', Geo.N (a - b) = 9 →
    dist (y a) (y b) ≤ 2 + τ
  apart : ∀ a ∈ Geo.Star e e', ∀ b ∈ Geo.Star e e', a ≠ b → Geo.N (a - b) ≠ 9 →
    2 * t₀ < dist (y a) (y b)
  signs : ∃ g : Point ≃ₗᵢ[ℝ] Point, ∀ a ∈ shell e e', ∀ b ∈ shell e e', ∀ c ∈ shell e e',
    idet a b c ≠ 0 → 0 < (idet a b c : ℝ) * det (g (y a - v)) (g (y b - v)) (g (y c - v))

theorem root_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- The sites of the first two shells have norms 1 and `√2`. -/
theorem norm_of_shell {a : Geo.Z3} :
    (Geo.N a = 9 → ‖Geo.pos a‖ = 1) ∧ (Geo.N a = 18 → ‖Geo.pos a‖ = Real.sqrt 2) := by
  refine ⟨fun h => Geo.norm_pos_eq_one.mpr h, fun h => ?_⟩
  rw [Geo.norm_pos_eq, h]
  norm_num

/-- The labels of the vertices of an accurate patch. -/
theorem frame_exists {τ : ℝ} (hτ : 0 < τ) : ∃ ε > 0, ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
    accurate Λ i 2 ε → ∃ e e' y, Frame (double Λ) ((2 : ℝ) • i) τ e e' y := by
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (τ / 4) (1 / 100) :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_min (by positivity) (by norm_num)))
  obtain ⟨ε, ⟨stable, tiny⟩, hε⟩ :=
    ((shell_stable.and small).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have tiny₁ := (lt_min_iff.mp tiny).1
  have tiny₂ := (lt_min_iff.mp tiny).2
  refine ⟨ε, hε, fun Λ sat i hi ⟨σ, g, A, f, chart⟩ => ?_⟩
  obtain ⟨low, high⟩ := root_two_bounds
  have origin : (0 : Geo.Z3) ∈ Geo.Site σ := by
    have : f i ∈ Geo.Bar σ := (chart.cod ⟨i, chart.root.1, rfl⟩).1
    rwa [chart.root.2, ← Geo.pos_zero, Geo.mem_bar] at this
  set e := Geo.up σ 0 with he
  set e' := Geo.dn σ 0 with he'
  have hu : e ∈ ({1, -1} : Finset ℤ) := Geo.up_mem σ 0
  have hd : e' ∈ ({1, -1} : Finset ℤ) := Geo.dn_mem σ 0
  have star (a : Geo.Z3) (ha : a ∈ Geo.Star e e') : a ∈ Geo.Site σ ∧ Geo.N a = 9 := by
    have : a ∈ {Δ | 0 + Δ ∈ Geo.Site σ ∧ Geo.N Δ = 9} := by
      rw [Geo.contacts chart.adj origin]
      exact ha
    rwa [Set.mem_ofPred_eq, zero_add] at this
  have far (a : Geo.Z3) (ha : a ∈ Geo.Far e e') : a ∈ Geo.Site σ ∧ Geo.N a = 18 := by
    have : a ∈ {Δ | 0 + Δ ∈ Geo.Site σ ∧ Geo.N Δ = 18} := by
      rw [Geo.seconds chart.adj origin]
      exact ha
    rwa [Set.mem_ofPred_eq, zero_add] at this
  have label (a : Geo.Z3) (ha : a ∈ shell e e') : ∃ x ∈ A, f x = Geo.pos a := by
    have : a ∈ Geo.Site σ ∧ ‖Geo.pos a‖ ≤ 2 := by
      rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨site, n⟩ := star a h
        exact ⟨site, by rw [norm_of_shell.1 n]; norm_num⟩
      · obtain ⟨site, n⟩ := far a h
        exact ⟨site, by rw [norm_of_shell.2 n]; linarith only [high]⟩
    exact chart.onto ⟨Geo.mem_bar.mpr this.1, mem_closedBall_zero_iff.mpr this.2⟩
  choose! z hzA hz using label
  have double_dist (x x' : Point) : dist ((2 : ℝ) • x) ((2 : ℝ) • x') = 2 * dist x x' := by
    rw [dist_smul₀, Real.norm_ofNat]
  have halves := smul_right_injective Point (two_ne_zero' ℝ)
  -- distances in the packing and in the layers
  have toCenter {a : Geo.Z3} (ha : a ∈ shell e e') : |dist (z a) i - ‖Geo.pos a‖| ≤ 2 * ε := by
    have := chart_dist chart (hzA a ha) chart.root.1
    rwa [hz a ha, chart.root.2, dist_zero_right] at this
  have between {a b : Geo.Z3} (ha : a ∈ shell e e') (hb : b ∈ shell e e') :
      |dist (z a) (z b) - ‖Geo.pos (a - b)‖| ≤ 2 * ε := by
    have := chart_dist chart (hzA a ha) (hzA b hb)
    rwa [hz a ha, hz b hb, dist_eq_norm (Geo.pos a), ← Geo.pos_sub] at this
  have inStar {a : Geo.Z3} (ha : a ∈ Geo.Star e e') : a ∈ shell e e' := Finset.mem_union_left _ ha
  have inFar {a : Geo.Z3} (ha : a ∈ Geo.Far e e') : a ∈ shell e e' := Finset.mem_union_right _ ha
  have injective : Set.InjOn z (shell e e') := by
    intro a ha b hb eq
    apply Geo.pos_inj
    rw [← hz a ha, ← hz b hb, eq]
  refine ⟨e, e', fun a => (2 : ℝ) • z a, hu, hd, ⟨i, hi, rfl⟩, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ⟨g, ?_⟩⟩
  · refine ⟨⟨z a, (chart.dom (hzA a ha)).1, rfl⟩, fun eq => ?_⟩
    have close := (abs_le.mp (toCenter ha)).1
    rw [halves eq, dist_self] at close
    have big : 1 ≤ ‖Geo.pos a‖ := by
      rcases Finset.mem_union.mp ha with h | h
      · exact (norm_of_shell.1 (star a h).2).ge
      · rw [norm_of_shell.2 (far a h).2]
        linarith only [low]
    linarith only [close, big, tiny₂]
  · intro a ha b hb eq
    exact injective ha hb (halves eq)
  · rintro _ ⟨x, hx, rfl⟩ ne d
    have ne' : x ≠ i := fun h => ne (by rw [h])
    have root : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    change dist ((2 : ℝ) • x) ((2 : ℝ) • i) ≤ _ at d
    rw [double_dist, root] at d
    have hxA : x ∈ A := chart.full ⟨hx, Metric.mem_closedBall.mpr (by linarith only [d, high])⟩
    obtain ⟨a, ha, eq⟩ := (chart.cod ⟨x, hxA, rfl⟩).1
    have close := chart_dist chart hxA chart.root.1
    rw [← eq, chart.root.2, dist_zero_right] at close
    have short : ‖Geo.pos a‖ < 3 / 2 := by
      linarith only [(abs_le.mp close).1, d, high, tiny₂]
    have value := Geo.norm_pos a
    have bound : (Geo.N a : ℝ) < 24 := by
      nlinarith only [value, short, norm_nonneg (Geo.pos a)]
    have bound' : Geo.N a < 24 := by exact_mod_cast bound
    have mem : a ∈ shell e e' := by
      rcases Geo.shells (Δ := a) chart.adj origin (by rwa [zero_add]) with h | h | h | h | h
      · refine absurd (chart.inj hxA chart.root.1 ?_) ne'
        rw [← eq, h.2, Geo.pos_zero, chart.root.2]
      · exact inStar h.2
      · exact inFar h.2
      · omega
      · omega
    refine ⟨a, mem, ?_⟩
    have : z a = x := chart.inj (hzA a mem) hxA (by rw [hz a mem, eq])
    simp only [this]
  · intro a ha
    have close := (abs_le.mp (toCenter (inStar ha))).2
    rw [norm_of_shell.1 (star a ha).2] at close
    rw [double_dist]
    linarith only [close, tiny₁]
  · intro a ha
    have close := (abs_le.mp (toCenter (inFar ha))).1
    rw [norm_of_shell.2 (far a ha).2] at close
    rw [double_dist]
    unfold t₀
    linarith only [close, tiny₂, low]
  · intro a ha b hb n
    have close := (abs_le.mp (between (inStar ha) (inStar hb))).2
    rw [norm_of_shell.1 n] at close
    rw [double_dist]
    linarith only [close, tiny₁]
  · intro a ha b hb ne n
    have close := (abs_le.mp (between (inStar ha) (inStar hb))).1
    have far' : Real.sqrt 2 ≤ ‖Geo.pos (a - b)‖ := by
      rw [Geo.norm_pos_eq]
      refine Real.sqrt_le_sqrt ?_
      have : 18 ≤ Geo.N (a - b) := by
        by_contra not
        have := site_values chart.adj (star a ha).1 (star b hb).1 ne (by omega)
        omega
      have : (18 : ℝ) ≤ Geo.N (a - b) := by exact_mod_cast this
      linarith only [this]
    rw [double_dist]
    unfold t₀
    linarith only [close, tiny₂, low, far']
  · intro a ha b hb c hc ne
    have moved {a : Geo.Z3} (ha : a ∈ shell e e') : dist (g (z a - i)) (Geo.pos a) ≤ ε := by
      rw [← hz a ha]
      exact chart.disp _ (hzA a ha)
    have main := stable e hu e' hd a ha b hb c hc _ _ _ (moved ha) (moved hb) (moved hc) ne
    have scale (x : Point) : g ((2 : ℝ) • x - (2 : ℝ) • i) = (2 : ℝ) • g (x - i) := by
      rw [← smul_sub, map_smul]
    simp only [scale]
    have eight (x x' x'' : Point) :
        det ((2 : ℝ) • x) ((2 : ℝ) • x') ((2 : ℝ) • x'') = 8 * det x x' x'' := by
      simp only [det, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [eight]
    linarith only [main]

end Crystal.Volume
