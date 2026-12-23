-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Balance
public import Crystal.Defs.Contacts
public import Crystal.Proofs.Dilation
import Mathlib

/-!
# Charts of the packed set and of the original set

A chart survives a small change of scale, the addition of far points, and translations.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Charted
open scoped Classical

/-- Points outside the ball of a chart can be added. -/
theorem enlarge {S T : Set Point} (sub : S ⊆ T) {x : Point} {r ε : ℝ}
    (near : ∀ y ∈ T, dist y x ≤ r → y ∈ S)
    (h : ∃ σ g A f, Geo.IsChart S x r ε σ g A f) : ∃ σ g A f, Geo.IsChart T x r ε σ g A f := by
  obtain ⟨σ, g, A, f, c⟩ := h
  exact ⟨σ, g, A, f, c.adj, fun a ha => ⟨sub (c.dom ha).1, (c.dom ha).2⟩,
    fun y hy => c.full ⟨near y hy.1 hy.2, hy.2⟩, c.cod, c.onto, c.inj, c.disp, c.root⟩

/-- A chart of the dilated set gives a chart of the set with a smaller radius and twice the
tolerance. -/
theorem contract {S : Set Point} {x : Point} {r ε η : ℝ} (hr : 0 ≤ r) (hε : ε ≤ 1 / 2)
    (hη : 0 < η) (small : η * (r + 1) ≤ ε / 2) (hx : x ∈ S)
    (h : ∃ σ g A f, Geo.IsChart (Dilate.cloud (1 + η) S) ((1 + η) • x) (r + 1) (ε / 2) σ g A f) :
    ∃ σ g A f, Geo.IsChart S x r ε σ g A f := by
  obtain ⟨σ, g, A, f, c⟩ := h
  have pos : 0 < 1 + η := by linarith only [hη]
  have inj : Function.Injective fun y : Point => (1 + η) • y := smul_right_injective Point pos.ne'
  have scaled (y : Point) : dist ((1 + η) • y) ((1 + η) • x) = (1 + η) * dist y x := by
    rw [dist_smul₀, Real.norm_of_nonneg pos.le]
  have off (y : Point) (hy : (1 + η) • y ∈ A) :
      |(1 + η) * dist y x - ‖f ((1 + η) • y)‖| ≤ ε / 2 := by
    have h := c.disp _ hy
    rw [dist_eq_norm] at h
    have e : ‖g ((1 + η) • y - (1 + η) • x)‖ = (1 + η) * dist y x := by
      rw [g.norm_map, ← dist_eq_norm, scaled]
    rw [← e]
    exact (abs_norm_sub_norm_le _ _).trans h
  refine ⟨σ, g, {y | y ∈ S ∧ (1 + η) • y ∈ A ∧ ‖f ((1 + η) • y)‖ ≤ r + 1 / 2},
    fun y => f ((1 + η) • y), c.adj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hA, hf⟩
    refine ⟨hy, ?_⟩
    have h := (abs_le.mp (off y hA)).2
    rw [Metric.mem_closedBall]
    nlinarith only [h, hf, hε, hη, mul_nonneg hη.le (dist_nonneg (x := y) (y := x))]
  · rintro y ⟨hy, hd⟩
    rw [Metric.mem_closedBall] at hd
    have h1 := mul_le_mul_of_nonneg_left hd hη.le
    have hA : (1 + η) • y ∈ A := by
      refine c.full ⟨⟨y, hy, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, scaled]
      linarith only [h1, hd, small, hε, hη]
    have h := (abs_le.mp (off y hA)).1
    exact ⟨hy, hA, by linarith only [h, h1, hd, small, hε, hη]⟩
  · rintro _ ⟨y, ⟨hy, hA, hf⟩, rfl⟩
    refine ⟨(c.cod ⟨_, hA, rfl⟩).1, ?_⟩
    rw [mem_closedBall_zero_iff]
    linarith only [hf]
  · rintro b ⟨hb, hd⟩
    rw [mem_closedBall_zero_iff] at hd
    obtain ⟨a, ha, rfl⟩ := c.onto ⟨hb, by
      rw [mem_closedBall_zero_iff]
      linarith only [hd]⟩
    obtain ⟨y, hy, rfl⟩ := (c.dom ha).1
    exact ⟨y, ⟨hy, ha, by linarith only [hd]⟩, rfl⟩
  · intro y hy z hz e
    exact inj (c.inj hy.2.1 hz.2.1 e)
  · rintro y ⟨hy, hA, hf⟩
    have h := (abs_le.mp (off y hA)).2
    have far : dist y x ≤ r + 1 := by
      nlinarith only [h, hf, hε, hη, mul_nonneg hη.le (dist_nonneg (x := y) (y := x))]
    have shift : dist (g (y - x)) (g ((1 + η) • y - (1 + η) • x)) = η * dist y x := by
      rw [g.dist_map, dist_eq_norm, ← smul_sub, dist_eq_norm, ← norm_neg,
        show -(y - x - (1 + η) • (y - x)) = η • (y - x) by rw [add_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg hη.le]
    have tri := dist_triangle (g (y - x)) (g ((1 + η) • y - (1 + η) • x)) (f ((1 + η) • y))
    have h1 := mul_le_mul_of_nonneg_left far hη.le
    have h2 := c.disp _ hA
    linarith only [tri, shift, h1, h2, small]
  · refine ⟨⟨hx, c.root.1, ?_⟩, c.root.2⟩
    rw [c.root.2, norm_zero]
    linarith only [hr]

/-- Charts can be translated by a period. -/
theorem shift (C : Charts) {S : Set Point} {v : Point} (hv : ∀ x, x + v ∈ S ↔ x ∈ S)
    {x : Point} {cubic : Bool} (h : chartAt C S x cubic) : chartAt C S (x + v) cubic := by
  obtain ⟨σ, f, U, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have down (y : Point) : y - v + v = y := sub_add_cancel y v
  have img : (fun y => φ (y - v)) '' {y | y - v ∈ U} = φ '' U := by
    ext b
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y + v, by simpa using hy, by simp⟩
  refine ⟨σ, (IsometryEquiv.subRight v).trans f, {y | y - v ∈ U}, fun y => φ (y - v), h1, h2, h3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change f (x + v - v) = 0
    rwa [add_sub_cancel_right]
  · change φ (x + v - v) = 0
    rwa [add_sub_cancel_right]
  · intro y hy
    rw [← down y]
    exact (hv _).mpr (h6 hy)
  · rintro y ⟨hy, hd⟩
    refine h7 ⟨?_, ?_⟩
    · rw [← hv, down]
      exact hy
    · rw [Metric.mem_closedBall, dist_eq_norm] at hd ⊢
      rwa [show y - v - x = y - (x + v) by abel]
  · intro y hy z hz e
    exact sub_left_inj.mp (h8 hy hz e)
  · rw [img]
    exact h9
  · rw [img]
    exact h10
  · intro y hy
    exact h11 _ hy

theorem shift_iff (C : Charts) {S : Set Point} {v : Point} (hv : ∀ x, x + v ∈ S ↔ x ∈ S)
    (x : Point) (cubic : Bool) : chartAt C S (x + v) cubic ↔ chartAt C S x cubic := by
  refine ⟨fun h => ?_, shift C hv⟩
  have := shift C (v := -v) (fun y => by
    rw [← hv (y + -v), neg_add_cancel_right]) h
  rwa [add_neg_cancel_right] at this

/-- The type of a site, chosen so that it depends only on the set. -/
def type (C : Charts) (S : Set Point) (x : Point) : Bool := decide (chartAt C S x true)

theorem type_spec {C : Charts} {S : Set Point} {x : Point} (h : ∃ cubic, chartAt C S x cubic) :
    chartAt C S x (type C S x) := by
  by_cases t : chartAt C S x true
  · rw [type, decide_eq_true t]
    exact t
  · obtain ⟨cubic, hc⟩ := h
    rw [type, decide_eq_false t]
    cases cubic
    · exact hc
    · exact absurd hc t

end Crystal.Defect.Charted
