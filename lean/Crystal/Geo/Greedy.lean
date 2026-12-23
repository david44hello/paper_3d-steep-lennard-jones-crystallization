-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! Greedy paths in the contact graph of a point set. -/

@[expose] public section
noncomputable section
namespace Crystal.Geo
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Distinct points of `X` are joined when their distance is at most `1.02`. -/
def contactG (X : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ X ∧ y ∈ X ∧ dist x y ≤ 1.02

/-- Within distance `d` of `y`, every other point of `X` has a neighbour with a large projection
toward `y`, and points closer than `1.1` to `y` are at distance at most `1.02`. -/
structure Greedy (X : Set V) (y : V) (d : ℝ) : Prop where
  step : ∀ x ∈ X, x ≠ y → dist x y ≤ d →
    ∃ x' ∈ X, dist x' x ≤ 1.02 ∧ 0.65 * dist y x ≤ ⟪x' - x, y - x⟫_ℝ
  edge : ∀ x ∈ X, dist x y ≤ d → dist x y < 1.1 → dist x y ≤ 1.02

omit [InnerProductSpace ℝ V] in
/-- Adjacency in the contact graph, written out. -/
theorem contactG_adj {X : Set V} {x y : V} :
    (contactG X).Adj x y ↔ x ≠ y ∧ x ∈ X ∧ y ∈ X ∧ dist x y ≤ 1.02 := by
  rw [contactG, SimpleGraph.fromRel_adj, dist_comm y x]
  tauto

/-- One greedy step from distance at least `1.1` shortens the distance by at least `0.1`. -/
theorem greedy_step {x x' y : V} (hd : 1.1 ≤ dist x y) (h1 : dist x' x ≤ 1.02)
    (h2 : 0.65 * dist y x ≤ ⟪x' - x, y - x⟫_ℝ) : dist x' y ≤ dist x y - 0.1 := by
  have hsq : dist x' y ^ 2 = dist x' x ^ 2 - 2 * ⟪x' - x, y - x⟫_ℝ + dist x y ^ 2 := by
    rw [dist_eq_norm x' y, dist_eq_norm x' x, dist_comm x y, dist_eq_norm y x,
      ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  rw [dist_comm y x] at h2
  have h3 : dist x' x ^ 2 ≤ 1.02 ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [hsq]
  nlinarith

/-- A greedy path has at most `10 |x - y| + 1` steps, and all its sites lie in `X`, no farther
from the destination than the start. -/
theorem greedy_sharp {X : Set V} {y : V} {d : ℝ} (hy : y ∈ X) (h : Greedy X y d) {x : V}
    (hx : x ∈ X) (hd : dist x y ≤ d) : ∃ p : (contactG X).Walk x y,
      (p.length : ℝ) ≤ 10 * dist x y + 1 ∧ ∀ z ∈ p.support, z ∈ X ∧ dist z y ≤ dist x y := by
  obtain ⟨n, hn⟩ := exists_nat_ge (10 * dist x y)
  induction n generalizing x with
  | zero =>
    have h0 : dist x y = 0 := le_antisymm (by simp at hn; linarith) dist_nonneg
    obtain rfl := dist_eq_zero.mp h0
    exact ⟨.nil, by simp, by simp [hx]⟩
  | succ n ih =>
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨.nil, by simp, by simp [hx]⟩
    rcases lt_or_ge (dist x y) 1.1 with hlt | hge
    · have hadj : (contactG X).Adj x y := contactG_adj.mpr ⟨hne, hx, hy, h.edge x hx hd hlt⟩
      refine ⟨.cons hadj .nil, ?_, ?_⟩
      · have : 0 ≤ dist x y := dist_nonneg
        simp
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨hx, le_rfl⟩
        · exact ⟨hy, by simp⟩
    · obtain ⟨x', hx', h1, h2⟩ := h.step x hx hne hd
      have hcl := greedy_step hge h1 h2
      obtain ⟨p, hp, hs⟩ := ih hx' (by linarith) (by push_cast at hn; linarith)
      have hne' : x ≠ x' := by
        rintro rfl
        linarith
      have hadj : (contactG X).Adj x x' :=
        contactG_adj.mpr ⟨hne', hx, hx', by rwa [dist_comm]⟩
      refine ⟨.cons hadj p, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_cons]
        push_cast
        linarith
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hx, le_rfl⟩
        · exact ⟨(hs z hz).1, by linarith [(hs z hz).2]⟩

/-- Under the greedy hypotheses every point of `X` within `d` of `y` is joined to `y` by a path of
at most `10 (1 + |x - y|)` steps inside the ball of radius `|x - y|` about `y`. -/
theorem greedy {X : Set V} {y : V} {d : ℝ} (hy : y ∈ X) (h : Greedy X y d) {x : V}
    (hx : x ∈ X) (hd : dist x y ≤ d) : ∃ p : (contactG X).Walk x y,
      (p.length : ℝ) ≤ 10 * (1 + dist x y) ∧ ∀ z ∈ p.support, dist z y ≤ dist x y := by
  obtain ⟨p, hp, hs⟩ := greedy_sharp hy h hx hd
  exact ⟨p, by linarith, fun z hz => (hs z hz).2⟩

end Crystal.Geo
