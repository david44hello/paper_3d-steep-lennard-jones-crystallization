-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Regular.DistanceTable

/-! A chart restricts to a smaller radius and holds with a larger tolerance. -/

@[expose] public section
noncomputable section
open Real Metric Set
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-- A chart of radius `r` and tolerance `ε` is a chart of each smaller radius and each larger
tolerance. -/
theorem chart_mono {Z : Set E3} {x : E3} {r r' ε ε' : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}
    (h : Chart Z x r ε a φ) (h0 : 0 ≤ r') (hr : r' ≤ r) (hε : ε ≤ ε') (h2 : ε ≤ 1/2) :
    Chart Z x r' ε' a φ := by
  have hsub : ∀ i, (q3 a 0 i : ℝ) ≤ 3*r'^2 → (q3 a 0 i : ℝ) ≤ 3*r^2 := fun i hi => by nlinarith
  obtain ⟨g, hg⟩ := h.near
  refine ⟨h.word, h.base, fun i hi => h.mem i (hsub i hi),
    h.inj.mono fun i hi => hsub i hi, fun y hy hd => ?_, g, fun i hi => (hg i (hsub i hi)).trans hε⟩
  obtain ⟨i, hi, rfl⟩ := h.surj y hy (by linarith)
  refine ⟨i, ?_, rfl⟩
  have h00 : (q3 a 0 0 : ℝ) ≤ 3*r^2 := by
    have : q3 a 0 0 = 0 := by simp [q3, p3]
    rw [this]; push_cast; positivity
  have d1 := hg i hi
  have d2 := hg 0 h00
  have d3 := dist_triangle4 (bar a (1,1) i) (g (φ i)) (g (φ 0)) (bar a (1,1) 0)
  rw [g.dist_eq, h.base] at d3
  rw [h.base] at d2
  have d4 : dist (bar a (1,1) 0) (bar a (1,1) i) ≤ r' := by
    rw [dist_comm]
    rw [dist_comm (bar a (1,1) i) (g (φ i))] at d3
    linarith
  have d5 := bar_dist_sq_one a 0 i
  have d6 := pow_le_pow_left₀ dist_nonneg d4 2
  linarith

/-- A configuration with charts of radius `r` and tolerance `ε` has charts of each smaller radius
and each larger tolerance. -/
theorem cfg_mono {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {r r' ε ε' : ℝ}
    (h : Cfg Λ Z G D r ε) (h0 : 0 ≤ r') (hr : r' ≤ r) (hε : ε ≤ ε') (h2 : ε ≤ 1/2) :
    Cfg Λ Z G D r' ε' := by
  refine ⟨h.sep, h.rep, h.sub, h.inv, fun x hx => ?_⟩
  obtain ⟨a, φ, hc⟩ := h.cha x hx
  exact ⟨a, φ, chart_mono hc h0 hr hε h2⟩

end Crystal.Patch
