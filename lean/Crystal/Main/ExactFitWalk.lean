-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Cover

/-!
# Patches without strain

If every point of a set near `x` is the centre of a chart without strain, one rigid motion maps
the pure crystal onto the set in a ball around `x`.
-/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Main
open Crystal.Branch
open Crystal.Paths hiding mem_star star

variable {q : Cr} {z : ℝ × ℝ} {τ CS R : ℝ} {X : Set E3} {x : E3}

/-- Without strain the aligned isometry does not change along a path of charts. -/
theorem still {g₀ g : E3 ≃ᵢ E3} {n : ℕ} {j k : Ix} {ψ : Ix → E3}
    (h : Inv q z X τ 0 CS g₀ n j ψ g) (hk : dsq3 q j k ≤ 6) : ψ k = g₀ (pt q z k) := by
  have h1 := h.al k hk
  have h2 := h.tele (pt q z k)
  simp only [mul_zero, zero_mul] at h1 h2
  exact (dist_le_zero.mp h1).trans (dist_le_zero.mp h2)

/-- Every label near the first one is reached by charts whose centres stay near `x`. -/
theorem reached (hc : Ctx q z τ CS) (hs : Step q z) (hR : 0 ≤ R)
    (hG : ∀ y ∈ X, dist y x ≤ R + 2 → GoodAt q z X τ 0 y) {φ₀ : Ix → E3} {g₀ : E3 ≃ᵢ E3}
    (h0 : Inv q z X τ 0 CS g₀ 0 0 φ₀ g₀) (hx : φ₀ 0 = x) (N : ℕ) :
    ∀ j, dist (pt q z 0) (pt q z j) < 1 + N/10 → dist (pt q z 0) (pt q z j) ≤ R + 2 →
      ∃ n ψ g, Inv q z X τ 0 CS g₀ n j ψ g := by
  have move : ∀ {n k ψ g j}, Inv q z X τ 0 CS g₀ n k ψ g → j ∈ Paths.star q k →
      dist (pt q z 0) (pt q z j) ≤ R + 2 → ∃ n ψ g, Inv q z X τ 0 CS g₀ n j ψ g := by
    intro n k ψ g j h hj hd
    have hj' := Paths.mem_star.mp hj
    obtain ⟨ψ', g', h', -⟩ := one_step hc le_rfl h hj
      (hG _ (h.chart.mem j (hj'.trans (by norm_num))) (by
        rw [still h (hj'.trans (by norm_num)), ← hx, ← h0.ctr, g₀.dist_eq, dist_comm]
        exact hd))
    exact ⟨_, ψ', g', h'⟩
  have base : ∀ j, dist (pt q z 0) (pt q z j) < 1 → ∃ n ψ g, Inv q z X τ 0 CS g₀ n j ψ g :=
    fun j hj => move h0 (Paths.mem_star.mpr (star_of_dist_lt hc.adm (by linarith))) (by linarith)
  induction N with
  | zero => exact fun j hj _ => base j (by simpa using hj)
  | succ N ih =>
    intro j hj hd
    rcases lt_or_ge (dist (pt q z 0) (pt q z j)) 1 with h1 | h1
    · exact base j h1
    · obtain ⟨k, hk, hkd⟩ := hs j (pt q z 0) h1
      push_cast at hj
      obtain ⟨n, ψ, g, h⟩ := ih k (by linarith) (by linarith)
      exact move h (mem_star_comm.mp hk) hd

/-- A set all of whose points near `x` are centres of charts without strain is, on a ball around
`x`, a rigid copy of the pure crystal. -/
theorem exact_patch (hc : Ctx q z τ CS) (hs : Step q z) (hR : 0 ≤ R) (hx : x ∈ X)
    (hG : ∀ y ∈ X, dist y x ≤ R + 2 → GoodAt q z X τ 0 y) :
    ∃ g₀ : E3 ≃ᵢ E3, ∀ y, dist y x ≤ R → (y ∈ g₀ '' range (pt q z) ↔ y ∈ X) := by
  obtain ⟨φ₀, hφ, e₀⟩ := hG x hx (by rw [dist_self]; linarith)
  obtain ⟨g₀, h0⟩ := inv_start hc le_rfl hφ
  have all : ∀ j, dist (pt q z 0) (pt q z j) ≤ R + 2 → ∃ n ψ g, Inv q z X τ 0 CS g₀ n j ψ g := by
    intro j hj
    obtain ⟨N, hN⟩ := exists_nat_gt (10 * dist (pt q z 0) (pt q z j))
    exact reached hc hs hR hG h0 e₀ N j (by linarith) hj
  have centre : g₀ (pt q z 0) = x := h0.ctr.trans e₀
  refine ⟨g₀, fun y hy => ⟨?_, fun hyX => ?_⟩⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [← centre, g₀.dist_eq, dist_comm] at hy
    obtain ⟨n, ψ, g, h⟩ := all k (by linarith)
    rw [← still h (by simp : dsq3 q k k ≤ 6)]
    exact h.chart.mem k (by simp)
  · obtain ⟨N, hN⟩ := exists_nat_gt (10 * dist (g₀.symm y) (pt q z 0))
    obtain ⟨l, -, hl⟩ := greedy (n := N) hs (i := 0) (p := g₀.symm y) (by linarith)
    have hy' : dist (g₀.symm y) (pt q z 0) ≤ R := by
      rw [← g₀.dist_eq, g₀.apply_symm_apply, centre]; exact hy
    obtain ⟨n, ψ, g, h⟩ := all l (by
      linarith [dist_triangle_left (pt q z 0) (pt q z l) (g₀.symm y)])
    obtain ⟨k, hk, rfl⟩ := h.chart.onto y hyX (by
      rw [still h (by simp : dsq3 q l l ≤ 6), ← g₀.apply_symm_apply y, g₀.dist_eq]
      linarith)
    exact ⟨_, ⟨k, rfl⟩, (still h ((Paths.mem_star.mp hk).trans (by norm_num))).symm⟩

end Crystal.Main
