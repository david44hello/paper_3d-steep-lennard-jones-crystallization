-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Labelling

/-! Metric balls lie in graph balls, in the crystal and in a labelled point set. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS E : ℝ} {X : Set E3} {g₀ : E3 ≃ᵢ E3} {n m : ℕ}
  {i k i₀ : Ix} {φ₀ Ψ : Ix → E3} {p y : E3}

/-- A target at distance less than `1 + n / 10` from a label is at distance less than `1` from a
label that is reached in `n` steps. -/
theorem greedy (hs : Step q z) (h : dist p (pt q z i) < 1 + n / 10) :
    ∃ l ∈ B q i n, dist p (pt q z l) < 1 := by
  induction n generalizing i with
  | zero => exact ⟨i, self_mem_B q i 0, by simpa using h⟩
  | succ n ih =>
    rcases lt_or_ge (dist p (pt q z i)) 1 with h1 | h1
    · exact ⟨i, self_mem_B q i _, h1⟩
    · obtain ⟨j, hj, hd⟩ := hs i p h1
      push_cast at h
      obtain ⟨l, hl, hl1⟩ := ih (i := j) (by linarith)
      refine ⟨l, ?_, hl1⟩
      rw [add_comm]
      exact B_subset (mem_B_one.mpr hj) n hl

/-- Labels at distance less than `1 + n / 10` are joined by a path of `n + 1` contacts. -/
theorem cover_ref (hz : Adz q (1 / 1000) z) (hs : Step q z)
    (h : dist (pt q z i) (pt q z k) < 1 + n / 10) : k ∈ B q i (n + 1) := by
  rw [dist_comm] at h
  obtain ⟨l, hl, hd⟩ := greedy hs h
  rw [dist_comm] at hd
  exact mem_B_succ.mpr ⟨l, hl, mem_star.mpr (star_of_dist_lt hz (by linarith))⟩

/-- In a labelled point set, every point at distance less than `1 + n / 10` from the first centre is
the image of a label that is reached in `n + 1` steps. -/
theorem cover_act (hC : 0 ≤ CS) (hE : 0 ≤ E) (hH : 72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50)
    (hL : Labelled q z X τ E CS i₀ m φ₀ Ψ g₀) (hs : Step q z) (hn : n ≤ m) (hy : y ∈ X)
    (h : dist y (φ₀ i₀) < 1 + n / 10) : ∃ k ∈ B q i₀ (n + 1), Ψ k = y := by
  have hp : ∀ l, dist (g₀.symm y) (pt q z l) = dist y (g₀ (pt q z l)) := fun l => by
    rw [← g₀.dist_eq, g₀.apply_symm_apply]
  rw [← hL.base, ← hp] at h
  obtain ⟨l, hl, hd⟩ := greedy hs h
  rw [hp] at hd
  have hnm : (n : ℝ) ≤ m + 2 := by
    have : (n : ℝ) ≤ m := by exact_mod_cast hn
    linarith
  have h1 : dist (Ψ l) (g₀ (pt q z l)) ≤ 1 / 50 := by
    refine (hL.close n (by omega) l hl).trans (le_trans ?_ hH)
    gcongr
  obtain ⟨ψ, hψ, he⟩ := hL.lab l (B_mono q i₀ hn hl)
  have h2 := dist_triangle_right y (Ψ l) (g₀ (pt q z l))
  rw [← he l (self_mem_star q l)] at h1 h2
  obtain ⟨k, hk, rfl⟩ := hψ.onto y hy (by linarith)
  exact ⟨k, mem_B_succ.mpr ⟨l, hl, hk⟩, (he k hk).symm⟩

end Crystal.Paths
