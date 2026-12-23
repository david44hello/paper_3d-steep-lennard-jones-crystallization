-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Symmetry

/-! The first variation of a long distance is bounded by those of the contacts along a path. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {CI M : ℝ} {N n : ℕ} {x y j : Ix} {u : Ix → E3}

seal B in
/-- The cells at a label of a graph ball lie in the ball with radius larger by two. -/
theorem mem_B_add_two {k : Ix} (hj : j ∈ B q x n) (hk : dsq3 q j k ≤ 6) : k ∈ B q x (n + 2) :=
  Finset.mem_of_subset (B_subset hj 2) (mem_B_two hk)

/-- Around every label of a graph ball the displacement field is close to an infinitesimal rigid
motion, if the first variations of the contacts in a slightly larger ball are small. -/
theorem exists_local_motion (hI : RigInf q z CI) (hM : 0 ≤ M)
    (hu : ∀ e ∈ EP q x (N + 2), |Lin q z u e.1 e.2| ≤ M) (hn : n ≤ N) (hj : j ∈ B q x n) :
    ∃ W : E3 →ᵃ[ℝ] E3, IsInf W ∧ ∀ k, dsq3 q j k ≤ 6 → ‖u k - W (pt q z k)‖ ≤ CI * M := by
  have hB : ∀ k, dsq3 q j k ≤ 6 → k ∈ B q x (N + 2) := fun k hk => by
    exact Finset.mem_of_subset (B_mono q x (Nat.add_le_add_right hn 2)) (mem_B_add_two hj hk)
  exact hI j u M hM fun k l hk hl hkl => hu (k, l) (mem_EP.mpr ⟨⟨hB k hk, hB l hl⟩, hkl⟩)

/-- The infinitesimal rigid motions along a path differ from the first one by an amount that grows
at most quadratically with the number of steps. -/
theorem exists_motion (hz : Adz q (1 / 1000) z) (hI : RigInf q z CI) (hC : 0 ≤ CI) (hM : 0 ≤ M)
    (hu : ∀ e ∈ EP q x (N + 2), |Lin q z u e.1 e.2| ≤ M) {W₀ : E3 →ᵃ[ℝ] E3}
    (h0 : ∀ k, dsq3 q x k ≤ 6 → ‖u k - W₀ (pt q z k)‖ ≤ CI * M) (hn : n ≤ N) (hj : j ∈ B q x n) :
    ∃ W : E3 →ᵃ[ℝ] E3, (∀ k, dsq3 q j k ≤ 6 → ‖u k - W (pt q z k)‖ ≤ CI * M) ∧
      ∀ p, ‖W p - W₀ p‖ ≤ 12 * (CI * M) * n * (1 + ‖p - pt q z j‖ + 1.01 * n) := by
  have hCM : 0 ≤ CI * M := mul_nonneg hC hM
  induction n generalizing j with
  | zero => rw [mem_B_zero.mp hj]; exact ⟨W₀, h0, fun p => by simp⟩
  | succ n ih =>
    obtain ⟨i, hi, hij⟩ := mem_B_succ.mp hj
    obtain ⟨W, hW, hd⟩ := ih (by omega) hi
    rcases mem_star_iff.mp hij with rfl | hij
    · refine ⟨W, hW, fun p => (hd p).trans ?_⟩
      have hp : 0 ≤ ‖p - pt q z j‖ := norm_nonneg _
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast
      gcongr <;> linarith
    · obtain ⟨W', -, hW'⟩ := exists_local_motion hI hM hu hn hj
      refine ⟨W', hW', ?_⟩
      obtain ⟨s, t, his, hit, hjs, hjt, hst⟩ := tetra hij
      have hji : dsq3 q j i = 3 := by rwa [dsq3_comm]
      have close : ∀ k, dsq3 q i k ≤ 3 → dsq3 q j k ≤ 3 →
          ‖(W' - W) (pt q z k)‖ ≤ 2 * (CI * M) := fun k h1 h2 => by
        have a1 := hW k (h1.trans (by norm_num))
        have a2 := hW' k (h2.trans (by norm_num))
        have e : (W' - W) (pt q z k) = (u k - W (pt q z k)) - (u k - W' (pt q z k)) := by
          simp
        rw [e]
        linarith [norm_sub_le (u k - W (pt q z k)) (u k - W' (pt q z k))]
      have step := Geo.affine_small (nearTet hz hji hjs hjt his hit hst) (W' - W)
        (δ := 2 * (CI * M)) fun m => by
          fin_cases m
          · exact close j hij.le (by simp)
          · exact close i (by simp) hji.le
          · exact close s his.le hjs.le
          · exact close t hit.le hjt.le
      have hρ : ‖pt q z j - pt q z i‖ ≤ 1.01 := by
        rw [← dist_eq_norm]
        linarith [Paths.dist_star hz hji.le]
      intro p
      have := Geo.telescope (F := W) (F' := W') (F₀ := W₀) (n := n)
        (K := 12 * (CI * M)) (by linarith) (by norm_num) hρ
        (fun p => by
          have h1 := step p
          simp only [Matrix.cons_val_zero, AffineMap.coe_sub, Pi.sub_apply] at h1
          refine h1.trans (le_of_eq ?_)
          ring)
        hd p
      push_cast
      exact this

/-- The first variation of the distance of two labels at graph distance at most `N` is at most
`27 CI N²` times the largest first variation of a contact in a slightly larger graph ball. -/
theorem velocity_bound (hz : Adz q (1 / 1000) z) (hI : RigInf q z CI) (hC : 0 ≤ CI)
    (hy : y ∈ B q x N) (hne : y ≠ x) (hM : 0 ≤ M)
    (hu : ∀ e ∈ EP q x (N + 2), |Lin q z u e.1 e.2| ≤ M) :
    |Lin q z u x y| ≤ 27 * CI * N ^ 2 * M := by
  have hCM : 0 ≤ CI * M := mul_nonneg hC hM
  have hN : (1 : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (mem_B_zero.mp hy) hne
    · exact_mod_cast h
  obtain ⟨W₀, hinf, h0⟩ := exists_local_motion hI hM hu N.zero_le (self_mem_B q x 0)
  obtain ⟨W, hW, hd⟩ := exists_motion hz hI hC hM hu h0 le_rfl hy
  have h1 := h0 x (by simp)
  have h2 := hW y (by simp)
  have h3 := hd (pt q z y)
  rw [sub_self, norm_zero, add_zero] at h3
  set a := pt q z y - pt q z x with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ((pt_injective hz).ne hne))
  have hrig : inner ℝ a (W₀ (pt q z y) - W₀ (pt q z x)) = 0 := hinf _ _
  set v := (u y - W (pt q z y)) + (W (pt q z y) - W₀ (pt q z y)) - (u x - W₀ (pt q z x)) with hv
  have hsplit : u y - u x = v + (W₀ (pt q z y) - W₀ (pt q z x)) := by rw [hv]; abel
  have hvn : ‖v‖ ≤ 27 * CI * N ^ 2 * M := by
    have b1 := norm_sub_le ((u y - W (pt q z y)) + (W (pt q z y) - W₀ (pt q z y)))
      (u x - W₀ (pt q z x))
    have b2 := norm_add_le (u y - W (pt q z y)) (W (pt q z y) - W₀ (pt q z y))
    have b3 : 2 * (CI * M) + 12 * (CI * M) * N * (1 + 1.01 * N) ≤ 27 * CI * N ^ 2 * M := by
      have c1 : 2 + 12 * (N : ℝ) * (1 + 1.01 * N) ≤ 27 * N ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left c1 hCM]
    linarith
  have hL : Lin q z u x y = inner ℝ a v / ‖a‖ := by
    rw [Lin, ← ha, hsplit, inner_add_right, hrig, add_zero]
  rw [hL, abs_div, abs_norm, div_le_iff₀ ha0]
  calc |inner ℝ a v| ≤ ‖a‖ * ‖v‖ := abs_real_inner_le_norm a v
    _ ≤ ‖a‖ * (27 * CI * N ^ 2 * M) := mul_le_mul_of_nonneg_left hvn ha0.le
    _ = 27 * CI * N ^ 2 * M * ‖a‖ := mul_comm _ _

end Crystal.Paths
