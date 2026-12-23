-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.MatchCharts

/-! Continuation of a chart to a neighbouring label, with an aligned isometry whose distance from
the first isometry is controlled along the path. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS E : ℝ} {X : Set E3} {g₀ g : E3 ≃ᵢ E3} {n : ℕ}
  {j j' k i₀ : Ix} {φ₀ ψ : Ix → E3}

/-- After `n` steps the chart `ψ` at the label `j` has the aligned isometry `g`: it is exact at the
centre, accurate on the cells at `j`, and close to the first isometry `g₀`. -/
structure Inv (q : Cr) (z : ℝ × ℝ) (X : Set E3) (τ E CS : ℝ) (g₀ : E3 ≃ᵢ E3) (n : ℕ) (j : Ix)
    (ψ : Ix → E3) (g : E3 ≃ᵢ E3) : Prop where
  chart : IsChart q z X τ E j ψ
  ctr : g (pt q z j) = ψ j
  al : ∀ k, dsq3 q j k ≤ 6 → dist (ψ k) (g (pt q z k)) ≤ 2 * CS * E
  tele : ∀ p, dist (g p) (g₀ p) ≤ 24 * CS * E * n * (1 + dist p (pt q z j) + 1.01 * n)

/-- Every chart has an isometry that is exact at the centre and accurate on the cells there. -/
theorem align (hc : Ctx q z τ CS) (hE : 0 ≤ E) (hψ : IsChart q z X τ E j ψ) :
    ∃ g : E3 ≃ᵢ E3, g (pt q z j) = ψ j ∧
      ∀ k, dsq3 q j k ≤ 6 → dist (ψ k) (g (pt q z k)) ≤ 2 * CS * E := by
  have h12 : ∀ {k}, dsq3 q j k ≤ 6 → dsq3 q j k ≤ 12 := fun h => h.trans (by norm_num)
  obtain ⟨g', hg'⟩ := hψ.near
  obtain ⟨g, hg⟩ := hc.rig j ψ g' E hE (fun k hk => hg' k (h12 hk))
    fun k l hk hl => hψ.strain k l (h12 hk) (h12 hl)
  refine ⟨g.trans (IsometryEquiv.addRight (ψ j - g (pt q z j))), by simp, fun k hk => ?_⟩
  have h1 := hg k hk
  have h2 := hg j (by simp)
  rw [dist_eq_norm] at h1 h2 ⊢
  have e : ψ k - (g.trans (IsometryEquiv.addRight (ψ j - g (pt q z j)))) (pt q z k)
      = (ψ k - g (pt q z k)) - (ψ j - g (pt q z j)) := by
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply]
    abel
  rw [e]
  linarith [norm_sub_le (ψ k - g (pt q z k)) (ψ j - g (pt q z j))]

/-- The continuation starts at any chart. -/
theorem inv_start(hc : Ctx q z τ CS) (hE : 0 ≤ E) (h : IsChart q z X τ E i₀ φ₀) :
    ∃ g₀, Inv q z X τ E CS g₀ 0 i₀ φ₀ g₀ := by
  obtain ⟨g, h1, h2⟩ := align hc hE h
  exact ⟨g, h, h1, h2, fun p => by simp⟩

/-- A chart can be continued to every neighbouring label whose image is the centre of a chart. -/
theorem one_step (hc : Ctx q z τ CS) (hE : 0 ≤ E) (h : Inv q z X τ E CS g₀ n j ψ g)
    (hj : j' ∈ star q j) (hG : GoodAt q z X τ E (ψ j')) :
    ∃ ψ' g', Inv q z X τ E CS g₀ (n + 1) j' ψ' g' ∧ ∀ k ∈ star q j', ψ' k = ψ k := by
  have hC : 0 ≤ CS := by linarith [hc.c1]
  have hCE : 0 ≤ CS * E := mul_nonneg hC hE
  rcases mem_star_iff.mp hj with rfl | hjj
  · refine ⟨ψ, g, ⟨h.chart, h.ctr, h.al, fun p => (h.tele p).trans ?_⟩, fun _ _ => rfl⟩
    have hd : 0 ≤ dist p (pt q z j') := dist_nonneg
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    gcongr <;> linarith
  · obtain ⟨φ, hφ, hφ0⟩ := hG
    have h12 : ∀ k ∈ star q j', dsq3 q j k ≤ 12 := fun k hk =>
      dsq3_le_twelve hjj.le (mem_star.mp hk)
    obtain ⟨g₁, hg₁⟩ := h.chart.near
    obtain ⟨π, ⟨hπ, hπj, hπψ⟩, -⟩ := star_match (b := j') hc hφ
      (fun k hk => h.chart.mem k (h12 k hk)) ⟨g₁, fun k hk => hg₁ k (h12 k hk)⟩ hφ0.symm
    have hψ' := hφ.transport hc.adm hπ hπj
    obtain ⟨g', hg1, hg2⟩ := align hc hE hψ'
    refine ⟨fun k => φ (π k), g', ⟨hψ', hg1, hg2, ?_⟩, fun k hk => (hπψ k hk).symm⟩
    obtain ⟨s, t, hjs, hjt, hs, ht, hst⟩ := tetra hjj
    have hj'j : dsq3 q j' j = 3 := by rwa [dsq3_comm]
    have close : ∀ k, dsq3 q j k ≤ 3 → dsq3 q j' k ≤ 3 →
        dist (g' (pt q z k)) (g (pt q z k)) ≤ 4 * (CS * E) := fun k h1 h2 => by
      have a1 := h.al k (h1.trans (by norm_num))
      have a2 := hg2 k (h2.trans (by norm_num))
      rw [← hπψ k (mem_star.mpr h2)] at a2
      linarith [dist_triangle_left (g' (pt q z k)) (g (pt q z k)) (ψ k)]
    have step := Geo.isometry_close (nearTet hc.adm hj'j hs ht hjs hjt hst) g' g
      (δ := 4 * (CS * E)) fun m => by
        fin_cases m
        · exact close j' hjj.le (by simp)
        · exact close j (by simp) hj'j.le
        · exact close s hjs.le hs.le
        · exact close t hjt.le ht.le
    have hρ : ‖pt q z j' - pt q z j‖ ≤ 1.01 := by
      rw [← dist_eq_norm]
      linarith [Paths.dist_star hc.adm hj'j.le]
    have K0 : 0 ≤ 24 * CS * E := by linarith
    intro p
    have := Geo.telescope (F := g) (F' := g') (F₀ := g₀) (n := n) K0 (by norm_num) hρ
      (fun p => by
        rw [← dist_eq_norm, ← dist_eq_norm]
        refine (step p).trans (le_of_eq ?_)
        simp only [Matrix.cons_val_zero]
        ring)
      (fun p => by rw [← dist_eq_norm, ← dist_eq_norm]; exact h.tele p) p
    rw [← dist_eq_norm, ← dist_eq_norm] at this
    push_cast
    exact this

/-- The centre is displaced by a quadratic function of the number of steps. -/
theorem Inv.dist_center (hC : 0 ≤ CS) (hE : 0 ≤ E) (h : Inv q z X τ E CS g₀ n j ψ g) :
    dist (ψ j) (g₀ (pt q z j)) ≤ 72 * CS * n ^ 2 * E := by
  have h1 := h.tele (pt q z j)
  rw [h.ctr, dist_self] at h1
  refine h1.trans ?_
  have hCE : 0 ≤ CS * E := mul_nonneg hC hE
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  nlinarith [mul_nonneg hCE (sub_nonneg.mpr hn), mul_nonneg hCE (sq_nonneg (n : ℝ))]

/-- The contacts of the centre are displaced by a quadratic function of the number of steps. -/
theorem Inv.dist_star (hz : Adz q (1 / 1000) z) (hC : 0 ≤ CS) (hE : 0 ≤ E)
    (h : Inv q z X τ E CS g₀ n j ψ g) (hk : k ∈ star q j) :
    dist (ψ k) (g₀ (pt q z k)) ≤ 72 * CS * (n + 1) ^ 2 * E := by
  have hk' := mem_star.mp hk
  have h1 := h.al k (hk'.trans (by norm_num))
  have h2 := h.tele (pt q z k)
  have h3 := Paths.dist_star hz hk'
  rw [dist_comm] at h3
  have hCE : 0 ≤ CS * E := mul_nonneg hC hE
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 : 24 * CS * E * n * (1 + dist (pt q z k) (pt q z j) + 1.01 * n)
      ≤ 24 * CS * E * n * (1 + 1005 / 1000 + 1.01 * n) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hn)
  have h5 := dist_triangle (ψ k) (g (pt q z k)) (g₀ (pt q z k))
  nlinarith [mul_nonneg hCE hn, mul_nonneg hCE (sq_nonneg (n : ℝ))]

end Crystal.Paths
