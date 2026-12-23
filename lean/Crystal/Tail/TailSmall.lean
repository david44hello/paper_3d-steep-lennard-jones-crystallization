-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.DyadicPieces

/-! The sizes of the dyadic pieces add up to a small multiple of the envelope at `√6`. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-- The decay factor of the envelope between `√6` and `√6 + η₀`. -/
def theta0 : ℝ := decayFactor √6 (√6 + eta0)

theorem theta0_pos : 0 < theta0 := decayFactor_pos _ _

theorem theta0_lt_one : theta0 < 1 :=
  decayFactor_lt_one (by positivity) (by linarith [eta0_pos])

/-- From a distance at least one on, the envelope decays at least like the `s`-th power of the
quotient of the distances. -/
theorem env_ratio_simple {b s r r' P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) (hr : 1 ≤ r) (hrr : r ≤ r') : A r' ≤ (r/r')^s*A r := by
  have hr0 : 0 < r := by linarith
  have hr' : 0 < r' := by linarith
  have h1 := env_ratio hb hs h hr0 hrr
  rw [max_eq_left] at h1
  · exact h1
  · rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    refine le_trans ?_ (add_one_le_exp (r'^2 - r^2))
    rw [div_le_iff₀ hr0]
    nlinarith [mul_nonneg (sub_nonneg.2 hrr) (sub_nonneg.2 hr), mul_nonneg hr0.le
      (mul_nonneg (sub_nonneg.2 hrr) (show 0 ≤ r' + r - 1 by linarith))]

/-- One term of the weighted sum of the sizes. -/
theorem tail_term {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (k : ℕ) (hs : (k:ℝ)+6 ≤ s)
    (h : Adm b s W A P) (n : ℕ) :
    dy n^k*mD A s n ≤ 16*5^(k+6)*(s^2*A (√6+eta0))*(1/4)^(n+1) := by
  have hs0 : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD := two_le_dy n
  have hD0 := dy_pos n
  have r1 := sqrt_six_bounds
  have r2 : √6 + eta0 ≤ 5/2 := by unfold eta0; linarith [r1.2]
  have r3 : 1 ≤ √6 + eta0 := by linarith [r1.1, eta0_pos]
  set r₀ := √6 + eta0
  have hr0 : 0 < r₀ := by linarith
  set L := max r₀ (dy n/2) with hL
  have hL0 : 0 < L := lt_max_of_lt_left hr0
  have hA0 : 0 ≤ A r₀ := (Crystal.Branch.env_pos h hr0).le
  have h1 : A L ≤ (5/dy n)^(k+6)*A r₀ := by
    refine (env_ratio_simple hb hs0 h r3 (le_max_left _ _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hA0
    have q0 : 0 < r₀/L := by positivity
    have q1 : r₀/L ≤ 1 := (div_le_one hL0).2 (le_max_left _ _)
    have q2 : r₀/L ≤ 5/dy n := by
      rw [div_le_div_iff₀ hL0 hD0]
      nlinarith [le_max_right r₀ (dy n/2)]
    calc (r₀/L)^s ≤ (r₀/L)^((k+6 : ℕ):ℝ) :=
          rpow_le_rpow_of_exponent_ge q0 q1 (by push_cast; exact hs)
      _ = (r₀/L)^(k+6) := rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ q0.le q2 _
  have h2 : (1+dy n)^4 ≤ (2*dy n)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h3 : (1/4:ℝ)^(n+1) = 1/dy n^2 := by
    unfold dy
    rw [← pow_mul, mul_comm (n+1) 2, pow_mul, div_pow, one_pow]
    norm_num
  calc dy n^k*mD A s n = dy n^k*(s^2*(1+dy n)^4*A L) := rfl
    _ ≤ dy n^k*(s^2*(2*dy n)^4*((5/dy n)^(k+6)*A r₀)) := by
        have hAL : 0 ≤ A L := (Crystal.Branch.env_pos h hL0).le
        gcongr
    _ = _ := by
        rw [h3, div_pow]
        field_simp
        ring

/-- The weighted sum of the sizes is at most a constant times `s² θ₀^s` times the envelope at
`√6`. -/
theorem tail_sum_le {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (k : ℕ) (hs : (k:ℝ)+6 ≤ s)
    (h : Adm b s W A P) : Summable (fun n => dy n^k*mD A s n) ∧
      ∑' n, dy n^k*mD A s n ≤ 6*5^(k+6)*(s^2*theta0^s)*A √6 := by
  have hs0 : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  set M := 16*5^(k+6)*(s^2*A (√6+eta0)) with hM
  have hr0 : 0 < √6 + eta0 := by linarith [sqrt_six_bounds.1, eta0_pos]
  have hA := Crystal.Branch.env_pos h hr0
  have hA6 := Crystal.Branch.env_pos h (show 0 < √6 by positivity)
  have g1 : HasSum (fun n : ℕ => M*(1/4:ℝ)^(n+1)) (M*(1/3)) := by
    have g2 := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).mul_left
      (1/4:ℝ)
    have g3 : HasSum (fun n : ℕ => (1/4:ℝ)^(n+1)) (1/3) := by
      convert g2 using 1
      · funext n; rw [pow_succ]; ring
      · norm_num
    exact g3.mul_left M
  have nn : ∀ n, 0 ≤ dy n^k*mD A s n := by
    intro n
    have h1 : 0 < max (√6+eta0) (dy n/2) := lt_max_of_lt_left hr0
    have h2 := (Crystal.Branch.env_pos h h1).le
    have h3 := dy_pos n
    unfold mD
    positivity
  have sm := Summable.of_nonneg_of_le nn (tail_term hb k hs h) g1.summable
  refine ⟨sm, ?_⟩
  have h1 := (sm.tsum_le_tsum (tail_term hb k hs h) g1.summable).trans g1.tsum_eq.le
  have h2 : A (√6+eta0) ≤ theta0^s*A √6 :=
    env_ratio hb hs0 h (by positivity) (by linarith [eta0_pos])
  have h3 : s^2*A (√6+eta0) ≤ s^2*(theta0^s*A √6) := by gcongr
  have h4 : 0 < s^2*(theta0^s*A √6) := by
    have := rpow_pos_of_pos theta0_pos s
    positivity
  have h5 : (0:ℝ) < 5^(k+6) := by positivity
  calc _ ≤ M*(1/3) := h1
    _ ≤ 16*5^(k+6)*(s^2*(theta0^s*A √6))*(1/3) := by rw [hM]; gcongr
    _ ≤ 6*5^(k+6)*(s^2*(theta0^s*A √6)) := by nlinarith [mul_pos h5 h4]
    _ = _ := by ring

/-- For large exponents the weighted sum of the sizes of the dyadic pieces is an arbitrarily small
multiple of the envelope at `√6`, uniformly over the admissible interactions. -/
theorem tail_small {b : ℝ} (hb : 1 < b) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      Summable (fun n => dy n^k*mD A s n) ∧ ∑' n, dy n^k*mD A s n ≤ η*A √6 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (-log theta0)
    (neg_pos.2 (log_neg theta0_pos theta0_lt_one))
  have h2 := h1.const_mul (6*5^(k+6):ℝ)
  rw [mul_zero] at h2
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (h2.eventually (eventually_le_nhds hη))
  refine ⟨max s₁ (k+6), lt_max_of_lt_right (by positivity), fun s hs W A P h => ?_⟩
  obtain ⟨h3, h4⟩ := tail_sum_le hb k ((le_max_right _ _).trans hs) h
  refine ⟨h3, h4.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Crystal.Branch.env_pos h (by positivity)).le
  have h5 := hs₁ s ((le_max_left _ _).trans hs)
  rw [neg_neg, rpow_two, ← rpow_def_of_pos theta0_pos] at h5
  exact h5

end Crystal.Tail
