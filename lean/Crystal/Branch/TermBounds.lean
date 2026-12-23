-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! Bounds for one term of a lattice sum, as a function of the squared distance. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The interaction, as a function of the squared distance, is twice continuously differentiable,
and near every squared distance `n ≥ n₀` its value and first two derivatives decay at least like
`(n₀/n)²`. -/
structure SqTail (b s n₀ M : ℝ) (W : ℝ → ℝ) : Prop where
  d1 : ∀ ρ > 0, HasDerivAt (sqp W) (sqp1 W ρ) ρ
  d2 : ∀ ρ > 0, HasDerivAt (sqp1 W) (sqp2 W ρ) ρ
  c2 : ContinuousOn (sqp2 W) (Ioi 0)
  bd : ∀ n ≥ n₀, ∀ ρ, |ρ - n| ≤ 5*n*(cb b/s) → |sqp W ρ| ≤ M*(n₀/n)^2 ∧
       n*|sqp1 W ρ| ≤ M*s*(n₀/n)^2 ∧ n^2*|sqp2 W ρ| ≤ M*s^2*(n₀/n)^2

/-! ### Closed forms -/

/-- Closed forms on the positive half-line determine the two derivatives of `sqp W`. -/
theorem sqp_closed {W f f1 f2 : ℝ → ℝ} (h0 : ∀ ρ > 0, sqp W ρ = f ρ)
    (h1 : ∀ ρ > 0, HasDerivAt f (f1 ρ) ρ) (h2 : ∀ ρ > 0, HasDerivAt f1 (f2 ρ) ρ) :
    ∀ ρ > 0, sqp1 W ρ = f1 ρ ∧ sqp2 W ρ = f2 ρ ∧ HasDerivAt (sqp W) (sqp1 W ρ) ρ ∧
      HasDerivAt (sqp1 W) (sqp2 W ρ) ρ := by
  have a1 : ∀ ρ > 0, HasDerivAt (sqp W) (f1 ρ) ρ := fun ρ hρ ↦
    (h1 ρ hρ).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hρ] with x hx using h0 x hx)
  have a2 : ∀ ρ > 0, sqp1 W ρ = f1 ρ := fun ρ hρ ↦ (a1 ρ hρ).deriv
  have a3 : ∀ ρ > 0, HasDerivAt (sqp1 W) (f2 ρ) ρ := fun ρ hρ ↦
    (h2 ρ hρ).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hρ] with x hx using a2 x hx)
  have a4 : ∀ ρ > 0, sqp2 W ρ = f2 ρ := fun ρ hρ ↦ (a3 ρ hρ).deriv
  intro ρ hρ
  exact ⟨a2 ρ hρ, a4 ρ hρ, by rw [a2 ρ hρ]; exact a1 ρ hρ, by rw [a4 ρ hρ]; exact a3 ρ hρ⟩

/-- A power of the distance is a power of the squared distance with half the exponent. -/
theorem sqrt_rpow_neg {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℝ) : (√ρ)^(-k) = ρ^(-(k/2)) := by
  rw [sqrt_eq_rpow, ← rpow_mul hρ]
  congr 1
  ring

/-- The derivatives of the power interaction in the squared distance. -/
theorem sqp_pow (k : ℝ) : ∀ ρ > 0, sqp1 (fun t ↦ t^(-k)) ρ = -(k/2)*ρ^(-(k/2)-1) ∧
    sqp2 (fun t ↦ t^(-k)) ρ = (k/2)*(k/2+1)*ρ^(-(k/2)-2) ∧
    HasDerivAt (sqp fun t ↦ t^(-k)) (sqp1 (fun t ↦ t^(-k)) ρ) ρ ∧
    HasDerivAt (sqp1 fun t ↦ t^(-k)) (sqp2 (fun t ↦ t^(-k)) ρ) ρ := by
  apply sqp_closed (f := fun ρ ↦ ρ^(-(k/2)))
  · intro ρ hρ
    exact sqrt_rpow_neg hρ.le k
  · intro ρ hρ
    exact hasDerivAt_rpow_const (Or.inl hρ.ne')
  · intro ρ hρ
    have h := (hasDerivAt_rpow_const (x := ρ) (p := -(k/2)-1) (Or.inl hρ.ne')).const_mul (-(k/2))
    convert h using 1
    rw [show -(k/2)-1-1 = -(k/2)-2 by ring]
    ring

/-- The derivatives of the Gaussian interaction in the squared distance. -/
theorem sqp_gauss (s : ℝ) : ∀ ρ > 0, sqp1 (Wg s) ρ = -s*exp (-s*(ρ-1)) ∧
    sqp2 (Wg s) ρ = s^2*exp (-s*(ρ-1)) ∧ HasDerivAt (sqp (Wg s)) (sqp1 (Wg s) ρ) ρ ∧
    HasDerivAt (sqp1 (Wg s)) (sqp2 (Wg s) ρ) ρ := by
  have h (ρ : ℝ) : HasDerivAt (fun ρ ↦ exp (-s*(ρ-1))) (-s*exp (-s*(ρ-1))) ρ := by
    have h1 : HasDerivAt (fun ρ ↦ exp (-s*(ρ-1))) (exp (-s*(ρ-1))*(-s*1)) ρ :=
      (((hasDerivAt_id ρ).sub_const 1).const_mul (-s)).exp
    convert h1 using 1
    ring
  apply sqp_closed (f := fun ρ ↦ exp (-s*(ρ-1)))
  · intro ρ hρ
    simp only [sqp, Wg, sq_sqrt hρ.le]
  · exact fun ρ _ ↦ h ρ
  · intro ρ _
    convert (h ρ).const_mul (-s) using 1
    ring

/-! ### Distances in the box -/

/-- The relative width of the window around `n` is at most `1/8`. -/
theorem window {b s n ρ : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hn : 0 < n)
    (h : |ρ - n| ≤ 5*n*(cb b/s)) : 0 < 5*(cb b/s) ∧ 5*(cb b/s) ≤ 1/8 ∧
      5*(cb b/s)*(b*s) = 5/8 ∧ n*(1-5*(cb b/s)) ≤ ρ ∧ n ≤ 2*ρ ∧ 0 < ρ := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have e1 : 5*(cb b/s) = 5/8/(b*s) := by unfold cb; field_simp
  have h2 : 5 ≤ b*s := by nlinarith
  have h1 : 0 < 5*(cb b/s) := by rw [e1]; positivity
  have h3 : 5*(cb b/s) ≤ 1/8 := by
    rw [e1, div_le_iff₀ (by linarith)]
    linarith
  have h4 : 5*(cb b/s)*(b*s) = 5/8 := by rw [e1]; field_simp
  have h5 : n*(1-5*(cb b/s)) ≤ ρ := by linarith [(abs_le.1 h).1]
  have h6 : n*(5*(cb b/s)) ≤ n*(1/8) := mul_le_mul_of_nonneg_left h3 hn.le
  exact ⟨h1, h3, h4, h5, by linarith, by linarith⟩

/-! ### Powers -/

/-- The basic decay estimate for a power with exponent between `s` and `b s`. -/
theorem pow_decay {b s k n₀ n ρ : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hk : s ≤ k) (hk' : k ≤ b*s)
    (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (h : |ρ - n| ≤ 5*n*(cb b/s)) :
    ρ^(-(k/2)) ≤ 2*(n₀^(-(k/2))*(n₀/n)^2) := by
  have hn0 : 0 < n₀ := by linarith
  have hn1 : 0 < n := by linarith
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := window hb hs hn1 h
  set x := 5*(cb b/s) with hx
  have e1 : exp (-(2*x)) ≤ 1-x := by
    have := add_one_le_exp (2*x)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ this
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have e2 : n*exp (-(2*x)) ≤ ρ := (mul_le_mul_of_nonneg_left e1 hn1.le).trans h4
  have e3 : ρ^(-(k/2)) ≤ (n*exp (-(2*x)))^(-(k/2)) :=
    rpow_le_rpow_of_nonpos (by positivity) e2 (by linarith)
  have e4 : (n*exp (-(2*x)))^(-(k/2)) = n^(-(k/2))*exp (x*k) := by
    rw [mul_rpow hn1.le (exp_pos _).le, ← exp_mul]
    congr 2
    ring
  have e5 : exp (x*k) ≤ 2 := by
    have h7 : x*k ≤ 5/8 := by rw [← h3]; exact mul_le_mul_of_nonneg_left hk' h1.le
    have h8 := log_two_gt_d9
    calc exp (x*k) ≤ exp (log 2) := exp_le_exp.2 (by linarith)
      _ = 2 := exp_log (by norm_num)
  have e6 : n^(-(k/2)) ≤ n₀^(-(k/2))*(n₀/n)^2 := by
    have h7 : n^(-(k/2)) = n₀^(-(k/2))*(n₀/n)^(k/2) := by
      rw [div_rpow hn0.le hn1.le, rpow_neg hn1.le, rpow_neg hn0.le]
      have := (rpow_pos_of_pos hn0 (k/2)).ne'
      field_simp
    rw [h7]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hn0.le _)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hn1).2 hn)
      (by push_cast; linarith)
  have h9 : 0 < n^(-(k/2)) := rpow_pos_of_pos hn1 _
  calc ρ^(-(k/2)) ≤ n^(-(k/2))*exp (x*k) := by rw [← e4]; exact e3
    _ ≤ n^(-(k/2))*2 := mul_le_mul_of_nonneg_left e5 h9.le
    _ ≤ _ := by linarith

/-- One power interaction with exponent between `s` and `b s` satisfies the tail bounds. -/
theorem pow_tail {b s k n₀ : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hk : s ≤ k) (hk' : k ≤ b*s)
    (hn₀ : 1 ≤ n₀) : SqTail b s n₀ (4*b^2*(√n₀)^(-k)) (fun t ↦ t^(-k)) := by
  have hn0 : 0 < n₀ := by linarith
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  refine ⟨fun ρ hρ ↦ (sqp_pow k ρ hρ).2.2.1, fun ρ hρ ↦ (sqp_pow k ρ hρ).2.2.2, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun ρ ↦ (k/2)*(k/2+1)*ρ^(-(k/2)-2)) ?_
      (fun ρ hρ ↦ (sqp_pow k ρ hρ).2.1)
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun ρ hρ ↦ Or.inl (ne_of_gt hρ))
  · intro n hn ρ h
    have hn1 : 0 < n := by linarith
    obtain ⟨-, -, -, -, h5, h6⟩ := window hb hs hn1 h
    obtain ⟨e1, e2, -, -⟩ := sqp_pow k ρ h6
    have h7 := pow_decay hb hs hk hk' hn₀ hn h
    have e0 : sqp (fun t ↦ t^(-k)) ρ = ρ^(-(k/2)) := sqrt_rpow_neg h6.le k
    rw [e1, e2, e0, sqrt_rpow_neg hn0.le]
    have hp : 0 < ρ^(-(k/2)) := rpow_pos_of_pos h6 _
    have g1 : ρ^(-(k/2)-1) = ρ^(-(k/2))/ρ := by rw [rpow_sub h6, rpow_one]
    have g2 : ρ^(-(k/2)-2) = ρ^(-(k/2))/ρ^2 := by
      rw [rpow_sub h6]; norm_cast
    set X := n₀^(-(k/2))*(n₀/n)^2 with hX
    set Y := ρ^(-(k/2)) with hY
    have hX0 : 0 < X := by positivity
    have r1 : n/ρ ≤ 2 := by rw [div_le_iff₀ h6]; exact h5
    have r0 : 0 < n/ρ := by positivity
    have hbs : 5 ≤ b*s := by nlinarith
    have hb1 : 1 ≤ b^2 := by nlinarith
    have hk0 : 0 < k := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos hp]
      calc Y ≤ 2*X := h7
        _ ≤ 4*b^2*X := by nlinarith
        _ = _ := by rw [hX]; ring
    · rw [g1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < k/2),
        abs_of_pos (by positivity : 0 < Y/ρ)]
      calc n*(k/2*(Y/ρ)) = k/2*((n/ρ)*Y) := by ring
        _ ≤ k/2*(2*(2*X)) := by gcongr
        _ ≤ b*s/2*(2*(2*X)) := by gcongr
        _ = 2*b*(s*X) := by ring
        _ ≤ 4*b^2*(s*X) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
        _ = _ := by rw [hX]; ring
    · rw [g2, abs_of_pos (by positivity : 0 < k/2*(k/2+1)*(Y/ρ^2))]
      calc n^2*(k/2*(k/2+1)*(Y/ρ^2)) = k/2*(k/2+1)*((n/ρ)^2*Y) := by ring
        _ ≤ k/2*(k/2+1)*(2^2*(2*X)) := by gcongr
        _ ≤ b*s/2*(b*s/2+1)*(2^2*(2*X)) := by gcongr
        _ = (2*(b*s)^2+4*(b*s))*X := by ring
        _ ≤ (4*(b*s)^2)*X := by
          refine mul_le_mul_of_nonneg_right ?_ hX0.le
          nlinarith
        _ = _ := by rw [hX]; ring

/-! ### Combinations -/

/-- The tail bounds persist for a larger constant. -/
theorem SqTail.mono {b s n₀ M M' : ℝ} {W : ℝ → ℝ} (h : SqTail b s n₀ M W) (hs : 0 ≤ s)
    (hM : M ≤ M') : SqTail b s n₀ M' W := by
  refine ⟨h.d1, h.d2, h.c2, fun n hn ρ hρ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.bd n hn ρ hρ
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- The tail bounds for a difference `W₁ - u W₂` with `u ≥ 0`. -/
theorem SqTail.sub_mul {b s n₀ M₁ M₂ u : ℝ} {W₁ W₂ : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s)
    (hn₀ : 1 ≤ n₀) (hu : 0 ≤ u) (h₁ : SqTail b s n₀ M₁ W₁) (h₂ : SqTail b s n₀ M₂ W₂) :
    SqTail b s n₀ (M₁+u*M₂) (fun t ↦ W₁ t - u*W₂ t) := by
  have key := sqp_closed (W := fun t ↦ W₁ t - u*W₂ t) (f := fun ρ ↦ sqp W₁ ρ - u*sqp W₂ ρ)
    (f1 := fun ρ ↦ sqp1 W₁ ρ - u*sqp1 W₂ ρ) (f2 := fun ρ ↦ sqp2 W₁ ρ - u*sqp2 W₂ ρ)
    (fun _ _ ↦ rfl) (fun ρ hρ ↦ (h₁.d1 ρ hρ).sub ((h₂.d1 ρ hρ).const_mul u))
    (fun ρ hρ ↦ (h₁.d2 ρ hρ).sub ((h₂.d2 ρ hρ).const_mul u))
  refine ⟨fun ρ hρ ↦ (key ρ hρ).2.2.1, fun ρ hρ ↦ (key ρ hρ).2.2.2, ?_, ?_⟩
  · exact (h₁.c2.sub (continuousOn_const.mul h₂.c2)).congr fun ρ hρ ↦ (key ρ hρ).2.1
  · intro n hn ρ h
    have hn1 : 0 < n := by linarith
    obtain ⟨-, -, -, -, -, h6⟩ := window hb hs hn1 h
    obtain ⟨a0, a1, a2⟩ := h₁.bd n hn ρ h
    obtain ⟨b0, b1, b2⟩ := h₂.bd n hn ρ h
    have tri (x y : ℝ) : |x - u*y| ≤ |x| + u*|y| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hu]
    rw [(key ρ h6).1, (key ρ h6).2.1]
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ |sqp W₁ ρ| + u*|sqp W₂ ρ| := tri _ _
        _ ≤ M₁*(n₀/n)^2 + u*(M₂*(n₀/n)^2) := by gcongr
        _ = _ := by ring
    · calc _ ≤ n*(|sqp1 W₁ ρ| + u*|sqp1 W₂ ρ|) := by gcongr; exact tri _ _
        _ = n*|sqp1 W₁ ρ| + u*(n*|sqp1 W₂ ρ|) := by ring
        _ ≤ M₁*s*(n₀/n)^2 + u*(M₂*s*(n₀/n)^2) := by gcongr
        _ = _ := by ring
    · calc _ ≤ n^2*(|sqp2 W₁ ρ| + u*|sqp2 W₂ ρ|) := by gcongr; exact tri _ _
        _ = n^2*|sqp2 W₁ ρ| + u*(n^2*|sqp2 W₂ ρ|) := by ring
        _ ≤ M₁*s^2*(n₀/n)^2 + u*(M₂*s^2*(n₀/n)^2) := by gcongr
        _ = _ := by ring

/-! ### The Gaussian -/

/-- The Gaussian interaction satisfies the tail bounds. -/
theorem gauss_tail {b s n₀ : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hn₀ : 1 ≤ n₀) :
    SqTail b s n₀ (exp (5*n₀)*Wg s √n₀) (Wg s) := by
  have hs0 : 0 < s := by linarith
  refine ⟨fun ρ hρ ↦ (sqp_gauss s ρ hρ).2.2.1, fun ρ hρ ↦ (sqp_gauss s ρ hρ).2.2.2, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun ρ ↦ s^2*exp (-s*(ρ-1))) (by fun_prop)
      (fun ρ hρ ↦ (sqp_gauss s ρ hρ).2.1)
  · intro n hn ρ h
    have hn1 : 0 < n := by linarith
    have hn0 : 0 < n₀ := by linarith
    obtain ⟨-, -, h3, h4, -, h6⟩ := window hb hs hn1 h
    obtain ⟨e1, e2, -, -⟩ := sqp_gauss s ρ h6
    have e0 : sqp (Wg s) ρ = exp (-s*(ρ-1)) := by simp only [sqp, Wg, sq_sqrt h6.le]
    have e3 : Wg s √n₀ = exp (-s*(n₀-1)) := by simp only [Wg, sq_sqrt hn0.le]
    rw [e1, e2, e0, e3]
    set g := exp (-s*(ρ-1)) with hg
    have hg0 : 0 < g := exp_pos _
    set A := exp (-s*(n₀-1)) with hA
    have hA0 : 0 < A := exp_pos _
    have h7 : s*(5*(cb b/s)) ≤ 5/8 := by nlinarith [mul_pos hs0 (show 0 < 5*(cb b/s) by
      have := (window hb hs hn1 h).1; exact this)]
    have h8 : g ≤ exp (5*n₀)*A*exp (-(4*n)) := by
      rw [hg, hA, ← exp_add, ← exp_add]
      apply exp_le_exp.2
      have h9 : s*(n*(1-5*(cb b/s))) ≤ s*ρ := mul_le_mul_of_nonneg_left h4 hs0.le
      have h10 : n*(s*(5*(cb b/s))) ≤ n*(5/8) := mul_le_mul_of_nonneg_left h7 hn1.le
      have h11 : 0 ≤ (s-5)*(n-n₀) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hE : n ≤ exp n := by linarith [add_one_le_exp n]
    have h12 : n^4*exp (-(4*n)) ≤ 1 := by
      have : exp (-(4*n)) = (exp n)⁻¹^4 := by
        rw [← exp_neg, ← exp_nat_mul]; congr 1; push_cast; ring
      rw [this, ← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      rw [mul_inv_le_iff₀ (exp_pos _)]
      linarith
    have h13 : exp (-(4*n)) * n^2 ≤ (n₀/n)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    have hK : 0 < exp (5*n₀)*A := by positivity
    have h1n : 1 ≤ n := by linarith
    have key : n^2*g ≤ exp (5*n₀)*A*(n₀/n)^2 := by
      calc n^2*g ≤ n^2*(exp (5*n₀)*A*exp (-(4*n))) := by gcongr
        _ = exp (5*n₀)*A*(exp (-(4*n))*n^2) := by ring
        _ ≤ _ := by gcongr
    have k1 : n*g ≤ n^2*g := by
      refine mul_le_mul_of_nonneg_right ?_ hg0.le
      nlinarith
    have k0 : g ≤ n*g := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos hg0]; linarith
    · rw [abs_mul, abs_neg, abs_of_pos hs0, abs_of_pos hg0]
      calc n*(s*g) = s*(n*g) := by ring
        _ ≤ s*(exp (5*n₀)*A*(n₀/n)^2) := mul_le_mul_of_nonneg_left (k1.trans key) hs0.le
        _ = _ := by ring
    · rw [abs_mul, abs_of_pos (by positivity : 0 < s^2), abs_of_pos hg0]
      calc n^2*(s^2*g) = s^2*(n^2*g) := by ring
        _ ≤ s^2*(exp (5*n₀)*A*(n₀/n)^2) := by gcongr
        _ = _ := by ring

/-! ### Admissible interactions -/

/-- Every admissible interaction satisfies the tail bounds, with a constant proportional to its
envelope at the distance `√n₀`. -/
theorem adm_tail {b s n₀ P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀)
    (h : Adm b s W A P) : SqTail b s n₀ ((4*b^2+exp (5*n₀)) * A √n₀) W := by
  have hn0 : 0 < √n₀ := sqrt_pos.2 (by linarith)
  have hs0 : 0 ≤ s := by linarith
  cases h with
  | pow u h0 h1 =>
    have a := pow_tail (k := b*s) hb hs (by nlinarith) le_rfl hn
    have c := pow_tail (k := s) hb hs le_rfl (by nlinarith) hn
    refine (SqTail.sub_mul hb hs hn h0 a c).mono hs0 ?_
    unfold Apow
    have e1 : 0 < √n₀^(-(b*s)) := rpow_pos_of_pos hn0 _
    have e2 : 0 < √n₀^(-s) := rpow_pos_of_pos hn0 _
    have e3 : 0 < exp (5*n₀) := exp_pos _
    have e4 : 0 ≤ exp (5*n₀)*(√n₀^(-(b*s))+u*√n₀^(-s)) := by positivity
    nlinarith
  | gauss =>
    refine (gauss_tail hb hs hn).mono hs0 ?_
    have : 0 < Wg s √n₀ := exp_pos _
    have : 0 < b^2*Wg s √n₀ := by positivity
    nlinarith

/-- The first two derivatives of an interaction in the distance, from those in the squared
distance. -/
theorem SqTail.deriv_eq {b s n₀ M : ℝ} {W : ℝ → ℝ} (h : SqTail b s n₀ M W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt W (2*t*sqp1 W (t^2)) t ∧
      HasDerivAt (deriv W) (4*t^2*sqp2 W (t^2) + 2*sqp1 W (t^2)) t := by
  have a1 : ∀ x > 0, HasDerivAt W (2*x*sqp1 W (x^2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y ↦ sqp W (y^2)) (sqp1 W (x^2) * (2*x)) x := by
      have h2 := HasDerivAt.comp x (h.d1 (x^2) (by positivity)) (hasDerivAt_pow 2 x)
      simpa [Function.comp_def] using h2
    have h3 : W =ᶠ[𝓝 x] fun y ↦ sqp W (y^2) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp only [sqp, sqrt_sq (le_of_lt hy)]
    convert h1.congr_of_eventuallyEq h3 using 1
    ring
  refine ⟨a1 t ht, ?_⟩
  have h1 : HasDerivAt (fun y ↦ sqp1 W (y^2)) (sqp2 W (t^2) * (2*t)) t := by
    have h2 := HasDerivAt.comp t (h.d2 (t^2) (by positivity)) (hasDerivAt_pow 2 t)
    simpa [Function.comp_def] using h2
  have h2 := ((hasDerivAt_id t).const_mul 2).mul h1
  have h3 : deriv W =ᶠ[𝓝 t] fun y ↦ 2*y*sqp1 W (y^2) := by
    filter_upwards [lt_mem_nhds ht] with y hy using (a1 y hy).deriv
  have h4 := h2.congr_of_eventuallyEq h3
  convert h4 using 1
  simp only [id]
  ring

/-- The first two derivatives of an admissible interaction in the distance. -/
theorem adm_deriv {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P)
    {t : ℝ} (ht : 0 < t) : deriv W t = 2*t*sqp1 W (t^2) ∧
      deriv (deriv W) t = 4*t^2*sqp2 W (t^2) + 2*sqp1 W (t^2) := by
  have h1 := (adm_tail hb hs le_rfl h).deriv_eq ht
  exact ⟨h1.1.deriv, h1.2.deriv⟩

end Crystal.Branch
