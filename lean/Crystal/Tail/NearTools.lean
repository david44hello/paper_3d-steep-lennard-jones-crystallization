-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.DyadicBounds
public import Crystal.Tail.CellAnalysis
public import Crystal.Tail.PureBall
public import Crystal.Branch.ContactCurvature
public import Crystal.Regular.Coercive
public import Crystal.Regular.BandRatios

/-! Bounds for the interaction near the first shells, for large exponents. -/

@[expose] public section
noncomputable section
open Real Metric Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (Adz)

variable {b s P : ℝ} {W A : ℝ → ℝ}

/-- The pressure grows at most linearly in the exponent. -/
theorem adm_P_le (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) : P ≤ 12*b*s := by
  have h2 : √2 ≤ 1.42 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h20 : 0 < √2 := by positivity
  have h1 : (1:ℝ) ≤ √2 := one_le_sqrt.2 (by norm_num)
  cases h with
  | pow u h0 _ =>
    have e1 : √2 ^ (-(b*s)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by nlinarith)
    have e2 : 0 ≤ u*(2+√2 ^ (-s)) := by positivity
    have e3 : b*(2+√2 ^ (-(b*s))) - u*(2+√2 ^ (-s)) ≤ 3*b := by nlinarith
    unfold Ppow
    calc √2*s*(b*(2+√2 ^ (-(b*s))) - u*(2+√2 ^ (-s))) ≤ √2*s*(3*b) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ ≤ 1.42*s*(3*b) := by gcongr
      _ ≤ 12*b*s := by nlinarith [mul_pos (by linarith : 0 < b) hs]
  | gauss =>
    have e1 : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
    unfold Pg
    calc 4*√2*s*(1+exp (-s)) ≤ 4*1.42*s*(1+1) := by gcongr
      _ ≤ 12*1*s := by nlinarith
      _ ≤ 12*b*s := by gcongr

/-- The envelope slightly below a distance `ρ` is at most twice the envelope at `ρ`. -/
theorem env_near {h d ρ : ℝ} (hb : 1 < b) (hs : 0 < s) (hW : Adm b s W A P) (h0 : 0 ≤ h)
    (h1 : h*(b*s) ≤ 1/20) (h2 : h ≤ 1/2) (hρ : 0 < ρ) (hρ2 : ρ ≤ 2) (hd : ρ*(1-h) ≤ d) :
    A d ≤ 2*A ρ := by
  have hd0 : 0 < d := lt_of_lt_of_le (by nlinarith) hd
  have hle : s ≤ b*s := by nlinarith
  cases hW with
  | pow u hu _ =>
    have hx : 0 < d/ρ := by positivity
    have hx1 : 1-h ≤ d/ρ := by rw [le_div_iff₀ hρ]; linarith
    have key : ∀ y, 0 ≤ y → y ≤ b*s → d ^ (-y) ≤ 2*ρ ^ (-y) := fun y hy hy' => by
      have e1 : (d/ρ) ^ (-y) ≤ 2 := rpow_near_upper h0 h2 hx1 hy (by nlinarith)
      have e2 : d ^ (-y) = (d/ρ) ^ (-y)*ρ ^ (-y) := by
        rw [← mul_rpow hx.le hρ.le, div_mul_cancel₀ _ hρ.ne']
      rw [e2]
      exact mul_le_mul_of_nonneg_right e1 (by positivity)
    have e1 := key (b*s) (by positivity) le_rfl
    have e2 := mul_le_mul_of_nonneg_left (key s hs.le hle) hu
    unfold Apow
    linarith
  | gauss =>
    unfold Wg
    have e1 : ρ^2 - 8*h ≤ d^2 := by
      have : (ρ*(1-h))^2 ≤ d^2 := pow_le_pow_left₀ (by nlinarith) hd 2
      nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ 4 - ρ^2), sq_nonneg (ρ*h)]
    have e2 : exp (8*(h*s)) ≤ 2 := by
      have h3 : h*s ≤ 1/20 := le_trans (by gcongr) h1
      calc exp (8*(h*s)) ≤ exp (1/2) := exp_le_exp.2 (by linarith)
        _ ≤ 2 := by
          have := exp_one_lt_d9
          rw [show (1/2:ℝ) = 1*(1/2) by norm_num, exp_mul]
          rw [← sqrt_eq_rpow, sqrt_le_left (by norm_num)]
          linarith
    calc exp (-s*(d^2-1)) ≤ exp (8*(h*s) + -s*(ρ^2-1)) := exp_le_exp.2 (by nlinarith)
      _ = exp (8*(h*s))*exp (-s*(ρ^2-1)) := exp_add _ _
      _ ≤ 2*exp (-s*(ρ^2-1)) := by gcongr

/-! ### Taylor estimates on a half line -/

/-- A function whose derivative is bounded beyond `c` is Lipschitz continuous there. -/
theorem lipschitz_half {f : ℝ → ℝ} {c K x y : ℝ} (hf : ∀ t ≥ c, DifferentiableAt ℝ f t)
    (h1 : ∀ t ≥ c, |deriv f t| ≤ K) (hx : c ≤ x) (hy : c ≤ y) : |f y - f x| ≤ K*|y - x| := by
  have := (convex_Ici c).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := K)
    (fun t ht => hf t ht) (fun t ht => h1 t ht) (x := x) (y := y) hx hy
  simpa only [norm_eq_abs] using this

/-- The Taylor formula of first order for a function whose second derivative is bounded
beyond `c`. -/
theorem taylor_half {f : ℝ → ℝ} {c K x y : ℝ} (hf : ∀ t ≥ c, ContDiffAt ℝ 2 f t)
    (h2 : ∀ t ≥ c, |deriv^[2] f t| ≤ K) (hx : c ≤ x) (hy : c ≤ y) :
    |f y - f x - deriv f x*(y - x)| ≤ K*(y - x)^2 := by
  have hd : ∀ t ≥ c, DifferentiableAt ℝ f t := fun t ht => (hf t ht).differentiableAt (by norm_num)
  have hd' : ∀ t ≥ c, DifferentiableAt ℝ (deriv f) t := fun t ht => by
    have e1 : ContDiffAt ℝ 1 (fderiv ℝ f) t := (hf t ht).fderiv_right (by norm_num)
    have e2 : deriv f = fun x => fderiv ℝ f x 1 := by funext x; simp
    rw [e2]
    exact (e1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hK : 0 ≤ K := (abs_nonneg _).trans (h2 x hx)
  have h3 : ∀ t ≥ c, |deriv f t - deriv f x| ≤ K*|t - x| := fun t ht =>
    lipschitz_half hd' h2 hx ht
  have hsub : ∀ t ∈ uIcc x y, c ≤ t := fun t ht => by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h] at ht; exact hx.trans ht.1
    · rw [uIcc_of_ge h] at ht; exact hy.trans ht.1
  have h4 := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun t => f t - deriv f x*t) (C := K*|y - x|)
    (fun t ht => (hd t (hsub t ht)).sub ((differentiableAt_id).const_mul _)) (fun t ht => by
      have e1 : deriv (fun t => f t - deriv f x*t) t = deriv f t - deriv f x := by
        have := (hd t (hsub t ht)).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv f x))
        rw [mul_one] at this
        exact this.deriv
      rw [e1, norm_eq_abs]
      refine (h3 t (hsub t ht)).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have := abs_sub_left_of_mem_uIcc ht
      exact this) left_mem_uIcc right_mem_uIcc
  rw [norm_eq_abs, norm_eq_abs] at h4
  calc |f y - f x - deriv f x*(y - x)| = |f y - deriv f x*y - (f x - deriv f x*x)| := by
        congr 1; ring
    _ ≤ K*|y - x| * |y - x| := h4
    _ = K*(y - x)^2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ### The bounds used below -/

/-- The bounds of the truncated interaction and of the pressure that are used near a site. -/
structure NearBd (C s : ℝ) (W A : ℝ → ℝ) (P : ℝ) : Prop where
  s1 : 1 ≤ s
  P0 : 0 ≤ P
  P1 : P ≤ C*s
  om : s^2*A (13/10) ≤ 1
  om0 : 0 ≤ s^2*A (13/10)
  low0 : 0 ≤ A (T0-1/16)
  low : s^2*A (T0-1/16) ≤ 1
  mid0 : 0 ≤ A T0
  mid : A T0 ≤ A (T0-1/16)
  d1 : ∀ x ≥ 1, |deriv (W0 W) x| ≤ C*s*A x
  d1' : ∀ x ≥ T0-1/16, |deriv (W0 W) x| ≤ C*s*A (T0-1/16)
  diff : ∀ x > 0, DifferentiableAt ℝ (W0 W) x
  lip : ∀ x ≥ T0-1/16, ∀ y ≥ T0-1/16, |W0 W y - W0 W x| ≤ C*s*A (T0-1/16)*|y - x|
  tay : ∀ x ≥ T0-1/16, ∀ y ≥ T0-1/16,
    |W0 W y - W0 W x - deriv (W0 W) x*(y - x)| ≤ C*(s^2*A (T0-1/16))*(y - x)^2

theorem exists_nearBd (hb : 1 < b) : ∃ C ≥ 1, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    NearBd C s W A P := by
  obtain ⟨C, hC, H⟩ := W0_bounds hb
  have hT := T0_lower
  obtain ⟨s₁, hs₁, h1⟩ := env_small (b := b) (r := 13/10) hb (by norm_num) 2 one_pos
  obtain ⟨s₂, hs₂, h2⟩ := env_small (b := b) (r := T0-1/16) hb (by linarith) 2 one_pos
  refine ⟨max C (12*b), le_max_of_le_right (by linarith), max 1 (max s₁ s₂), by positivity,
    fun s hs W A P h => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs3 : s₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs0 : 0 < s := by linarith
  obtain ⟨H1, H2⟩ := H s hs1 W A P h
  set K := max C (12*b)
  have hK : C ≤ K := le_max_left _ _
  have hlow := (env_pos h (by linarith : 0 < T0-1/16)).le
  have hA : ∀ x ≥ T0-1/16, 0 ≤ A x ∧ A x ≤ A (T0-1/16) := fun x hx =>
    ⟨(env_pos h (by linarith)).le, env_anti hb hs0 h (by linarith) hx⟩
  have hd1 : ∀ x ≥ T0-1/16, |deriv (W0 W) x| ≤ K*s*A (T0-1/16) := fun x hx => by
    have h3 := (H2 x (by linarith)).2.1
    have h4 := hA x hx
    calc _ ≤ C*s*A x := h3
      _ ≤ K*s*A (T0-1/16) := mul_le_mul (by gcongr) h4.2 h4.1 (by positivity)
  have hdiff : ∀ x > 0, DifferentiableAt ℝ (W0 W) x := fun x hx =>
    (H1 x hx).differentiableAt (by norm_num)
  refine ⟨hs1, adm_P_nonneg hs0 h, (adm_P_le hb hs0 h).trans (by gcongr; exact le_max_right _ _),
    h1 s hs2 W A P h, ?_, hlow, h2 s hs3 W A P h, (env_pos h T0_pos).le,
    (hA T0 (by linarith)).2, fun x hx => ?_, hd1, hdiff, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have := (env_pos h (by norm_num : (0:ℝ) < 13/10)).le
    positivity
  · have h4 := (env_pos h (by linarith : 0 < x)).le
    exact (H2 x hx).2.1.trans (by gcongr)
  · exact lipschitz_half (fun t ht => hdiff t (by linarith)) hd1 hx hy
  · refine taylor_half (fun t ht => H1 t (by linarith)) (fun t ht => ?_) hx hy
    have h3 := (H2 t (by linarith)).2.2
    have h4 := hA t ht
    calc _ ≤ C*s^2*A t := h3
      _ ≤ K*s^2*A (T0-1/16) := mul_le_mul (by gcongr) h4.2 h4.1 (by positivity)
      _ = _ := by ring

/-! ### The relaxed crystals -/

/-- A relaxed crystal is close to the unit crystal, and the slope of the interaction at its bond
lengths is close to that at `1`. -/
theorem relx_facts (hb : 1 < b) (C₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ C > 0, ∃ s₀ > 0, ∀ s ≥ s₀,
    ∀ W A P, Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      ‖z - (1,1)‖ ≤ κ ∧ Adz q κ z ∧ ‖z - (1,1)‖ ≤ |C₀| * A T0/s ∧
      (∀ d ≥ T0*(1 - 5*‖z - (1,1)‖), A d ≤ 2*A T0) ∧
      ∀ ℓ, |ℓ - 1| ≤ ‖z - (1,1)‖ → DifferentiableAt ℝ W ℓ ∧
        |deriv W ℓ - deriv W 1| ≤ C*s*A T0 := by
  have hT := T0_lower
  have hcb : 0 < cb b := by unfold cb; positivity
  have hc₀ : 0 ≤ |C₀| := abs_nonneg _
  set δ := min κ (min (cb b) (min (1/10) (1/(100*b)))) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s₁, hs₁, h1⟩ := env_small (b := b) (r := T0) (ε := δ/(|C₀|+1)) hb (by linarith) 0
    (by positivity)
  refine ⟨(4*b^2+6)*(|C₀|+1), by positivity, max 5 s₁, by positivity, fun s hs W A P h q z hz => ?_⟩
  have hs5 : 5 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hA := (env_pos h T0_pos).le
  have hA1 : |C₀| * A T0 ≤ δ := by
    have h3 := h1 s ((le_max_right _ _).trans hs) W A P h
    rw [pow_zero, one_mul, le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hn : ‖z - (1,1)‖ ≤ |C₀| * A T0/s :=
    hz.near.trans (by gcongr; exact le_abs_self _)
  have hns : ‖z - (1,1)‖*s ≤ δ := by
    rw [le_div_iff₀ hs0] at hn; linarith
  have hn0 := norm_nonneg (z - (1,1))
  have hnδ : ‖z - (1,1)‖ ≤ δ := by nlinarith
  have d1 : δ ≤ κ := min_le_left _ _
  have d2 : δ ≤ cb b := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ 1/10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ 1/(100*b) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hz1 : |z.1 - 1| ≤ ‖z - (1,1)‖ := norm_fst_le (z - (1,1))
  have hz2 : |z.2 - 1| ≤ ‖z - (1,1)‖ := norm_snd_le (z - (1,1))
  refine ⟨hnδ.trans d1, ⟨hz1.trans (hnδ.trans d1), hz2.trans (hnδ.trans d1), hz.diag⟩, hn,
    fun d hd => env_near hb hs0 h (by linarith) ?_ (by linarith [hnδ.trans d3]) T0_pos
      (by linarith [T0_upper]) hd,
    fun ℓ hℓ => ?_⟩
  · have h5 : ‖z - (1,1)‖*(b*s) ≤ δ*b := by nlinarith
    have h6 : δ*b ≤ 1/100 := by
      have := mul_le_mul_of_nonneg_right d4 (by linarith : 0 ≤ b)
      refine this.trans (le_of_eq ?_)
      field_simp
    linarith
  · have hcs : ‖z - (1,1)‖ ≤ cb b/s := by rw [le_div_iff₀ hs0]; linarith
    have hball : ∀ t ∈ closedBall (1:ℝ) (cb b/s), 0 < t := fun t ht => by
      rw [mem_closedBall, dist_eq] at ht
      have h7 : cb b/s ≤ 1/40 := (radius_bounds hb hs5).2.1
      linarith [(abs_le.1 (ht.trans h7)).1]
    have hℓm : ℓ ∈ closedBall (1:ℝ) (cb b/s) := by
      rw [mem_closedBall, dist_eq]; exact hℓ.trans hcs
    have h8 := (convex_closedBall (1:ℝ) (cb b/s)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := deriv W) (C := (4*b^2+6)*s^2) (fun t ht => differentiableAt_deriv h (hball t ht))
      (fun t ht => by
        rw [mem_closedBall, dist_eq] at ht
        have h9 := curvature hb hs5 h ht
        rw [norm_eq_abs, abs_le]
        have h10 : 0 ≤ min (b*(b-1)/2) 1*s^2 := by
          have : 0 ≤ min (b*(b-1)/2) 1 := le_min (by nlinarith) zero_le_one
          positivity
        have h11 : deriv (deriv W) t = deriv^[2] W t := rfl
        rw [h11]
        constructor
        · nlinarith [sq_nonneg s, sq_nonneg b]
        · exact h9.2.1)
      (mem_closedBall_self (by positivity)) hℓm
    rw [norm_eq_abs, norm_eq_abs] at h8
    refine ⟨(adm_contDiffAt h (hball ℓ hℓm) (m := 1)).differentiableAt (by norm_num), h8.trans ?_⟩
    have h12 : |ℓ - 1| ≤ |C₀| * A T0/s := hℓ.trans hn
    calc (4*b^2+6)*s^2*|ℓ - 1| ≤ (4*b^2+6)*s^2*(|C₀| * A T0/s) := by gcongr
      _ = (4*b^2+6)*(|C₀|)*s*A T0 := by field_simp
      _ ≤ (4*b^2+6)*(|C₀|+1)*s*A T0 := by gcongr; linarith

end Crystal.Tail
