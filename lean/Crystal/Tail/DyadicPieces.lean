-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Branch.EnvelopeDecay
public import Crystal.Regular.IdealSum

/-! The dyadic pieces of the tail: supports, sums, smoothness and derivative bounds. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-! ### The dyadic scales and the cutoffs -/

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem two_le_dy (n : ℕ) : 2 ≤ dy n := by
  unfold dy
  have : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

theorem sqrt_six_bounds : 2.449 < √6 ∧ √6 < 2.45 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

theorem eta0_pos : 0 < eta0 := by norm_num [eta0]

theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := by
  unfold chi; linarith [smoothTransition.le_one ((t - √6 - 2*eta0)/eta0)]

theorem chi_le_one (t : ℝ) : chi t ≤ 1 := by
  unfold chi; linarith [smoothTransition.nonneg ((t - √6 - 2*eta0)/eta0)]

/-- The cutoff is `1` up to `√6 + 2 η₀`. -/
theorem chi_of_le {t : ℝ} (h : t ≤ √6 + 2*eta0) : chi t = 1 := by
  unfold chi
  rw [smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) eta0_pos.le

/-- The cutoff is `0` from `√6 + 3 η₀` on. -/
theorem chi_of_ge {t : ℝ} (h : √6 + 3*eta0 ≤ t) : chi t = 0 := by
  unfold chi
  rw [smoothTransition.one_of_one_le, sub_self]
  rw [one_le_div eta0_pos]
  linarith

/-- The two parts of the interaction add up to the interaction. -/
theorem W0_add_Winf (W : ℝ → ℝ) (t : ℝ) : W0 W t + Winf W t = W t := by
  unfold W0 Winf; ring

theorem W0_of_ge (W : ℝ → ℝ) {t : ℝ} (h : √6 + 3*eta0 ≤ t) : W0 W t = 0 := by
  rw [W0, chi_of_ge h, zero_mul]

theorem W0_of_le (W : ℝ → ℝ) {t : ℝ} (h : t ≤ √6 + 2*eta0) : W0 W t = W t := by
  rw [W0, chi_of_le h, one_mul]

theorem Winf_of_le (W : ℝ → ℝ) {t : ℝ} (h : t ≤ √6 + 2*eta0) : Winf W t = 0 := by
  rw [Winf, chi_of_le h, sub_self, zero_mul]

theorem abs_W0_le (W : ℝ → ℝ) (t : ℝ) : |W0 W t| ≤ |W t| := by
  rw [W0, abs_mul, abs_of_nonneg (chi_nonneg t)]
  exact mul_le_of_le_one_left (abs_nonneg _) (chi_le_one t)

theorem abs_Winf_le (W : ℝ → ℝ) (t : ℝ) : |Winf W t| ≤ |W t| := by
  rw [Winf, abs_mul, abs_of_nonneg (by linarith [chi_le_one t])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [chi_nonneg t])

theorem psi_of_le {t : ℝ} (h : t ≤ 1) : psi t = 1 := by
  unfold psi; rw [smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem psi_of_ge {t : ℝ} (h : 2 ≤ t) : psi t = 0 := by
  unfold psi; rw [smoothTransition.one_of_one_le (by linarith), sub_self]

theorem psi_anti : Antitone psi := fun x y h => by
  unfold psi
  linarith [smoothTransition.monotone (show x - 1 ≤ y - 1 by linarith)]

/-- The dyadic bracket is nonnegative at nonnegative arguments. -/
theorem bracket_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ psi (t/dy n) - psi (2*t/dy n) := by
  have h : t/dy n ≤ 2*t/dy n := by
    have := dy_pos n
    gcongr
    linarith
  linarith [psi_anti h]

theorem bracket_of_le {t : ℝ} {n : ℕ} (h : t ≤ dy n/2) : psi (t/dy n) - psi (2*t/dy n) = 0 := by
  have hD := dy_pos n
  rw [psi_of_le, psi_of_le, sub_self]
  · rw [div_le_one hD]; linarith
  · rw [div_le_one hD]; linarith

theorem bracket_of_ge {t : ℝ} {n : ℕ} (h : 2*dy n ≤ t) :
    psi (t/dy n) - psi (2*t/dy n) = 0 := by
  have hD := dy_pos n
  rw [psi_of_ge, psi_of_ge, sub_self]
  · rw [le_div_iff₀ hD]; linarith
  · rw [le_div_iff₀ hD]; linarith

/-- The dyadic brackets telescope to `1` at every argument from `2` on. -/
theorem bracket_hasSum {t : ℝ} (ht : 2 ≤ t) :
    HasSum (fun n => psi (t/dy n) - psi (2*t/dy n)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => bracket_nonneg (by linarith) n]
  have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, (psi (t/dy n) - psi (2*t/dy n)) = psi (t/2^N) := by
    intro N
    have h2 : ∀ n : ℕ, psi (t/dy n) - psi (2*t/dy n) = psi (t/2^(n+1)) - psi (t/2^n) := by
      intro n
      have : 2*t/dy n = t/2^n := by
        unfold dy
        rw [pow_succ]
        field_simp
      rw [this, dy]
    rw [Finset.sum_congr rfl fun n _ => h2 n, Finset.sum_range_sub fun n => psi (t/2^n)]
    rw [pow_zero, div_one, psi_of_ge ht, sub_zero]
  simp only [h1]
  have h3 : Tendsto (fun N : ℕ => t/2^N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h3.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))] with N hN
  exact (psi_of_le hN).symm

/-! ### Supports and sums -/

/-- A dyadic piece vanishes unless the distance is comparable to its scale and beyond the shell at
`√6`. -/
theorem WD_support {W : ℝ → ℝ} {n : ℕ} {t : ℝ} (h : WD W n t ≠ 0) :
    dy n/2 < t ∧ t < 2*dy n ∧ √6 + 2*eta0 < t := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> refine h ?_ <;> unfold WD
  · rw [bracket_of_le (not_lt.1 hc), mul_zero]
  · rw [bracket_of_ge (not_lt.1 hc), mul_zero]
  · rw [Winf_of_le W (not_lt.1 hc), zero_mul]

theorem WD_of_ge (W : ℝ → ℝ) {n : ℕ} {t : ℝ} (h : 2*dy n ≤ t) : WD W n t = 0 := by
  by_contra hc; exact absurd (WD_support hc).2.1 (not_lt.2 h)

/-- The dyadic pieces add up to the tail of the interaction, also in absolute value. -/
theorem WD_sum (W : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n => WD W n t) (Winf W t) ∧ HasSum (fun n => |WD W n t|) |Winf W t| := by
  by_cases h : t ≤ √6 + 2*eta0
  · simp only [WD, Winf_of_le W h, zero_mul, abs_zero]
    exact ⟨hasSum_zero, hasSum_zero⟩
  · have ht : 2 ≤ t := by linarith [sqrt_six_bounds.1, eta0_pos]
    have h1 := bracket_hasSum ht
    constructor
    · simpa [WD] using h1.mul_left (Winf W t)
    · have h2 := h1.mul_left |Winf W t|
      rw [mul_one] at h2
      refine h2.congr_fun ?_
      intro n
      rw [WD, abs_mul, abs_of_nonneg (bracket_nonneg (by linarith) n)]

/-! ### Functions with bounded derivatives up to the second order -/

/-- A twice continuously differentiable function with bounds for the function and its first two
derivatives. -/
structure BD (f : ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  b0 : ∀ t, |f t| ≤ c₀
  b1 : ∀ t, |deriv f t| ≤ c₁
  b2 : ∀ t, |deriv^[2] f t| ≤ c₂

/-- The first two derivatives of a product. -/
theorem deriv_two_mul {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    deriv (fun x => f x*g x) t = deriv f t*g t + f t*deriv g t ∧
    deriv^[2] (fun x => f x*g x) t =
      deriv^[2] f t*g t + 2*(deriv f t*deriv g t) + f t*deriv^[2] g t := by
  have ev : ∀ {h : ℝ → ℝ}, ContDiffAt ℝ 2 h t → ∀ᶠ x in 𝓝 t, HasDerivAt h (deriv h x) x := by
    intro h hh
    filter_upwards [hh.eventually (by simp)] with x hx
    exact (hx.differentiableAt (by norm_num)).hasDerivAt
  have d2 : ∀ {h : ℝ → ℝ}, ContDiffAt ℝ 2 h t → HasDerivAt (deriv h) (deriv^[2] h t) t := by
    intro h hh
    have h1 : ContDiffAt ℝ 1 (deriv h) t := by
      have h2 : ContDiffAt ℝ 1 (fderiv ℝ h) t := hh.fderiv_right (m := 1) (by norm_num)
      exact h2.clm_apply contDiffAt_const
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have e1 : deriv (fun x => f x*g x) =ᶠ[𝓝 t] fun x => deriv f x*g x + f x*deriv g x := by
    filter_upwards [ev hf, ev hg] with x h1 h2
    exact (h1.mul h2).deriv
  refine ⟨e1.self_of_nhds, ?_⟩
  have h3 := ((d2 hf).mul (ev hg).self_of_nhds).add ((ev hf).self_of_nhds.mul (d2 hg))
  have h4 := (h3.congr_of_eventuallyEq e1).deriv
  change deriv (deriv fun x => f x*g x) t = _
  rw [h4]
  ring

/-- Bounds for the first two derivatives of a product at one point. -/
theorem product_bounds {f g : ℝ → ℝ} {t c₀ c₁ c₂ m₀ m₁ m₂ : ℝ} (hf : BD f c₀ c₁ c₂)
    (hg : ContDiffAt ℝ 2 g t) (h0 : |g t| ≤ m₀) (h1 : |deriv g t| ≤ m₁)
    (h2 : |deriv^[2] g t| ≤ m₂) :
    |f t*g t| ≤ c₀*m₀ ∧ |deriv (fun x => f x*g x) t| ≤ c₁*m₀ + c₀*m₁ ∧
      |deriv^[2] (fun x => f x*g x) t| ≤ c₂*m₀ + 2*(c₁*m₁) + c₀*m₂ := by
  obtain ⟨e1, e2⟩ := deriv_two_mul hf.smooth.contDiffAt hg
  have key : ∀ {x y a b : ℝ}, |x| ≤ a → |y| ≤ b → |x*y| ≤ a*b := by
    intro x y a b hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [e1, e2]
  refine ⟨key (hf.b0 t) h0, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (key (hf.b1 t) h0) (key (hf.b0 t) h1))
  · refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (key (hf.b2 t) h0) ?_)
      (key (hf.b0 t) h2))
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (key (hf.b1 t) h1) (by norm_num)

theorem BD.mul {f g : ℝ → ℝ} {c₀ c₁ c₂ m₀ m₁ m₂ : ℝ} (hf : BD f c₀ c₁ c₂) (hg : BD g m₀ m₁ m₂) :
    BD (fun x => f x*g x) (c₀*m₀) (c₁*m₀ + c₀*m₁) (c₂*m₀ + 2*(c₁*m₁) + c₀*m₂) :=
  have h t := product_bounds hf (hg.smooth.contDiffAt (x := t)) (hg.b0 t) (hg.b1 t) (hg.b2 t)
  ⟨hf.smooth.mul hg.smooth, fun t => (h t).1, fun t => (h t).2.1, fun t => (h t).2.2⟩

theorem BD.sub {f g : ℝ → ℝ} {c₀ c₁ c₂ m₀ m₁ m₂ a : ℝ} (hf : BD f c₀ c₁ c₂) (hg : BD g m₀ m₁ m₂)
    (ha : ∀ t, |f t - g t| ≤ a) : BD (fun x => f x - g x) a (c₁+m₁) (c₂+m₂) := by
  have d1 : ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → Differentiable ℝ h := fun hh =>
    hh.differentiable (by norm_num)
  have d2 : ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → Differentiable ℝ (deriv h) := fun hh =>
    (hh.iterate_deriv' 1 1).differentiable (by norm_num)
  have e1 : deriv (fun x => f x - g x) = fun x => deriv f x - deriv g x := by
    funext x
    exact deriv_fun_sub (d1 hf.smooth x) (d1 hg.smooth x)
  refine ⟨hf.smooth.sub hg.smooth, ha, fun t => ?_, fun t => ?_⟩
  · rw [e1]
    exact (abs_sub _ _).trans (add_le_add (hf.b1 t) (hg.b1 t))
  · change |deriv (deriv fun x => f x - g x) t| ≤ _
    rw [e1, deriv_fun_sub (d2 hf.smooth t) (d2 hg.smooth t)]
    exact (abs_sub _ _).trans (add_le_add (hf.b2 t) (hg.b2 t))

/-- An affine change of variables. -/
theorem BD.comp_affine {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hf : BD f c₀ c₁ c₂) (a d : ℝ) :
    BD (fun x => f (a*x+d)) c₀ (|a| * c₁) (a^2*c₂) := by
  have d1 : Differentiable ℝ f := hf.smooth.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv f) := (hf.smooth.iterate_deriv' 1 1).differentiable (by norm_num)
  have key : ∀ {h : ℝ → ℝ}, Differentiable ℝ h → ∀ x,
      HasDerivAt (fun x => h (a*x+d)) (a*deriv h (a*x+d)) x := by
    intro h hh x
    have h1 : HasDerivAt (fun x => a*x+d) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const d
    have h2 := (hh (a*x+d)).hasDerivAt.comp x h1
    rw [mul_comm] at h2
    exact h2
  have e1 : deriv (fun x => f (a*x+d)) = fun x => a*deriv f (a*x+d) :=
    funext fun x => (key d1 x).deriv
  refine ⟨hf.smooth.comp (by fun_prop), fun t => hf.b0 _, fun t => ?_, fun t => ?_⟩
  · rw [e1, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.b1 _) (abs_nonneg _)
  · change |deriv (deriv fun x => f (a*x+d)) t| ≤ _
    rw [e1, ((key d2 t).const_mul a).deriv, ← mul_assoc, abs_mul, ← sq, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_mul_of_nonneg_left (hf.b2 _) (sq_nonneg a)

/-- The smooth transition has bounded first and second derivatives. -/
theorem smoothTransition_BD : ∃ c ≥ 1, BD smoothTransition 1 c c := by
  have hs : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  have key : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x < 0 → g x = 0) → (∀ x, 1 < x → g x = 0) →
      ∃ c, ∀ x, |g x| ≤ c := by
    intro g hg h0 h1
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max c 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (hc x hx).trans (le_max_left _ _)
    · have : g x = 0 := by
        rcases lt_or_ge x 0 with h | h
        · exact h0 x h
        · exact h1 x (not_le.1 fun h' => hx ⟨h, h'⟩)
      rw [this, abs_zero]
      exact le_max_right _ _
  have z0 : ∀ x : ℝ, x < 0 → smoothTransition =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [gt_mem_nhds hx] with y hy using smoothTransition.zero_of_nonpos hy.le
  have z1 : ∀ x : ℝ, 1 < x → smoothTransition =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [lt_mem_nhds hx] with y hy using smoothTransition.one_of_one_le hy.le
  have dz : ∀ {x a : ℝ}, smoothTransition =ᶠ[𝓝 x] (fun _ => a) →
      deriv smoothTransition =ᶠ[𝓝 x] fun _ => 0 := fun {x a} h => by
    have := h.deriv
    simpa using this
  obtain ⟨c1, h1⟩ := key (deriv smoothTransition) (hs.continuous_deriv (by norm_num))
    (fun x hx => (dz (z0 x hx)).self_of_nhds) (fun x hx => (dz (z1 x hx)).self_of_nhds)
  obtain ⟨c2, h2⟩ := key (deriv^[2] smoothTransition) (hs.iterate_deriv' 0 2).continuous
    (fun x hx => by
      change deriv (deriv smoothTransition) x = 0
      rw [(dz (z0 x hx)).deriv_eq]; simp)
    (fun x hx => by
      change deriv (deriv smoothTransition) x = 0
      rw [(dz (z1 x hx)).deriv_eq]; simp)
  refine ⟨max 1 (max c1 c2), le_max_left _ _, hs, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [abs_of_nonneg (smoothTransition.nonneg t)]
    exact smoothTransition.le_one t
  · exact (h1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 t).trans ((le_max_right _ _).trans (le_max_right _ _))

end Crystal.Tail
