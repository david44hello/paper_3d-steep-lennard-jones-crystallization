-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.DyadicPieces

/-! Bounds for the dyadic pieces and for the truncated interaction in terms of the envelope. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-! ### The interaction and its derivatives -/

/-- An admissible interaction is smooth at positive distances. -/
theorem adm_contDiffAt {b s P t : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (ht : 0 < t)
    {m : WithTop ℕ∞} : ContDiffAt ℝ m W t := by
  cases h with
  | pow u h0 h1 =>
    unfold Wpow
    exact (contDiffAt_rpow_const_of_ne ht.ne').sub
      (contDiffAt_const.mul (contDiffAt_rpow_const_of_ne ht.ne'))
  | gauss =>
    have : ContDiff ℝ m (Wg s) := by unfold Wg; fun_prop
    exact this.contDiffAt

/-- The first two derivatives of an admissible interaction in terms of the envelope. -/
theorem adm_deriv_bounds {b s P t : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 1 ≤ s)
    (h : Adm b s W A P) (ht : 1 ≤ t) :
    |deriv W t| ≤ 2*b*s*(1+t)*A t ∧ |deriv^[2] W t| ≤ 6*b^2*s^2*(1+t)^2*A t := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  have hbs : 1 ≤ b*s := by nlinarith
  cases h with
  | pow u h0 h1 =>
    obtain ⟨e1, e2, -⟩ := Wpow_deriv b s u t ht0
    rw [e1, e2]
    have hp : ∀ {x y : ℝ}, y ≤ x → t^(-x) ≤ t^(-y) := fun hxy =>
      rpow_le_rpow_of_exponent_le ht (by linarith)
    have p0 : ∀ x : ℝ, 0 < t^x := fun x => rpow_pos_of_pos ht0 x
    have a1 := hp (show b*s ≤ b*s+1 by linarith)
    have a2 := hp (show b*s ≤ b*s+2 by linarith)
    have c1 := hp (show s ≤ s+1 by linarith)
    have c2 := hp (show s ≤ s+2 by linarith)
    set X := t^(-(b*s))
    set Y := t^(-s)
    have hX : 0 < X := p0 _
    have hY : 0 < Y := p0 _
    have hA : 0 ≤ X + u*Y := by positivity
    constructor
    · have k1 : |-(b*s)*t^(-(b*s+1)) + u*s*t^(-(s+1))| ≤ b*s*(X + u*Y) := by
        have q1 : b*s*t^(-(b*s+1)) ≤ b*s*X := by gcongr
        have q2 : u*s*t^(-(s+1)) ≤ u*s*Y := by gcongr
        have q3 : u*s*Y ≤ b*s*(u*Y) := by
          have : 0 ≤ (b-1)*(s*(u*Y)) := mul_nonneg (by linarith) (by positivity)
          linarith
        have r1 : 0 ≤ b*s*t^(-(b*s+1)) := by have := p0 (-(b*s+1)); positivity
        have r2 : 0 ≤ u*s*t^(-(s+1)) := by have := p0 (-(s+1)); positivity
        rw [abs_le]
        constructor
        · nlinarith [mul_nonneg (mul_nonneg hb0.le hs0.le) (mul_nonneg h0 hY.le)]
        · nlinarith [mul_nonneg (mul_nonneg hb0.le hs0.le) hX.le]
      refine k1.trans ?_
      unfold Apow
      refine mul_le_mul_of_nonneg_right ?_ hA
      nlinarith [mul_pos hb0 hs0]
    · have k1 : |b*s*(b*s+1)*t^(-(b*s+2)) - u*s*(s+1)*t^(-(s+2))| ≤ 2*(b*s)^2*(X + u*Y) := by
        have q1 : b*s*(b*s+1)*t^(-(b*s+2)) ≤ b*s*(b*s+1)*X := by gcongr
        have q2 : u*s*(s+1)*t^(-(s+2)) ≤ u*s*(s+1)*Y := by gcongr
        have q3 : b*s*(b*s+1)*X ≤ 2*(b*s)^2*X := by
          refine mul_le_mul_of_nonneg_right ?_ hX.le
          nlinarith
        have q4 : u*s*(s+1)*Y ≤ 2*(b*s)^2*(u*Y) := by
          have h2 : s*(s+1) ≤ 2*(b*s)^2 := by
            have : s ≤ b*s := by nlinarith
            nlinarith
          have := mul_le_mul_of_nonneg_right h2 (mul_nonneg h0 hY.le)
          linarith
        have r1 : 0 ≤ b*s*(b*s+1)*t^(-(b*s+2)) := by have := p0 (-(b*s+2)); positivity
        have r2 : 0 ≤ u*s*(s+1)*t^(-(s+2)) := by have := p0 (-(s+2)); positivity
        have r3 : 0 ≤ 2*(b*s)^2*X := by positivity
        have r4 : 0 ≤ 2*(b*s)^2*(u*Y) := by positivity
        rw [abs_le]
        constructor <;> linarith
      refine k1.trans ?_
      unfold Apow
      refine mul_le_mul_of_nonneg_right ?_ hA
      have h3 : 0 ≤ (b*s)^2 := by positivity
      have h4 : 1 ≤ (1+t)^2 := by nlinarith
      nlinarith
  | gauss =>
    obtain ⟨e1, e2, -⟩ := Wg_deriv s t ht0
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos (show 0 < Wg s t from exp_pos _)]
    have hW : 0 ≤ Wg s t := (exp_pos _).le
    have hst : 0 < s*t := by positivity
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hW
      rw [abs_neg, abs_of_pos (by positivity)]
      nlinarith [mul_pos hb0 hs0, mul_pos (sub_pos.2 hb) hst]
    · refine mul_le_mul_of_nonneg_right ?_ hW
      have h1 : (s*t)^2 ≤ (b*s*(1+t))^2 := by
        refine pow_le_pow_left₀ hst.le ?_ 2
        nlinarith [mul_pos hb0 hs0, mul_pos (sub_pos.2 hb) hst]
      have h2 : s ≤ (b*s*(1+t))^2 := by
        have h3 : s ≤ b*s*(1+t) := by nlinarith [mul_pos hb0 hs0]
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith

/-! ### The cutoffs have bounded derivatives -/

theorem BD.mono {f : ℝ → ℝ} {c₀ c₁ c₂ m₀ m₁ m₂ : ℝ} (hf : BD f c₀ c₁ c₂) (h0 : c₀ ≤ m₀)
    (h1 : c₁ ≤ m₁) (h2 : c₂ ≤ m₂) : BD f m₀ m₁ m₂ :=
  ⟨hf.smooth, fun t => (hf.b0 t).trans h0, fun t => (hf.b1 t).trans h1,
    fun t => (hf.b2 t).trans h2⟩

/-- The rising part of the cutoff. -/
def rise (t : ℝ) : ℝ := 1 - chi t
/-- The factor that turns the interaction into its dyadic piece. -/
def kap (n : ℕ) (t : ℝ) : ℝ := rise t * (psi (t/dy n) - psi (2*t/dy n))

theorem WD_eq (W : ℝ → ℝ) (n : ℕ) : WD W n = fun t => kap n t * W t := by
  funext t; unfold WD Winf kap rise; ring

theorem rise_BD {c : ℝ} (hc : BD smoothTransition 1 c c) : BD rise 1 (50*c) (2500*c) := by
  have h := hc.comp_affine 50 (-(50*(√6 + 2*eta0)))
  have e : rise = fun x => smoothTransition (50*x + -(50*(√6 + 2*eta0))) := by
    funext x
    unfold rise chi
    rw [sub_sub_cancel]
    congr 1
    unfold eta0
    ring
  rw [e]
  refine h.mono le_rfl ?_ ?_ <;> norm_num

theorem chi_BD {c : ℝ} (hc : BD smoothTransition 1 c c) : BD chi 1 (50*c) (2500*c) := by
  have h1 : BD (fun _ : ℝ => (1:ℝ)) 1 0 0 :=
    ⟨contDiff_const, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  have h2 := h1.sub (rise_BD hc) (a := 1) (fun t => by
    unfold rise
    rw [sub_sub_cancel, abs_of_nonneg (chi_nonneg t)]
    exact chi_le_one t)
  have e : chi = fun x => 1 - rise x := by funext x; unfold rise; ring
  rw [e]
  exact h2.mono le_rfl (by linarith) (by linarith)

theorem bracket_BD {c : ℝ} (hc1 : 1 ≤ c) (hc : BD smoothTransition 1 c c) (n : ℕ) :
    BD (fun t => psi (t/dy n) - psi (2*t/dy n)) 1 (2*c) (2*c) := by
  have hD := two_le_dy n
  have hD0 := dy_pos n
  have h1 := (hc.comp_affine (2/dy n) (-1)).sub (hc.comp_affine (1/dy n) (-1)) (a := 1)
    (fun t => by
      have p1 := smoothTransition.nonneg (2/dy n*t + -1)
      have p2 := smoothTransition.nonneg (1/dy n*t + -1)
      have p3 := smoothTransition.le_one (2/dy n*t + -1)
      have p4 := smoothTransition.le_one (1/dy n*t + -1)
      rw [abs_le]
      constructor <;> linarith)
  have e : (fun t => psi (t/dy n) - psi (2*t/dy n)) = fun t =>
      smoothTransition (2/dy n*t + -1) - smoothTransition (1/dy n*t + -1) := by
    funext t
    unfold psi
    rw [show 2/dy n*t + -1 = 2*t/dy n - 1 by ring, show 1/dy n*t + -1 = t/dy n - 1 by ring]
    ring
  rw [e]
  have q1 : 2/dy n ≤ 1 := by rw [div_le_one hD0]; exact hD
  have q2 : 1/dy n ≤ 1 := by rw [div_le_one hD0]; linarith
  have q3 : 0 ≤ 2/dy n := by positivity
  have q4 : 0 ≤ 1/dy n := by positivity
  refine h1.mono le_rfl ?_ ?_
  · rw [abs_of_nonneg q3, abs_of_nonneg q4]
    nlinarith
  · have q5 : (2/dy n)^2 ≤ 1 := pow_le_one₀ q3 q1
    have q6 : (1/dy n)^2 ≤ 1 := pow_le_one₀ q4 q2
    nlinarith

theorem kap_BD {c : ℝ} (hc1 : 1 ≤ c) (hc : BD smoothTransition 1 c c) (n : ℕ) :
    BD (kap n) 1 (52*c) (2502*c + 200*c^2) := by
  have h := (rise_BD hc).mul (bracket_BD hc1 hc n)
  exact h.mono (by linarith) (by linarith) (by nlinarith)

/-! ### Bounds for the pieces -/

/-- Derivatives vanish where a function vanishes nearby. -/
theorem derivs_of_eventually_zero {f : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] fun _ => 0) :
    f t = 0 ∧ deriv f t = 0 ∧ deriv^[2] f t = 0 := by
  have h1 : deriv f =ᶠ[𝓝 t] fun _ => 0 := by simpa using h.deriv
  refine ⟨h.self_of_nhds, h1.self_of_nhds, ?_⟩
  change deriv (deriv f) t = 0
  rw [h1.deriv_eq]
  simp

/-- A dyadic piece vanishes near each distance outside its closed support. -/
theorem WD_eventually_zero (W : ℝ → ℝ) (n : ℕ) {t : ℝ}
    (h : t < √6 + 2*eta0 ∨ t < dy n/2 ∨ 2*dy n < t) : WD W n =ᶠ[𝓝 t] fun _ => 0 := by
  have key : ∀ x, x ≤ √6 + 2*eta0 ∨ x ≤ dy n/2 ∨ 2*dy n ≤ x → WD W n x = 0 := by
    intro x hx
    by_contra hc
    obtain ⟨h1, h2, h3⟩ := WD_support hc
    rcases hx with hx | hx | hx <;> linarith
  rcases h with h | h | h
  · filter_upwards [gt_mem_nhds h] with x hx using key x (Or.inl hx.le)
  · filter_upwards [gt_mem_nhds h] with x hx using key x (Or.inr (Or.inl hx.le))
  · filter_upwards [lt_mem_nhds h] with x hx using key x (Or.inr (Or.inr hx.le))

/-- The size `mD` is nonnegative. -/
theorem mD_nonneg {b s P : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (n : ℕ) : 0 ≤ mD A s n := by
  unfold mD
  have h1 : 0 < max (√6+eta0) (dy n/2) :=
    lt_max_of_lt_left (by linarith [sqrt_six_bounds.1, eta0_pos])
  have h2 := (Crystal.Branch.env_pos h h1).le
  have h3 := dy_pos n
  positivity

/-- Each dyadic piece is twice continuously differentiable, and it is bounded together with its
first two derivatives by its size `mD`, uniformly over the admissible interactions. -/
theorem WD_bounds {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P → ∀ n,
    ContDiff ℝ 2 (WD W n) ∧ ∀ t, |WD W n t| ≤ C*mD A s n ∧ |deriv (WD W n) t| ≤ C*mD A s n ∧
      |deriv^[2] (WD W n) t| ≤ C*mD A s n := by
  obtain ⟨c, hc1, hc⟩ := smoothTransition_BD
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  set K1 := 52*c
  set K2 := 2502*c + 200*c^2
  have hK1 : 0 < K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  refine ⟨1 + K1 + K2 + 4*b + 8*b*K1 + 24*b^2, by positivity, ?_⟩
  intro s hs W A P h n
  have hs0 : 0 < s := by linarith
  have hκ := kap_BD hc1 hc n
  have hr := sqrt_six_bounds.1
  have he := eta0_pos
  have hD := two_le_dy n
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < √6 + 2*eta0
    · exact contDiffAt_const.congr_of_eventuallyEq (WD_eventually_zero W n (Or.inl ht))
    · rw [WD_eq]
      exact hκ.smooth.contDiffAt.mul (adm_contDiffAt h (by linarith))
  · intro t
    have hm := mD_nonneg h n
    by_cases ht : t < √6 + 2*eta0 ∨ t < dy n/2 ∨ 2*dy n < t
    · obtain ⟨z0, z1, z2⟩ := derivs_of_eventually_zero (WD_eventually_zero W n ht)
      rw [z0, z1, z2, abs_zero]
      have : 0 ≤ (1 + K1 + K2 + 4*b + 8*b*K1 + 24*b^2)*mD A s n := by positivity
      exact ⟨this, this, this⟩
    · push Not at ht
      obtain ⟨t1, t2, t3⟩ := ht
      have ht1 : 1 ≤ t := by linarith
      set L := max (√6+eta0) (dy n/2) with hL
      have hL0 : 0 < L := lt_max_of_lt_left (by linarith)
      have hLt : L ≤ t := max_le (by linarith) t2
      have hAt : A t ≤ A L := Crystal.Regular.env_anti hb hs0 h hL0 hLt
      have hA0 : 0 ≤ A L := (Crystal.Branch.env_pos h hL0).le
      have hAt0 : 0 ≤ A t := (Crystal.Branch.env_pos h (by linarith)).le
      obtain ⟨w1, w2⟩ := adm_deriv_bounds hb hs h ht1
      have w0 := (Crystal.Branch.abs_le_env h (show 0 < t by linarith)).trans hAt
      set E := 1 + dy n with hE
      have hE1 : 1 ≤ E := by linarith
      have hEt : 1 + t ≤ 2*E := by linarith
      have w1' : |deriv W t| ≤ 4*b*s*E*A L := by
        refine w1.trans ?_
        calc 2*b*s*(1+t)*A t ≤ 2*b*s*(2*E)*A L := by gcongr
          _ = _ := by ring
      have w2' : |deriv^[2] W t| ≤ 24*b^2*s^2*E^2*A L := by
        refine w2.trans ?_
        calc 6*b^2*s^2*(1+t)^2*A t ≤ 6*b^2*s^2*(2*E)^2*A L := by gcongr
          _ = _ := by ring
      obtain ⟨p0, p1, p2⟩ := product_bounds hκ (adm_contDiffAt h (by linarith)) w0 w1' w2'
      rw [WD_eq]
      have hX : mD A s n = s^2*E^4*A L := rfl
      have x2 : s*E ≤ s^2*E^4 := by
        have h1 : s ≤ s^2 := by nlinarith
        have h2 : E ≤ E^4 := le_self_pow₀ hE1 (by norm_num)
        gcongr
      have x3 : s^2*E^2 ≤ s^2*E^4 := by
        have : E^2 ≤ E^4 := pow_le_pow_right₀ hE1 (by norm_num)
        gcongr
      have x1 : 1 ≤ s^2*E^4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) (one_le_pow₀ hE1)
      rw [hX]
      set X := s^2*E^4
      have hX0 : 0 ≤ X := by linarith
      have y1 : A L ≤ X*A L := le_mul_of_one_le_left hA0 x1
      have y2 : s*E*A L ≤ X*A L := mul_le_mul_of_nonneg_right x2 hA0
      have y3 : s^2*E^2*A L ≤ X*A L := mul_le_mul_of_nonneg_right x3 hA0
      have y0 : 0 ≤ X*A L := by positivity
      set Y := X*A L
      have goal_le : ∀ v, v ≤ (1 + K1 + K2 + 4*b + 8*b*K1 + 24*b^2)*Y →
          v ≤ (1 + K1 + K2 + 4*b + 8*b*K1 + 24*b^2)*(X*A L) := fun _ h => h
      have n1 : 0 ≤ K1*Y := by positivity
      have n2 : 0 ≤ K2*Y := by positivity
      have n3 : 0 ≤ b*Y := by positivity
      have n4 : 0 ≤ b*K1*Y := by positivity
      have n5 : 0 ≤ b^2*Y := by positivity
      refine ⟨p0.trans ?_, p1.trans ?_, p2.trans ?_⟩
      · linarith
      · have m1 := mul_le_mul_of_nonneg_left y1 hK1.le
        have m2 := mul_le_mul_of_nonneg_left y2 (show 0 ≤ 4*b by positivity)
        linarith
      · have m1 := mul_le_mul_of_nonneg_left y1 hK2.le
        have m2 := mul_le_mul_of_nonneg_left y2 (show 0 ≤ 8*b*K1 by positivity)
        have m3 := mul_le_mul_of_nonneg_left y3 (show 0 ≤ 24*b^2 by positivity)
        linarith

/-- The truncated interaction is twice continuously differentiable at positive distances, and from
distance `1` on it is bounded, together with its first two derivatives, by the envelope. -/
theorem W0_bounds {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    (∀ t > 0, ContDiffAt ℝ 2 (W0 W) t) ∧ ∀ t ≥ 1, |W0 W t| ≤ A t ∧
      |deriv (W0 W) t| ≤ C*s*A t ∧ |deriv^[2] (W0 W) t| ≤ C*s^2*A t := by
  obtain ⟨c, hc1, hc⟩ := smoothTransition_BD
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hχ := chi_BD hc
  refine ⟨2500*c + 800*b*c + 96*b^2 + 8*b, by positivity, ?_⟩
  intro s hs W A P h
  have hs0 : 0 < s := by linarith
  have e : W0 W = fun t => chi t * W t := rfl
  refine ⟨fun t ht => hχ.smooth.contDiffAt.mul (adm_contDiffAt h ht), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hA := (Crystal.Branch.env_pos h ht0).le
  refine ⟨(abs_W0_le W t).trans (Crystal.Branch.abs_le_env h ht0), ?_⟩
  by_cases h3 : 3 < t
  · have hz : W0 W =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h3] with x hx
      refine W0_of_ge W ?_
      have := sqrt_six_bounds.2
      unfold eta0
      linarith
    obtain ⟨-, z1, z2⟩ := derivs_of_eventually_zero hz
    rw [z1, z2, abs_zero]
    constructor <;> positivity
  · obtain ⟨w1, w2⟩ := adm_deriv_bounds hb hs h ht
    have w0 := Crystal.Branch.abs_le_env h ht0
    have w1' : |deriv W t| ≤ 8*b*s*A t := by
      refine w1.trans ?_
      calc 2*b*s*(1+t)*A t ≤ 2*b*s*4*A t := by gcongr; linarith
        _ = _ := by ring
    have w2' : |deriv^[2] W t| ≤ 96*b^2*s^2*A t := by
      refine w2.trans ?_
      calc 6*b^2*s^2*(1+t)^2*A t ≤ 6*b^2*s^2*4^2*A t := by gcongr; linarith
        _ = _ := by ring
    obtain ⟨-, p1, p2⟩ := product_bounds hχ (adm_contDiffAt h ht0) w0 w1' w2'
    rw [e]
    have y1 : A t ≤ s*A t := le_mul_of_one_le_left hA hs
    have y2 : s*A t ≤ s^2*A t := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      nlinarith
    have n0 : 0 ≤ s*A t := by positivity
    have n1 : 0 ≤ s^2*A t := by positivity
    refine ⟨p1.trans ?_, p2.trans ?_⟩
    · have m1 := mul_le_mul_of_nonneg_left y1 hc0.le
      have m2 : 0 ≤ c*(s*A t) := by positivity
      have m3 : 0 ≤ b*c*(s*A t) := by positivity
      have m4 : 0 ≤ b^2*(s*A t) := by positivity
      linarith
    · have m1 := mul_le_mul_of_nonneg_left (y1.trans y2) hc0.le
      have m2 := mul_le_mul_of_nonneg_left y2 (show 0 ≤ b*c by positivity)
      have m3 : 0 ≤ b*(s^2*A t) := by positivity
      linarith

end Crystal.Tail
