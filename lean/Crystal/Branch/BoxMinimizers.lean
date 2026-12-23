-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Hessian
public import Crystal.Branch.TaylorTools
public import Crystal.Branch.PeriodicCrystals

/-! The relaxed crystals: unique interior minimizers of the two crystal enthalpies near the unit
crystal. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The point `z` lies in the open ball of radius `r` about `x₀` and within `d` of `x₀`, the value
at `z` is at most `e` below the value at `x₀`, and on the closed ball the function exceeds its value
at `z` by at least `k` times the squared distance to `z`. -/
def RelaxedAt {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (x₀ : E) (r k d e : ℝ) (z : E) :
    Prop :=
  z ∈ ball x₀ r ∧ ‖z-x₀‖ ≤ d ∧ f x₀ - e ≤ f z ∧ ∀ x ∈ closedBall x₀ r, f z + k*‖x-z‖^2 ≤ f x

/-! ### Consequences of the definition -/

section

variable {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {x₀ z : E} {r k d e : ℝ}

/-- The value at the relaxed point is at most the value at the center. -/
theorem RelaxedAt.le_center (h : RelaxedAt f x₀ r k d e z) (hr : 0 ≤ r) (hk : 0 ≤ k) :
    f z ≤ f x₀ := by
  have h1 := h.2.2.2 x₀ (mem_closedBall_self hr)
  have h2 : 0 ≤ k*‖x₀-z‖^2 := by positivity
  linarith

/-- The relaxed point minimizes the function on the closed ball. -/
theorem RelaxedAt.isMinOn (h : RelaxedAt f x₀ r k d e z) (hk : 0 ≤ k) :
    IsMinOn f (closedBall x₀ r) z := by
  intro x hx
  have h1 := h.2.2.2 x hx
  have h2 : 0 ≤ k*‖x-z‖^2 := by positivity
  change f z ≤ f x
  linarith

/-- Every minimizer on the closed ball is the relaxed point. -/
theorem RelaxedAt.unique (h : RelaxedAt f x₀ r k d e z) (hk : 0 < k) {x : E}
    (hx : x ∈ closedBall x₀ r) (hmin : f x ≤ f z) : x = z := by
  have h1 := h.2.2.2 x hx
  have h2 : k*‖x-z‖^2 ≤ 0 := by linarith
  have h3 : ‖x-z‖^2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hk hc
    linarith
  have h4 : ‖x-z‖ = 0 := by
    have := sq_nonneg ‖x-z‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 this)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

end

/-! ### The minimum in a small ball -/

/-- A gradient that is monotone with constant `2κs²` and at most `2CsB` at the center has a zero in
the ball of radius `c/s`, which is the relaxed point there. -/
theorem relaxed_of_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {D : E → E →L[ℝ] ℝ} {x₀ : E} {s c k C B : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hk : 0 < k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hsmall : 2*C*B < k*c)
    (h1 : ∀ x ∈ closedBall x₀ (c/s), HasFDerivAt f (D x) x)
    (h2 : ∀ x ∈ closedBall x₀ (c/s), ∀ y ∈ closedBall x₀ (c/s),
      2*k*s^2*‖x-y‖^2 ≤ (D x - D y) (x-y))
    (h3 : ‖D x₀‖ ≤ 2*C*s*B) :
    ∃ z, RelaxedAt f x₀ (c/s) (k*s^2) ((C/k+C^2/k+1)*B/s) ((C/k+C^2/k+1)*B^2) z ∧ D z = 0 := by
  have hm : 0 < 2*k*s^2 := by positivity
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := min_of_monotone_gradient (g := 2*C*s*B) (m := 2*k*s^2)
    (r := c/s) (by positivity) hm (by positivity) h1 h2 h3 (by
      have e : 2*k*s^2*(c/s) = 2*s*(k*c) := by field_simp
      rw [e]
      have := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < 2*s)
      linarith)
  have hCk : 0 ≤ C/k := by positivity
  have hCk' : 0 ≤ C^2/k := by positivity
  refine ⟨z, ⟨z1, ?_, ?_, fun x hx ↦ ?_⟩, z2⟩
  · have e : 2*k*s^2*(C/k*B/s) = 2*C*s*B := by field_simp
    have h4 : ‖z-x₀‖ ≤ C/k*B/s := by
      rw [← e] at z3
      exact le_of_mul_le_mul_left z3 hm
    refine h4.trans ?_
    gcongr
    linarith
  · have e : (2*C*s*B)^2/(2*(2*k*s^2)) = C^2/k*B^2 := by
      field_simp
    rw [e] at z4
    have h4 : C^2/k*B^2 ≤ (C/k+C^2/k+1)*B^2 := by
      gcongr
      linarith
    linarith
  · have h4 := z5 x hx
    have e : 2*k*s^2/2 = k*s^2 := by ring
    rwa [e] at h4

/-! ### Both crystals -/

theorem sq_norm_le (y : ℝ × ℝ) : ‖y‖^2 ≤ y.1^2+y.2^2 := by
  rw [Prod.norm_def]
  rcases max_choice ‖y.1‖ ‖y.2‖ with h | h <;> rw [h, norm_eq_abs, sq_abs]
  · linarith [sq_nonneg y.2]
  · linarith [sq_nonneg y.1]

section

variable {b s c P : ℝ} {W A : ℝ → ℝ}

theorem closedBall_subset_box (hb : 1 < b) (hs : 0 < s) (hc : c ≤ cb b/2) :
    closedBall ((1,1) : ℝ × ℝ) (c/s) ⊆ box b s := by
  have hb0 : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb
    positivity
  refine closedBall_subset_ball ?_
  gcongr
  linarith

theorem diag_mem {x r : ℝ} (hx : x ∈ closedBall (1:ℝ) r) :
    ((x,x) : ℝ × ℝ) ∈ closedBall ((1,1) : ℝ × ℝ) r := by
  rw [mem_closedBall, Prod.dist_eq]
  exact max_le hx hx

/-- The gradient of either crystal enthalpy is monotone on the box. -/
theorem grad_monotone (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) {q : Cr}
    (hQ : ∀ z ∈ box b s, ∀ y : ℝ × ℝ, 2*kap b*s^2*(y.1^2+y.2^2) ≤ Qf q W P z y)
    {x y : ℝ × ℝ} (hx : x ∈ box b s) (hy : y ∈ box b s) :
    2*kap b*s^2*‖x-y‖^2 ≤
      (lin (G1 q W P x) (G2 q W P x) - lin (G1 q W P y) (G2 q W P y)) (x-y) := by
  have hk := kap_pos hb
  refine monotone_gradient_of_second_derivative (convex_box b s)
    (D := fun w ↦ lin (G1 q W P w) (G2 q W P w))
    (D' := fun w ↦ (lin (H11 q W P w) (H12 q W P w)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
      + (lin (H12 q W P w) (H22 q W P w)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun w hw ↦ ?_) (fun w hw v ↦ ?_) hx hy
  · obtain ⟨-, d1, d2⟩ := H2_C2 hb hs h hw q
    exact ((d1.smul_const _).add (d2.smul_const _)).hasFDerivWithinAt
  · have h1 := hQ w hw v
    have h2 : 2*kap b*s^2*‖v‖^2 ≤ 2*kap b*s^2*(v.1^2+v.2^2) := by
      gcongr
      exact sq_norm_le v
    refine (h2.trans h1).trans (le_of_eq ?_)
    simp [Qf]
    ring

/-- The first two derivatives of the crystal enthalpy along the diagonal. -/
theorem diag_deriv (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (q : Cr) {x : ℝ}
    (hx : ((x,x) : ℝ × ℝ) ∈ box b s) :
    HasDerivAt (fun x ↦ H2 q W P (x,x)) (G1 q W P (x,x) + G2 q W P (x,x)) x ∧
    HasDerivAt (fun x ↦ G1 q W P (x,x) + G2 q W P (x,x)) (Qf q W P (x,x) (1,1)) x := by
  obtain ⟨d0, d1, d2⟩ := H2_C2 hb hs h hx q
  have hl : HasDerivAt (fun x : ℝ ↦ (x,x)) ((1,1) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_id x)
  have k0 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x,x)) x d0 hl
  have k1 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x,x)) x d1 hl
  have k2 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x,x)) x d2 hl
  refine ⟨k0.congr_deriv ?_, (k1.add k2).congr_deriv ?_⟩
  · simp
  · simp [Qf]
    ring

end

/-- For large `s`, uniformly over the admissible interactions, each crystal enthalpy has a relaxed
point in the ball of radius `c/s` about the unit crystal. The constant in the bounds for its
distance and its gain does not depend on `c`. -/
theorem box_minimizer {b : ℝ} (hb : 1 < b) : ∃ c₁ > 0, ∃ C > 0, ∀ c, 0 < c → c ≤ c₁ →
    ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    (∃ z : ℝ × ℝ, RelaxedAt (H2 .H W P) (1,1) (c/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) z ∧
      G1 .H W P z = 0 ∧ G2 .H W P z = 0) ∧
    ∃ z : ℝ, RelaxedAt (fun x ↦ H2 .F W P (x,x)) 1 (c/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) z ∧
      G1 .F W P (z,z) + G2 .F W P (z,z) = 0 := by
  have hk := kap_pos hb
  have hC := Cg_nonneg b
  have hcb : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb
    positivity
  obtain ⟨s₁, h5, hs₁⟩ := hess_bounds hb
  refine ⟨cb b/2, by positivity, Cg b/kap b + Cg b^2/kap b + 1, by positivity,
    fun c hc hc' ↦ ?_⟩
  have hT : (1:ℝ) < T0 := by rw [T0, lt_sqrt (by norm_num)]; norm_num
  obtain ⟨s₂, -, hs₂⟩ := env_small hb hT 0 (by positivity : 0 < kap b*c/(2*Cg b+1))
  refine ⟨max s₁ s₂, h5.trans (le_max_left _ _), fun s hs W A P h ↦ ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs2 : s₂ ≤ s := (le_max_right _ _).trans hs
  have hs5 : 5 ≤ s := h5.trans hs1
  have hs0 : 0 < s := by linarith
  have hB : 0 < A T0 := env_pos h (by linarith)
  have hsmall : 2*Cg b*A T0 < kap b*c := by
    have h1 := hs₂ s hs2 W A P h
    rw [pow_zero, one_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  have hsub := closedBall_subset_box (c := c) hb hs0 hc'
  have hQ (q : Cr) : ∀ z ∈ box b s, ∀ y : ℝ × ℝ,
      2*kap b*s^2*(y.1^2+y.2^2) ≤ Qf q W P z y := fun z hz y ↦ (hs₁ s hs1 W A P h q z hz y).1
  constructor
  · obtain ⟨g1, g2⟩ := grad_one hb hs5 h .H
    obtain ⟨z, hz, hz0⟩ := relaxed_of_gradient (f := H2 .H W P)
      (D := fun w ↦ lin (G1 .H W P w) (G2 .H W P w)) (x₀ := (1,1)) hs0 hc hk hC hB.le hsmall
      (fun x hx ↦ (H2_C2 hb hs5 h (hsub hx) .H).1)
      (fun x hx y hy ↦ grad_monotone hb hs5 h (hQ .H) (hsub hx) (hsub hy))
      ((norm_lin_le _ _).trans (by linarith))
    refine ⟨z, hz, ?_, ?_⟩
    · have := congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ ↦ l (1,0)) hz0
      simpa using this
    · have := congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ ↦ l (0,1)) hz0
      simpa using this
  · obtain ⟨g1, g2⟩ := grad_one hb hs5 h .F
    have mem (x : ℝ) (hx : x ∈ closedBall (1:ℝ) (c/s)) : ((x,x) : ℝ × ℝ) ∈ box b s :=
      hsub (diag_mem hx)
    let g : ℝ → ℝ := fun x ↦ G1 .F W P (x,x) + G2 .F W P (x,x)
    obtain ⟨z, hz, hz0⟩ := relaxed_of_gradient (f := fun x : ℝ ↦ H2 .F W P (x,x))
      (D := fun w ↦ g w • ContinuousLinearMap.id ℝ ℝ) (x₀ := (1:ℝ)) hs0 hc hk hC hB.le hsmall
      (fun x hx ↦ (diag_deriv hb hs5 h .F (mem x hx)).1.hasFDerivAt.congr_fderiv (by
        ext
        simp [g]))
      (fun x hx y hy ↦ monotone_gradient_of_second_derivative (convex_closedBall (1:ℝ) (c/s))
        (D := fun w ↦ g w • ContinuousLinearMap.id ℝ ℝ)
        (D' := fun w ↦ (Qf .F W P (w,w) (1,1) • ContinuousLinearMap.id ℝ ℝ).smulRight
          (ContinuousLinearMap.id ℝ ℝ))
        (fun w hw ↦ by
          have h1 : HasFDerivAt g (Qf .F W P (w,w) (1,1) • ContinuousLinearMap.id ℝ ℝ) w :=
            (diag_deriv hb hs5 h .F (mem w hw)).2.hasFDerivAt.congr_fderiv (by
              ext
              simp)
          exact (h1.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivWithinAt)
        (fun w hw v ↦ by
          have h1 := hQ .F (w,w) (mem w hw) (1,1)
          have h2 : 2*kap b*s^2 ≤ Qf .F W P (w,w) (1,1) := by
            have : 0 ≤ 2*kap b*s^2 := by positivity
            norm_num at h1
            linarith
          have h3 : 2*kap b*s^2*‖v‖^2 ≤ Qf .F W P (w,w) (1,1)*v^2 := by
            rw [norm_eq_abs, sq_abs]
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
          refine h3.trans (le_of_eq ?_)
          simp
          ring) hx hy)
      (by
        have h1 : ‖g 1 • ContinuousLinearMap.id ℝ ℝ‖ ≤ |g 1| := by
          rw [norm_smul, norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
        have h2 : |g 1| ≤ |G1 .F W P (1,1)| + |G2 .F W P (1,1)| := abs_add_le _ _
        linarith)
    refine ⟨z, hz, ?_⟩
    have := congrArg (fun l : ℝ →L[ℝ] ℝ ↦ l 1) hz0
    simpa [g] using this

/-- For large `s` the relaxed points for two radii `c/s` and `c'/s` coincide. -/
theorem relaxed_radius_indep {b C c c' : ℝ} (hb : 1 < b) (hC : 0 < C) (hc : 0 < c)
    (hcc : c ≤ c') {E : Type*} [NormedAddCommGroup E] (x₀ : E) :
    ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ (f : E → ℝ) (z z' : E),
      RelaxedAt f x₀ (c/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) z →
      RelaxedAt f x₀ (c'/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) z' → z' = z := by
  have hT : (1:ℝ) < T0 := by rw [T0, lt_sqrt (by norm_num)]; norm_num
  obtain ⟨s₁, -, hs₁⟩ := env_small hb hT 0 (by positivity : 0 < c/C)
  refine ⟨max 5 s₁, le_max_left _ _, fun s hs W A P h f z z' hz hz' ↦ ?_⟩
  have hs0 : 0 < s := by linarith [(le_max_left 5 s₁).trans hs]
  have hk : 0 < kap b*s^2 := by
    have := kap_pos hb
    positivity
  have h1 : C*A T0 ≤ c := by
    have := hs₁ s ((le_max_right _ _).trans hs) W A P h
    rw [pow_zero, one_mul, le_div_iff₀ hC] at this
    linarith
  refine hz.unique hk ?_ (hz'.isMinOn hk.le ?_)
  · rw [mem_closedBall, dist_eq_norm]
    refine hz'.2.1.trans ?_
    gcongr
  · refine closedBall_subset_closedBall ?_ (ball_subset_closedBall hz.1)
    gcongr

/-! ### Relaxed normalized models -/

/-- For small `c` and large `s`, every admissible interaction belongs to an allowed normalized model
whose spacings are relaxed in the ball of radius `c/s`. -/
theorem exists_relaxed_model {b : ℝ} (hb : 1 < b) : ∃ c₁ > 0, ∃ C > 0, ∀ c, 0 < c → c ≤ c₁ →
    ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    ∃ B : Model, B.b = b ∧ B.s = s ∧ B.allowed ∧ B.W = W ∧ B.P = P ∧ B.relaxed c ∧
      RelaxedAt (H2 .H W P) (1,1) (c/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) (B.z₁,B.z₂) ∧
      RelaxedAt (fun x ↦ H2 .F W P (x,x)) 1 (c/s) (kap b*s^2) (C*A T0/s) (C*A T0^2) B.zF ∧
      ∀ B' : Model, B'.s = s → B'.W = W → B'.P = P → B'.relaxed c →
        B'.zF = B.zF ∧ B'.z₁ = B.z₁ ∧ B'.z₂ = B.z₂ := by
  obtain ⟨c₁, hc₁, C, hC, hmain⟩ := box_minimizer hb
  refine ⟨min c₁ (1/2), by positivity, C, hC, fun c hc hc' ↦ ?_⟩
  obtain ⟨s₀, h5, hs₀⟩ := hmain c hc (hc'.trans (min_le_left _ _))
  have hc2 : c ≤ 1/2 := hc'.trans (min_le_right _ _)
  refine ⟨s₀, h5, fun s hs W A P h ↦ ?_⟩
  obtain ⟨⟨z, hz, -⟩, zF, hzF, -⟩ := hs₀ s hs W A P h
  have hs5 : 5 ≤ s := h5.trans hs
  have hs0 : 0 < s := by linarith
  have hk : 0 < kap b*s^2 := by
    have := kap_pos hb
    positivity
  have hr : c/s ≤ 1/10 := by
    rw [div_le_iff₀ hs0]
    linarith
  obtain ⟨B, B1, B2, B3, B4, B5, -, B6, B7, B8⟩ := exists_model hb (by linarith) h zF z.1 z.2
  have hz' : (B.z₁, B.z₂) = z := by rw [B7, B8]
  have evF (M : Model) (hW : M.W = W) (hP : M.P = P) (x : ℝ) (hx : |x-1| ≤ c/s) :
      M.HF x = H2 .F W P (x,x) := by
    have := (abs_le.1 (hx.trans hr)).1
    rw [← hW, ← hP]
    exact (H2_eq_HF M (by linarith)).symm
  have evH (M : Model) (hW : M.W = W) (hP : M.P = P) (x y : ℝ) (hx : |x-1| ≤ c/s)
      (hy : |y-1| ≤ c/s) : M.HH x y = H2 .H W P (x,y) := by
    have h1 := abs_le.1 (hx.trans hr)
    have h2 := abs_le.1 (hy.trans hr)
    rw [← hW, ← hP]
    refine (H2_eq_HH M (z := (x,y)) (by simp only; linarith [h1.1]) ?_).symm
    simp only
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have memF (x : ℝ) : x ∈ closedBall (1:ℝ) (c/s) ↔ |x-1| ≤ c/s := by
    rw [mem_closedBall, dist_eq_norm, norm_eq_abs]
  have memH (x y : ℝ) :
      ((x,y) : ℝ × ℝ) ∈ closedBall ((1,1) : ℝ × ℝ) (c/s) ↔ |x-1| ≤ c/s ∧ |y-1| ≤ c/s := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, norm_eq_abs,
      norm_eq_abs]
  have aF : |zF-1| ≤ c/s := (memF zF).1 (ball_subset_closedBall hzF.1)
  have aH : |z.1-1| ≤ c/s ∧ |z.2-1| ≤ c/s := (memH z.1 z.2).1 (ball_subset_closedBall hz.1)
  refine ⟨B, B1, B2, B3, B4, B5, ⟨?_, ?_, ?_, ?_, ?_⟩, by rwa [hz'], by rwa [B6], ?_⟩
  · rw [B2, B6]; exact aF
  · rw [B2, B7]; exact aH.1
  · rw [B2, B8]; exact aH.2
  · intro x hx
    rw [B2] at hx
    rw [Model.gF, B6, evF B B4 B5 _ aF, evF B B4 B5 x hx]
    exact hzF.isMinOn hk.le ((memF x).2 hx)
  · intro x y hx hy
    rw [B2] at hx hy
    rw [Model.gH, B7, B8, evH B B4 B5 _ _ aH.1 aH.2, evH B B4 B5 x y hx hy]
    exact hz.isMinOn hk.le ((memH x y).2 ⟨hx, hy⟩)
  · intro B' s' W' P' hrel
    obtain ⟨r1, r2, r3, r4, r5⟩ := hrel
    rw [s'] at r1 r2 r3 r4 r5
    have uF : B'.zF = zF := by
      refine hzF.unique hk ((memF _).2 r1) ?_
      have := r4 zF aF
      rwa [Model.gF, evF B' W' P' _ r1, evF B' W' P' _ aF] at this
    have uH : (B'.z₁, B'.z₂) = z := by
      refine hz.unique hk ((memH _ _).2 ⟨r2, r3⟩) ?_
      have := r5 z.1 z.2 aH.1 aH.2
      rwa [Model.gH, evH B' W' P' _ _ r2 r3, evH B' W' P' _ _ aH.1 aH.2] at this
    exact ⟨uF.trans B6.symm, (congrArg Prod.fst uH).trans B7.symm,
      (congrArg Prod.snd uH).trans B8.symm⟩

end Crystal.Branch
