-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! The second and third derivatives of an admissible interaction near the contact distance. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-! ### The range of the parameter -/

theorem umax_pos {b s : ℝ} (hb : 1 < b) : 0 < umax b s := by
  unfold umax
  positivity

/-- The largest admissible parameter lies strictly below `b`. -/
theorem umax_lt {b s : ℝ} (hb : 1 < b) (hs : 0 < s) : umax b s < b := by
  have h1 : (1:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √2^(-(b*s)) < √2^(-s) := rpow_lt_rpow_of_exponent_lt h1 (by nlinarith)
  have h3 : 0 < √2^(-s) := by positivity
  unfold umax
  rw [div_lt_iff₀ (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

/-! ### Closed forms -/

/-- Closed forms on the positive half-line determine the first three derivatives. -/
theorem iter_closed {W f1 f2 f3 : ℝ → ℝ} (h1 : ∀ t > 0, HasDerivAt W (f1 t) t)
    (h2 : ∀ t > 0, HasDerivAt f1 (f2 t) t) (h3 : ∀ t > 0, HasDerivAt f2 (f3 t) t) :
    ∀ t > 0, deriv W t = f1 t ∧ deriv^[2] W t = f2 t ∧ deriv^[3] W t = f3 t := by
  have a1 : ∀ t > 0, deriv W t = f1 t := fun t ht ↦ (h1 t ht).deriv
  have a2 : ∀ t > 0, deriv (deriv W) t = f2 t := fun t ht ↦
    ((h2 t ht).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with x hx using a1 x hx)).deriv
  have a3 : ∀ t > 0, deriv (deriv (deriv W)) t = f3 t := fun t ht ↦
    ((h3 t ht).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with x hx using a2 x hx)).deriv
  exact fun t ht ↦ ⟨a1 t ht, a2 t ht, a3 t ht⟩

/-- A power with a constant factor. -/
theorem hasDerivAt_pow_term (c k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ c*x^(-k)) (-(c*k)*t^(-(k+1))) t := by
  convert (hasDerivAt_rpow_const (x := t) (p := -k) (Or.inl ht.ne')).const_mul c using 1
  rw [show -(k+1) = -k-1 by ring]
  ring

/-- The first three derivatives of the power interaction. -/
theorem Wpow_deriv (b s u : ℝ) : ∀ t > 0,
    deriv (Wpow b s u) t = -(b*s)*t^(-(b*s+1)) + u*s*t^(-(s+1)) ∧
    deriv^[2] (Wpow b s u) t = b*s*(b*s+1)*t^(-(b*s+2)) - u*s*(s+1)*t^(-(s+2)) ∧
    deriv^[3] (Wpow b s u) t =
      -(b*s*(b*s+1)*(b*s+2))*t^(-(b*s+3)) + u*s*(s+1)*(s+2)*t^(-(s+3)) := by
  apply iter_closed
  · intro t ht
    have h1 := (hasDerivAt_pow_term 1 (b*s) ht).sub (hasDerivAt_pow_term u s ht)
    convert h1 using 1
    · funext x
      simp [Wpow]
    · ring
  · intro t ht
    have h1 := (hasDerivAt_pow_term (-(b*s)) (b*s+1) ht).add (hasDerivAt_pow_term (u*s) (s+1) ht)
    convert h1 using 1
    rw [show b*s+1+1 = b*s+2 by ring, show s+1+1 = s+2 by ring]
    ring
  · intro t ht
    have h1 := (hasDerivAt_pow_term (b*s*(b*s+1)) (b*s+2) ht).sub
      (hasDerivAt_pow_term (u*s*(s+1)) (s+2) ht)
    convert h1 using 1
    rw [show b*s+2+1 = b*s+3 by ring, show s+2+1 = s+3 by ring]
    ring

/-- The derivative of a Gaussian with a differentiable factor. -/
theorem hasDerivAt_mul_Wg {p : ℝ → ℝ} {p' s t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun x ↦ p x*Wg s x) ((p' - 2*s*t*p t)*Wg s t) t := by
  have h1 : HasDerivAt (Wg s) (-(2*s*t)*Wg s t) t := by
    have h2 : HasDerivAt (Wg s) (exp (-s*(t^2-1))*(-s*((2:ℕ)*t^(2-1)))) t :=
      (((hasDerivAt_pow 2 t).sub_const 1).const_mul (-s)).exp
    convert h2 using 1
    simp only [Wg]
    push_cast
    ring
  convert hp.mul h1 using 1
  ring

/-- The first three derivatives of the Gaussian interaction. -/
theorem Wg_deriv (s : ℝ) : ∀ t > 0, deriv (Wg s) t = -(2*s*t)*Wg s t ∧
    deriv^[2] (Wg s) t = (4*s^2*t^2 - 2*s)*Wg s t ∧
    deriv^[3] (Wg s) t = (12*s^2*t - 8*s^3*t^3)*Wg s t := by
  apply iter_closed
  · intro t _
    have h1 := hasDerivAt_mul_Wg (s := s) (hasDerivAt_const t (1:ℝ))
    convert h1 using 1
    · funext x
      simp
    · ring
  · intro t _
    have h1 := hasDerivAt_mul_Wg (s := s) ((hasDerivAt_id t).const_mul (-(2*s)))
    convert h1 using 1
    · funext x
      simp
    · simp only [id]
      ring
  · intro t _
    have h1 := hasDerivAt_mul_Wg (s := s)
      (((hasDerivAt_pow 2 t).const_mul (4*s^2)).sub_const (2*s))
    convert h1 using 1
    push_cast
    ring

/-! ### Curvature at the contact distance -/

/-- The curvature of the power interaction at the contact distance. -/
theorem curvature_one_pow {b s u : ℝ} (hb : 1 < b) (hs : 0 < s) (hu : u ≤ umax b s) :
    deriv^[2] (Wpow b s u) 1 = b*s*(b*s+1) - u*s*(s+1) ∧
      b*(b-1)*s^2 ≤ deriv^[2] (Wpow b s u) 1 := by
  have h1 := (Wpow_deriv b s u 1 one_pos).2.1
  simp only [one_rpow, mul_one] at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 : u*(s*(s+1)) ≤ b*(s*(s+1)) :=
    mul_le_mul_of_nonneg_right (hu.trans (umax_lt hb hs).le) (by positivity)
  nlinarith

/-- The curvature of the Gaussian interaction at the contact distance. -/
theorem curvature_one_gauss (s : ℝ) : deriv^[2] (Wg s) 1 = 4*s^2 - 2*s := by
  rw [(Wg_deriv s 1 one_pos).2.1]
  simp [Wg]

/-! ### Powers near one -/

/-- A negative power near one, from below. -/
theorem rpow_near_lower {t δ y : ℝ} (ht : 0 < t) (h : t ≤ 1+δ) (hy : 0 ≤ y) :
    1 - δ*y ≤ t^(-y) := by
  have h1 : t ≤ exp δ := h.trans (by linarith [add_one_le_exp δ])
  calc 1 - δ*y ≤ exp (-(δ*y)) := by linarith [add_one_le_exp (-(δ*y))]
    _ = (exp δ)^(-y) := by rw [← exp_mul]; congr 1; ring
    _ ≤ t^(-y) := rpow_le_rpow_of_nonpos ht h1 (by linarith)

/-- A negative power near one, from above. -/
theorem rpow_near_upper {t δ y : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (h : 1-δ ≤ t) (hy : 0 ≤ y)
    (hc : δ*y ≤ 1/5) : t^(-y) ≤ 2 := by
  have h1 : exp (-(2*δ)) ≤ 1-δ := by
    have := add_one_le_exp (2*δ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ this
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2 := log_two_gt_d9
  calc t^(-y) ≤ (exp (-(2*δ)))^(-y) :=
        rpow_le_rpow_of_nonpos (exp_pos _) (h1.trans h) (by linarith)
    _ = exp (2*(δ*y)) := by rw [← exp_mul]; congr 1; ring
    _ ≤ exp (log 2) := exp_le_exp.2 (by linarith)
    _ = 2 := exp_log (by norm_num)

/-! ### Curvature near the contact distance -/

/-- The size of the box radius `1/(8 b s)`. -/
theorem radius_bounds {b s : ℝ} (hb : 1 < b) (hs : 5 ≤ s) : 0 < cb b/s ∧ cb b/s ≤ 1/40 ∧
    cb b/s*(b*s) = 1/8 ∧ cb b/s*s ≤ 1/8 ∧ 5 ≤ b*s ∧ s ≤ b*s := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have e1 : cb b/s*(b*s) = 1/8 := by rw [cb]; field_simp
  have hsx : s ≤ b*s := by nlinarith
  have hx : 5 ≤ b*s := hs.trans hsx
  have d0 : 0 < cb b/s := by rw [cb]; positivity
  have e2 : cb b/s*s ≤ cb b/s*(b*s) := mul_le_mul_of_nonneg_left hsx d0.le
  have e3 : cb b/s*5 ≤ cb b/s*(b*s) := mul_le_mul_of_nonneg_left hx d0.le
  exact ⟨d0, by linarith, e1, by linarith, hx, hsx⟩

/-- Lower bound for the curvature of the power interaction near the contact distance. -/
theorem curvature_pow_lower {b s u t : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h1 : u ≤ umax b s)
    (ht : |t-1| ≤ cb b/s) : b*(b-1)/2*s^2 ≤ deriv^[2] (Wpow b s u) t := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have hu : u ≤ b := h1.trans (umax_lt hb hs0).le
  obtain ⟨d0, d1, -, e2, hx, -⟩ := radius_bounds hb hs
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have ht0 : 0 < t := by linarith
  have p4 : 3/4 ≤ t^(-(s+2)) :=
    le_trans (by rw [mul_add]; linarith)
      (rpow_near_lower (δ := cb b/s) ht0 (by linarith) (by linarith))
  have p5 : 1 - (b-1)/(8*b) ≤ t^(-((b-1)*s)) := by
    refine le_trans (le_of_eq ?_)
      (rpow_near_lower (δ := cb b/s) ht0 (by linarith) (mul_nonneg (by linarith) hs0.le))
    rw [cb]
    field_simp
  have n4 : 0 < t^(-(s+2)) := rpow_pos_of_pos ht0 _
  have f1 : t^(-(b*s+2)) = t^(-(s+2))*t^(-((b-1)*s)) := by
    rw [← rpow_add ht0]
    congr 1
    ring
  have g1 : b*s*(b*s+1)*(1-(b-1)/(8*b)) ≤ b*s*(b*s+1)*t^(-((b-1)*s)) :=
    mul_le_mul_of_nonneg_left p5 (by positivity)
  have g2 : u*(s*(s+1)) ≤ b*(s*(s+1)) := mul_le_mul_of_nonneg_right hu (by positivity)
  have g3 : b*s*(b*s+1)*(1-(b-1)/(8*b)) - b*(s*(s+1))
      = b*(b-1)*s*(7/8*s) - (b-1)*s/8 := by
    field_simp
    ring
  have k1 : 0 < (b-1)*s := mul_pos (by linarith) hs0
  have k2 := mul_le_mul_of_nonneg_left hx k1.le
  have g4 : 3/4*(b*(b-1)*s^2) ≤ b*(b-1)*s*(7/8*s) - (b-1)*s/8 := by linarith
  have g5 : 3/4*(b*(b-1)*s^2) ≤ b*s*(b*s+1)*t^(-((b-1)*s)) - u*s*(s+1) := by linarith
  have g6 : 0 ≤ b*(b-1)*s^2 := by
    have : 0 ≤ b-1 := by linarith
    positivity
  rw [(Wpow_deriv b s u t ht0).2.1]
  calc b*(b-1)/2*s^2 ≤ 3/4*(3/4*(b*(b-1)*s^2)) := by linarith
    _ ≤ t^(-(s+2))*(b*s*(b*s+1)*t^(-((b-1)*s)) - u*s*(s+1)) := by gcongr
    _ = _ := by rw [f1]; ring

/-- Upper bounds for the second and third derivative of the power interaction near the contact
distance. -/
theorem curvature_pow_upper {b s u t : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h0 : 0 ≤ u)
    (h1 : u ≤ umax b s) (ht : |t-1| ≤ cb b/s) :
    deriv^[2] (Wpow b s u) t ≤ 4*b^2*s^2 ∧ |deriv^[3] (Wpow b s u) t| ≤ 15*b^3*s^3 := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have hu : u ≤ b := h1.trans (umax_lt hb hs0).le
  obtain ⟨d0, d1, e1, e2, hx, hsx⟩ := radius_bounds hb hs
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have ht0 : 0 < t := by linarith
  have up (y : ℝ) (hy : 0 ≤ y) (h : cb b/s*y ≤ 1/5) : t^(-y) ≤ 2 :=
    rpow_near_upper d0.le (by linarith) (by linarith) hy h
  have p1 : t^(-(b*s+2)) ≤ 2 := up _ (by linarith) (by rw [mul_add]; linarith)
  have p2 : t^(-(b*s+3)) ≤ 2 := up _ (by linarith) (by rw [mul_add]; linarith)
  have p3 : t^(-(s+3)) ≤ 2 := up _ (by linarith) (by rw [mul_add]; linarith)
  have n2 : 0 < t^(-(b*s+3)) := rpow_pos_of_pos ht0 _
  have n3 : 0 < t^(-(s+3)) := rpow_pos_of_pos ht0 _
  have n4 : 0 < t^(-(s+2)) := rpow_pos_of_pos ht0 _
  have hx2 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ b*s)
  rw [(Wpow_deriv b s u t ht0).2.1, (Wpow_deriv b s u t ht0).2.2]
  constructor
  · have g1 : 0 ≤ u*s*(s+1)*t^(-(s+2)) := by positivity
    calc _ ≤ b*s*(b*s+1)*t^(-(b*s+2)) := by linarith
      _ ≤ b*s*(b*s+1)*2 := by gcongr
      _ ≤ _ := by linarith
  · have g1 : u*s*(s+1)*(s+2) ≤ b*s*(b*s+1)*(b*s+2) := by gcongr
    have g2 : b*s*(b*s+1)*(b*s+2) ≤ 15/4*(b*s)^3 := by
      have k1 : (b*s+1)*(b*s+2) ≤ 15/4*(b*s)^2 := by linarith
      calc b*s*(b*s+1)*(b*s+2) = b*s*((b*s+1)*(b*s+2)) := by ring
        _ ≤ b*s*(15/4*(b*s)^2) := by gcongr
        _ = _ := by ring
    have g3 : 0 ≤ u*s*(s+1)*(s+2) := by positivity
    have g4 : 0 ≤ b*s*(b*s+1)*(b*s+2) := by positivity
    calc _ ≤ |-(b*s*(b*s+1)*(b*s+2))*t^(-(b*s+3))| + |u*s*(s+1)*(s+2)*t^(-(s+3))| :=
          abs_add_le _ _
      _ = b*s*(b*s+1)*(b*s+2)*t^(-(b*s+3)) + u*s*(s+1)*(s+2)*t^(-(s+3)) := by
          rw [abs_mul, abs_neg, abs_of_nonneg g4, abs_of_pos n2,
            abs_of_nonneg (mul_nonneg g3 n3.le)]
      _ ≤ b*s*(b*s+1)*(b*s+2)*2 + u*s*(s+1)*(s+2)*2 := by gcongr
      _ ≤ 15*(b*s)^3 := by linarith
      _ = _ := by ring

/-- The Gaussian interaction near the contact distance. -/
theorem Wg_near {b s t : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (ht : |t-1| ≤ cb b/s) :
    39/40 ≤ t ∧ t ≤ 41/40 ∧ 47/64 ≤ Wg s t ∧ Wg s t ≤ 64/47 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨d0, d1, -, e2, -, -⟩ := radius_bounds hb hs
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have a1 : 39/40 ≤ t := by linarith
  have a2 : t ≤ 41/40 := by linarith
  have k : |s*(t^2-1)| ≤ 17/64 := by
    have e : s*(t^2-1) = s*(t-1)*(t+1) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos (by linarith : 0 < t+1)]
    have h3 : t+1 ≤ 81/40 := by linarith
    calc s * |t-1| * (t+1) ≤ s*(cb b/s)*(81/40) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨k3, k4⟩ := abs_le.1 k
  refine ⟨a1, a2, ?_, ?_⟩
  · have := add_one_le_exp (-s*(t^2-1))
    unfold Wg
    linarith
  · have h1 := add_one_le_exp (-(-s*(t^2-1)))
    rw [Wg, ← inv_inv (exp (-s*(t^2-1))), ← exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith

/-- Curvature of the Gaussian interaction near the contact distance. -/
theorem curvature_gauss {b s t : ℝ} (hb : 1 < b) (hs : 5 ≤ s) (ht : |t-1| ≤ cb b/s) :
    s^2 ≤ deriv^[2] (Wg s) t ∧ deriv^[2] (Wg s) t ≤ 6*s^2 ∧ |deriv^[3] (Wg s) t| ≤ 15*s^3 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨a1, a2, w1, w2⟩ := Wg_near hb hs ht
  have ht0 : 0 < t := by linarith
  have w0 : 0 < Wg s t := exp_pos _
  have q1 : 1521/1600 ≤ t^2 := by
    calc (1521/1600:ℝ) = (39/40)^2 := by norm_num
      _ ≤ _ := by gcongr
  have q2 : t^2 ≤ 1681/1600 := by
    calc t^2 ≤ (41/40)^2 := by gcongr
      _ = _ := by norm_num
  have q3 : t^3 ≤ 68921/64000 := by
    calc t^3 ≤ (41/40)^3 := by gcongr
      _ = _ := by norm_num
  have hs2 : 0 < s^2 := by positivity
  have hs3 : 0 < s^3 := by positivity
  have m0 : s*5 ≤ s*s := by gcongr
  have m1 := mul_le_mul_of_nonneg_left q1 hs2.le
  have m2 := mul_le_mul_of_nonneg_left q2 hs2.le
  have r1 : 2*s^2 ≤ 4*s^2*t^2 - 2*s := by linarith
  have r2 : 4*s^2*t^2 - 2*s ≤ 1681/400*s^2 := by linarith
  have r3 : |12*s^2*t - 8*s^3*t^3| ≤ 9*s^3 := by
    have m1 : 0 < s^2*t := by positivity
    have m2 : 0 < s^3*t^3 := by positivity
    have m3 : s^3*t^3 ≤ s^3*(68921/64000) := by gcongr
    have m4 : s^2*t ≤ s^2*(41/40) := by gcongr
    have m5 : s^2*5 ≤ s^2*s := by gcongr
    rw [abs_le]
    constructor <;> linarith
  rw [(Wg_deriv s t ht0).2.1, (Wg_deriv s t ht0).2.2]
  refine ⟨?_, ?_, ?_⟩
  · calc s^2 ≤ 2*s^2*(47/64) := by linarith
      _ ≤ (4*s^2*t^2 - 2*s)*Wg s t :=
        mul_le_mul r1 w1 (by norm_num) ((by positivity : 0 ≤ 2*s^2).trans r1)
  · calc (4*s^2*t^2 - 2*s)*Wg s t ≤ 1681/400*s^2*(64/47) := by gcongr
      _ ≤ 6*s^2 := by linarith
  · rw [abs_mul, abs_of_pos w0]
    calc _ ≤ 9*s^3*(64/47) := by gcongr
      _ ≤ _ := by linarith

/-- Near the contact distance the curvature of every admissible interaction is of exact order
`s²`, and its third derivative is at most of order `s³`. -/
theorem curvature {b s t P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P)
    (ht : |t-1| ≤ cb b/s) :
    min (b*(b-1)/2) 1*s^2 ≤ deriv^[2] W t ∧ deriv^[2] W t ≤ (4*b^2+6)*s^2 ∧
      |deriv^[3] W t| ≤ 15*b^3*s^3 := by
  have hs2 : 0 ≤ s^2 := sq_nonneg s
  cases h with
  | pow u h0 h1 =>
    have a1 := curvature_pow_lower hb hs h1 ht
    obtain ⟨a2, a3⟩ := curvature_pow_upper hb hs h0 h1 ht
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hs2).trans a1, by linarith, a3⟩
  | gauss =>
    obtain ⟨a1, a2, a3⟩ := curvature_gauss hb hs ht
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hs2).trans (by linarith), ?_, ?_⟩
    · nlinarith [mul_nonneg (sq_nonneg b) hs2]
    · have h1 : 1 ≤ b^3 := one_le_pow₀ hb.le
      have h2 : 0 < s^3 := by positivity
      nlinarith

end Crystal.Branch
