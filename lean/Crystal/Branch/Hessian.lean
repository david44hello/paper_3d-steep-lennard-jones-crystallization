-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Balance
public import Crystal.Branch.EnvelopeDecay

/-! The gradient and the Hessian of the two crystal enthalpies near the unit crystal. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- The lower curvature constant. -/
def kap (b : ℝ) : ℝ := min (b*(b-1)/2) 1

theorem kap_pos {b : ℝ} (hb : 1 < b) : 0 < kap b :=
  lt_min (by have : 0 < b*(b-1) := mul_pos (by linarith) (by linarith)
             linarith) one_pos

/-- First partial derivative of the crystal enthalpy in the first parameter. -/
def G1 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ := P*hV1 z + 1/2*TS (e1 q W) q 1 z

/-- First partial derivative of the crystal enthalpy in the second parameter. -/
def G2 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ := P*hV2 z + 1/2*TS (e2 q W) q 1 z

/-- Second partial derivative of the crystal enthalpy in the first parameter. -/
def H11 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ := P*hV11 z + 1/2*TS (e11 q W) q 1 z

/-- Mixed second partial derivative of the crystal enthalpy. -/
def H12 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ := P*hV12 z + 1/2*TS (e12 q W) q 1 z

/-- Second partial derivative of the crystal enthalpy in the second parameter. -/
def H22 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ := P*hV22 z + 1/2*TS (e22 q W) q 1 z

/-- The Hessian as a quadratic form. -/
def Qf (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z y : ℝ × ℝ) : ℝ :=
  H11 q W P z*y.1^2 + 2*H12 q W P z*y.1*y.2 + H22 q W P z*y.2^2

/-! ### Derivatives -/

section

variable {b s P : ℝ} {W A : ℝ → ℝ} {z : ℝ × ℝ}

theorem box_eighth (hb : 1 < b) (hs : 5 ≤ s) (hz : z ∈ box b s) : ‖z - (1,1)‖ ≤ 1/8 := by
  obtain ⟨h1, h2, -⟩ := box_bounds hb hs hz
  linarith

/-- In the box the crystal enthalpy is twice differentiable, with the stated partial
derivatives. -/
theorem H2_C2 (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (hz : z ∈ box b s) (q : Cr) :
    HasFDerivAt (H2 q W P) (lin (G1 q W P z) (G2 q W P z)) z ∧
    HasFDerivAt (G1 q W P) (lin (H11 q W P z) (H12 q W P z)) z ∧
    HasFDerivAt (G2 q W P) (lin (H12 q W P z) (H22 q W P z)) z := by
  obtain ⟨v0, v1, v2, -⟩ := hcpVol_C2 (box_eighth hb hs hz)
  obtain ⟨t0, t1, t2⟩ := lattice_C2 hb hs le_rfl (adm_tail hb hs le_rfl h) hz q
  refine ⟨?_, ?_, ?_⟩
  · have e : H2 q W P =ᶠ[𝓝 z] fun y ↦ P*hcpVol y + 1/2*TS (e0 q W) q 1 y := by
      filter_upwards [(isOpen_box b s).mem_nhds hz] with y hy using H2_eq_TS hb hs hy q W P
    refine (((v0.const_mul P).add (t0.const_mul (1/2))).congr_of_eventuallyEq e).congr_fderiv ?_
    ext <;> simp [G1, G2]
  · refine ((v1.const_mul P).add (t1.const_mul (1/2))).congr_fderiv ?_
    ext <;> simp [H11, H12]
  · refine ((v2.const_mul P).add (t2.const_mul (1/2))).congr_fderiv ?_
    ext <;> simp [H12, H22]

/-- The three second partial derivatives of the volume are continuous on the box. -/
theorem hV_continuousOn (hb : 1 < b) (hs : 5 ≤ s) : ContinuousOn hV11 (box b s) ∧
    ContinuousOn hV12 (box b s) ∧ ContinuousOn hV22 (box b s) := by
  have hne : ∀ y ∈ box b s, hcpH y ≠ 0 := fun y hy ↦ by
    have := (hcpH_bounds (box_eighth hb hs hy)).2.2.1
    linarith
  have c : ContinuousOn hcpH (box b s) := by
    apply Continuous.continuousOn
    unfold hcpH
    fun_prop
  have c' := c.inv₀ hne
  have p (f : ℝ × ℝ → ℝ) (hf : Continuous f) : ContinuousOn f (box b s) := hf.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · refine (continuousOn_const.mul (((continuousOn_const.mul c).sub
      ((p (fun y ↦ 5/3*y.1^2) (by fun_prop)).mul c')).sub
      ((p (fun y ↦ 1/9*y.1^4) (by fun_prop)).mul (c'.pow 3)))).congr
      (f := fun y ↦ √3/2*(2*hcpH y - 5/3*y.1^2*(hcpH y)⁻¹ - 1/9*y.1^4*(hcpH y)⁻¹^3)) fun y hy ↦ ?_
    have := hne y hy
    rw [hV11]
    field_simp
  · refine (continuousOn_const.mul (((p (fun y ↦ 2*y.1*y.2) (by fun_prop)).mul c').add
      ((p (fun y ↦ 1/3*(y.1^3*y.2)) (by fun_prop)).mul (c'.pow 3)))).congr
      (f := fun y ↦ √3/2*(2*y.1*y.2*(hcpH y)⁻¹ + 1/3*(y.1^3*y.2)*(hcpH y)⁻¹^3)) fun y hy ↦ ?_
    have := hne y hy
    rw [hV12]
    field_simp
  · refine ((p (fun y ↦ -(√3/6)*y.1^4) (by fun_prop)).mul (c'.pow 3)).congr
      (f := fun y ↦ -(√3/6)*y.1^4*(hcpH y)⁻¹^3) fun y hy ↦ ?_
    have := hne y hy
    rw [hV22]
    field_simp

/-- The second partial derivatives of the crystal enthalpy are continuous on the box. -/
theorem hess_continuousOn (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (q : Cr) :
    ContinuousOn (H11 q W P) (box b s) ∧ ContinuousOn (H12 q W P) (box b s) ∧
      ContinuousOn (H22 q W P) (box b s) := by
  obtain ⟨v1, v2, v3⟩ := hV_continuousOn hb hs
  obtain ⟨t1, t2, t3⟩ := lattice_continuousOn hb hs le_rfl (adm_tail hb hs le_rfl h) q
  exact ⟨(continuousOn_const.mul v1).add (continuousOn_const.mul t1),
    (continuousOn_const.mul v2).add (continuousOn_const.mul t2),
    (continuousOn_const.mul v3).add (continuousOn_const.mul t3)⟩

/-! ### The gradient at the unit crystal -/

theorem sqd_one (q : Cr) (i : Ix) : sqd q i (1,1) = nn q i := by
  rw [sqd]
  ring

/-- At the unit crystal the pressure cancels the first two shells, so both first partial
derivatives have the order of the envelope at the distance `√(8/3)`. -/
theorem grad_one (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (q : Cr) :
    |G1 q W P (1,1)| ≤ Cg b*s*A T0 ∧ |G2 q W P (1,1)| ≤ Cg b*s*A T0 := by
  have hz := one_mem_box hb (by linarith : 0 < s)
  have hbal := balance_sq hb hs h
  obtain ⟨-, v1, v2⟩ := hcpVol_one
  obtain ⟨-, a1, a2, -⟩ := lattice_summable hb hs le_rfl (adm_tail hb hs le_rfl h) hz q
  obtain ⟨-, b1, b2, -⟩ := lattice_summable hb hs one_le_two (adm_tail hb hs one_le_two h) hz q
  obtain ⟨-, t1, t2, -⟩ :=
    abs_TS_le hb hs (by norm_num) (adm_tail hb hs (by norm_num : (1:ℝ) ≤ 8/3) h) hz q
  have hA : 0 < A T0 := env_pos h (sqrt_pos.2 (by norm_num))
  have hK := K0_pos b (8/3)
  have hs0 : 0 < s := by linarith
  have final (x : ℝ) (hx : |x| ≤ 15*(K0 b (8/3)*A T0)*(8/3)^2*S4 q*s) :
      |1/2*x| ≤ Cg b*s*A T0 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    calc 1/2*|x| ≤ 1/2*(15*(K0 b (8/3)*A T0)*(8/3)^2*S4 q*s) := by gcongr
      _ = 160/3*K0 b (8/3)*S4 q*s*A T0 := by ring
      _ ≤ 160/3*K0 b (8/3)*S4max*s*A T0 := by
          gcongr
          exact S4_le q
      _ = _ := by rw [Cg]
  constructor
  · have p1 := sum_sh1_of (q := q) (e := e1 q W) (z := (1,1))
      (fun c ↦ 2*(1-c)*sqp1 W 1) (fun i hi ↦ by rw [e1, c1, sqd_one, hi]; ring)
    have p2 := sum_sh2_of (q := q) (e := e1 q W) (z := (1,1))
      (fun c ↦ 2*(2-c)*sqp1 W 2) (fun i hi ↦ by rw [e1, c1, sqd_one, hi]; ring)
    have e : G1 q W P (1,1) = 1/2*TS (e1 q W) q (8/3) (1,1) := by
      rw [G1, TS_split1 a1, TS_split2 b1, p1, p2, v1]
      linear_combination 3*hbal
    rw [e]
    exact final _ t1
  · have p1 := sum_sh1_of (q := q) (e := e2 q W) (z := (1,1))
      (fun c ↦ 2*c*sqp1 W 1) (fun i hi ↦ by rw [e2, c2, sqd_one, hi]; ring)
    have p2 := sum_sh2_of (q := q) (e := e2 q W) (z := (1,1))
      (fun c ↦ 2*c*sqp1 W 2) (fun i hi ↦ by rw [e2, c2, sqd_one, hi]; ring)
    have e : G2 q W P (1,1) = 1/2*TS (e2 q W) q (8/3) (1,1) := by
      rw [G2, TS_split1 a2, TS_split2 b2, p1, p2, v2]
      linear_combination 3*hbal
    rw [e]
    exact final _ t2

/-! ### The Hessian in the box -/

/-- The distance of the Hessian to the contact curvature. -/
def hessError (b s P : ℝ) (A : ℝ → ℝ) (q : Cr) : ℝ := 9*P + 30*K0 b 2*S4 q*s^2*A √2

/-- In the box the Hessian is diagonal with entries `3 W''(z₁)` and `3 W''(z₂)`, up to the pressure
term and the sites beyond the first shell. -/
theorem hess_near (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (hz : z ∈ box b s) (q : Cr) :
    |H11 q W P z - 3*deriv^[2] W z.1| ≤ hessError b s P A q ∧
    |H12 q W P z| ≤ hessError b s P A q ∧
    |H22 q W P z - 3*deriv^[2] W z.2| ≤ hessError b s P A q := by
  obtain ⟨-, -, -, -, z1, -, z2, -, -⟩ := box_bounds hb hs hz
  obtain ⟨-, -, -, a1, a2, a3⟩ := lattice_summable hb hs le_rfl (adm_tail hb hs le_rfl h) hz q
  obtain ⟨-, -, -, t1, t2, t3⟩ :=
    abs_TS_le hb hs one_le_two (adm_tail hb hs one_le_two h) hz q
  obtain ⟨v1, v2, v3, -⟩ := pressure_hessian_le hb (by linarith : 0 < s) h (box_eighth hb hs hz)
  have d1 : deriv^[2] W z.1 = 4*z.1^2*sqp2 W (z.1^2) + 2*sqp1 W (z.1^2) := (adm_deriv hb hs h z1).2
  have d2 : deriv^[2] W z.2 = 4*z.2^2*sqp2 W (z.2^2) + 2*sqp1 W (z.2^2) := (adm_deriv hb hs h z2).2
  have r1 : (1-0)*z.1^2 + 0*z.2^2 = z.1^2 := by ring
  have r2 : (1-1)*z.1^2 + 1*z.2^2 = z.2^2 := by ring
  have final (x y : ℝ) (hx : |x| ≤ 9*P) (hy : |y| ≤ 15*(K0 b 2*A √2)*2^2*S4 q*s^2) :
      |x + 1/2*y| ≤ hessError b s P A q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), hessError]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have p := sum_sh1_of (q := q) (e := e11 q W) (z := z)
      (fun c ↦ 4*(1-c)^2*z.1^2*sqp2 W ((1-c)*z.1^2 + c*z.2^2)
        + 2*(1-c)*sqp1 W ((1-c)*z.1^2 + c*z.2^2)) (fun i hi ↦ by rw [e11, c1, sqd, hi])
    simp only [r1, r2] at p
    have e : H11 q W P z - 3*deriv^[2] W z.1 = P*hV11 z + 1/2*TS (e11 q W) q 2 z := by
      rw [H11, TS_split1 a1, p, d1]
      ring
    rw [e]
    exact final _ _ v1 t1
  · have p := sum_sh1_of (q := q) (e := e12 q W) (z := z)
      (fun c ↦ 4*(1-c)*c*z.1*z.2*sqp2 W ((1-c)*z.1^2 + c*z.2^2))
      (fun i hi ↦ by rw [e12, c1, c2, sqd, hi])
    have e : H12 q W P z = P*hV12 z + 1/2*TS (e12 q W) q 2 z := by
      rw [H12, TS_split1 a2, p]
      ring
    rw [e]
    exact final _ _ v2 t2
  · have p := sum_sh1_of (q := q) (e := e22 q W) (z := z)
      (fun c ↦ 4*c^2*z.2^2*sqp2 W ((1-c)*z.1^2 + c*z.2^2)
        + 2*c*sqp1 W ((1-c)*z.1^2 + c*z.2^2)) (fun i hi ↦ by rw [e22, c2, sqd, hi])
    simp only [r1, r2] at p
    have e : H22 q W P z - 3*deriv^[2] W z.2 = P*hV22 z + 1/2*TS (e22 q W) q 2 z := by
      rw [H22, TS_split1 a3, p, d2]
      ring
    rw [e]
    exact final _ _ v3 t3

end

/-- The error of the Hessian is `o(s²)`, uniformly over the admissible interactions. -/
theorem hessError_small {b η : ℝ} (hb : 1 < b) (hη : 0 < η) : ∃ s₁ ≥ 5, ∀ s ≥ s₁, ∀ W A P,
    Adm b s W A P → ∀ q, hessError b s P A q ≤ η*s^2 := by
  have hK := K0_pos b 2
  have hS := S4max_nonneg
  set D := 30*K0 b 2*S4max with hD
  have hD0 : 0 ≤ D := by positivity
  have h2 : (1:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  obtain ⟨s₀, -, hs₀⟩ := env_small hb h2 0 (by positivity : 0 < η/(2*(D+1)))
  refine ⟨max 5 (max s₀ (18*(5*b+12)/η)), le_max_left _ _, fun s hs W A P h q ↦ ?_⟩
  have hs5 : 5 ≤ s := (le_max_left _ _).trans hs
  have hs1 : s₀ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs2 : 18*(5*b+12)/η ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs0 : 0 < s := by linarith
  have hP := (unit_condition hb hs0 h).2.2
  have hA0 : 0 < A √2 := env_pos h (by positivity)
  have hA : A √2 ≤ η/(2*(D+1)) := by
    have := hs₀ s hs1 W A P h
    rwa [pow_zero, one_mul] at this
  have k1 : 9*P ≤ η/2*s^2 := by
    rw [div_le_iff₀ hη] at hs2
    nlinarith
  have k2 : 30*K0 b 2*S4 q*A √2 ≤ η/2 := by
    calc 30*K0 b 2*S4 q*A √2 ≤ D*A √2 := by
          rw [hD]
          gcongr
          exact S4_le q
      _ ≤ (D+1)*A √2 := by gcongr; linarith
      _ ≤ (D+1)*(η/(2*(D+1))) := by gcongr
      _ = η/2 := by field_simp
  have k3 : 30*K0 b 2*S4 q*A √2*s^2 ≤ η/2*s^2 := by gcongr
  rw [hessError]
  linarith

/-- For large `s` the Hessian of each crystal enthalpy is bounded below and above by multiples of
`s²` on the whole box, uniformly over the admissible interactions. -/
theorem hess_bounds {b : ℝ} (hb : 1 < b) : ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    ∀ q, ∀ z ∈ box b s, ∀ y : ℝ × ℝ, 2*kap b*s^2*(y.1^2+y.2^2) ≤ Qf q W P z y ∧
      Qf q W P z y ≤ (3*(4*b^2+6)+kap b)*s^2*(y.1^2+y.2^2) := by
  have hk := kap_pos hb
  obtain ⟨s₀, h5, hs₀⟩ := hessError_small hb (by positivity : 0 < kap b/2)
  refine ⟨s₀, h5, fun s hs W A P h q z hz y ↦ ?_⟩
  have hs5 : 5 ≤ s := h5.trans hs
  have hE := hs₀ s hs W A P h q
  obtain ⟨n1, n2, n3⟩ := hess_near hb hs5 h hz q
  obtain ⟨-, -, z1, z2, -⟩ := box_bounds hb hs5 hz
  obtain ⟨l1, u1, -⟩ := curvature hb hs5 h z1
  obtain ⟨l2, u2, -⟩ := curvature hb hs5 h z2
  change kap b*s^2 ≤ _ at l1 l2
  set a := H11 q W P z - 3*deriv^[2] W z.1 with ha
  set d := H22 q W P z - 3*deriv^[2] W z.2 with hd
  set m := H12 q W P z with hm
  set E := kap b/2*s^2 with hEdef
  have a1 := abs_le.1 (n1.trans hE)
  have a2 := abs_le.1 (n2.trans hE)
  have a3 := abs_le.1 (n3.trans hE)
  have e : Qf q W P z y = 3*deriv^[2] W z.1*y.1^2 + 3*deriv^[2] W z.2*y.2^2
      + (a*y.1^2 + 2*m*y.1*y.2 + d*y.2^2) := by
    rw [Qf, ha, hd, hm]
    ring
  have q1 := sq_nonneg y.1
  have q2 := sq_nonneg y.2
  have r1 := mul_nonneg (by linarith [a2.1] : 0 ≤ E + m) (sq_nonneg (y.1+y.2))
  have r2 := mul_nonneg (by linarith [a2.2] : 0 ≤ E - m) (sq_nonneg (y.1-y.2))
  have r3 := mul_nonneg (by linarith [a1.1] : 0 ≤ E + a) q1
  have r4 := mul_nonneg (by linarith [a1.2] : 0 ≤ E - a) q1
  have r5 := mul_nonneg (by linarith [a3.1] : 0 ≤ E + d) q2
  have r6 := mul_nonneg (by linarith [a3.2] : 0 ≤ E - d) q2
  have t1 := mul_le_mul_of_nonneg_right l1 q1
  have t2 := mul_le_mul_of_nonneg_right l2 q2
  have t3 := mul_le_mul_of_nonneg_right u1 q1
  have t4 := mul_le_mul_of_nonneg_right u2 q2
  rw [e]
  constructor
  · nlinarith
  · nlinarith

end Crystal.Branch
