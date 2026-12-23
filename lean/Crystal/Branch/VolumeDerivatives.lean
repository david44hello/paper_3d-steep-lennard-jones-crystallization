-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! The volume per site of the two-parameter hexagonal crystal and its first two derivatives. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-- First partial derivative of the volume in the first parameter. -/
def hV1 (z : ℝ × ℝ) : ℝ := √3/2*(2*z.1*hcpH z - z.1^3/(3*hcpH z))

/-- First partial derivative of the volume in the second parameter. -/
def hV2 (z : ℝ × ℝ) : ℝ := √3/2*(z.1^2*z.2/hcpH z)

/-- Second partial derivative of the volume in the first parameter. -/
def hV11 (z : ℝ × ℝ) : ℝ := √3/2*(2*hcpH z - 5*z.1^2/(3*hcpH z) - z.1^4/(9*hcpH z^3))

/-- Mixed second partial derivative of the volume. -/
def hV12 (z : ℝ × ℝ) : ℝ := √3/2*(2*z.1*z.2/hcpH z + z.1^3*z.2/(3*hcpH z^3))

/-- Second partial derivative of the volume in the second parameter. -/
def hV22 (z : ℝ × ℝ) : ℝ := -(√3/6*(z.1^4/hcpH z^3))

/-- The coordinates of a point near `(1,1)`. -/
theorem near_one {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/8) :
    7/8 ≤ z.1 ∧ z.1 ≤ 9/8 ∧ 7/8 ≤ z.2 ∧ z.2 ≤ 9/8 := by
  have h1 : |z.1-1| ≤ 1/8 := (norm_fst_le (z - (1,1))).trans hz
  have h2 : |z.2-1| ≤ 1/8 := (norm_snd_le (z - (1,1))).trans hz
  rw [abs_le] at h1 h2
  exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h2.1], by linarith [h2.2]⟩

/-- Near `(1,1)` the layer distance is at least one half and at most `9/8`. -/
theorem hcpH_bounds {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/8) :
    1/4 ≤ hcpH z^2 ∧ hcpH z^2 = z.2^2 - z.1^2/3 ∧ 1/2 ≤ hcpH z ∧ hcpH z ≤ 9/8 := by
  obtain ⟨a1, a2, a3, a4⟩ := near_one hz
  have h1 : 1/4 ≤ z.2^2 - z.1^2/3 := by nlinarith
  have h2 : hcpH z^2 = z.2^2 - z.1^2/3 := sq_sqrt (by linarith)
  have h3 : 0 ≤ hcpH z := sqrt_nonneg _
  refine ⟨by rw [h2]; exact h1, h2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The derivative of the layer distance. -/
theorem hasFDerivAt_hcpH {z : ℝ × ℝ} (hz : 0 < z.2^2 - z.1^2/3) :
    HasFDerivAt hcpH ((-(z.1/(3*hcpH z))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (z.2/hcpH z) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hne : z.2^2 - z.1^2*(1/3) ≠ 0 := by
    rw [show z.2^2 - z.1^2*(1/3) = z.2^2 - z.1^2/3 by ring]
    exact hz.ne'
  have h3 := ((h2.pow 2).sub ((h1.pow 2).mul_const (1/3))).sqrt hne
  have e (y : ℝ × ℝ) : hcpH y = √(y.2^2 - y.1^2*(1/3)) := by
    rw [hcpH]
    congr 1
    ring
  have hh : hcpH z ≠ 0 := (sqrt_pos.2 hz).ne'
  have h4 : HasFDerivAt hcpH ((1/(2*hcpH z)) • ((2 • z.2^(2-1)) • ContinuousLinearMap.snd ℝ ℝ ℝ
      - (1/3:ℝ) • (2 • z.1^(2-1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    rw [e z]
    exact h3.congr_of_eventuallyEq (Eventually.of_forall e)
  refine h4.congr_fderiv ?_
  ext
  · simp
    field_simp
  · simp
    field_simp

/-- The volume per site has the stated first and second partial derivatives near `(1,1)`, and each
second partial derivative is at most `9` in absolute value. -/
theorem hcpVol_C2 {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/8) :
    HasFDerivAt hcpVol (hV1 z • ContinuousLinearMap.fst ℝ ℝ ℝ
        + hV2 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
      ∧ HasFDerivAt hV1 (hV11 z • ContinuousLinearMap.fst ℝ ℝ ℝ
        + hV12 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
      ∧ HasFDerivAt hV2 (hV12 z • ContinuousLinearMap.fst ℝ ℝ ℝ
        + hV22 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
      ∧ |hV11 z| ≤ 9 ∧ |hV12 z| ≤ 9 ∧ |hV22 z| ≤ 9 := by
  obtain ⟨b1, b2, b3, b4⟩ := hcpH_bounds hz
  obtain ⟨a1, a2, a3, a4⟩ := near_one hz
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hh := hasFDerivAt_hcpH (z := z) (by rw [← b2]; linarith)
  have h0 : hcpH z ≠ 0 := by linarith
  have hi : HasFDerivAt (fun y ↦ (hcpH y)⁻¹) _ z := (hasDerivAt_inv h0).comp_hasFDerivAt z hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 := ((h1.pow 2).const_mul (√3/2)).mul hh
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [hcpVol]
    · ext
      · simp [hV1]
        field_simp
        ring
      · simp [hV2]
        field_simp
  · have h3 := (((h1.const_mul 2).mul hh).sub (((h1.pow 3).mul hi).mul_const (1/3))).const_mul
      (√3/2)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [hV1]
      ring
    · ext
      · simp [hV11]
        field_simp
        ring
      · simp [hV12]
        field_simp
  · have h3 := (((h1.pow 2).mul h2).mul hi).const_mul (√3/2)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [hV2]
      ring
    · ext
      · simp [hV12]
        field_simp
        ring
      · simp [hV22]
        field_simp
        linear_combination 6*b2
  · have s0 : 0 ≤ √3 := sqrt_nonneg _
    have s1 : √3 ≤ 7/4 := by rw [sqrt_le_left (by norm_num)]; norm_num
    set r := (hcpH z)⁻¹ with hr
    have r0 : 0 < r := inv_pos.2 (by linarith)
    have r1 : r ≤ 2 := by rw [hr, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have r3 : r^3 ≤ 8 := by
      calc r^3 ≤ 2^3 := by gcongr
        _ = 8 := by norm_num
    have p2 : z.1^2 ≤ 81/64 := by nlinarith
    have p2' : z.1*z.2 ≤ 81/64 := by nlinarith
    have p4 : z.1^4 ≤ 1.61 := by
      calc z.1^4 = (z.1^2)^2 := by ring
        _ ≤ (81/64)^2 := by gcongr
        _ ≤ _ := by norm_num
    have p4' : z.1^3*z.2 ≤ 1.61 := by
      calc z.1^3*z.2 = z.1^2*(z.1*z.2) := by ring
        _ ≤ (81/64)*(81/64) := by gcongr
        _ ≤ _ := by norm_num
    have z1 : 0 < z.1 := by linarith
    have z2 : 0 < z.2 := by linarith
    have q1 : z.1^2*r ≤ 81/64*2 := by gcongr
    have q2 : z.1^4*r^3 ≤ 1.61*8 := by gcongr
    have q3 : (z.1*z.2)*r ≤ 81/64*2 := by gcongr
    have q4 : (z.1^3*z.2)*r^3 ≤ 1.61*8 := by gcongr
    have q1' : 0 < z.1^2*r := by positivity
    have q2' : 0 < z.1^4*r^3 := by positivity
    have q3' : 0 < (z.1*z.2)*r := by positivity
    have q4' : 0 < (z.1^3*z.2)*r^3 := by positivity
    have e1 : hV11 z = √3/2*(2*hcpH z - 5/3*(z.1^2*r) - 1/9*(z.1^4*r^3)) := by
      rw [hV11, hr]
      field_simp
    have e2 : hV12 z = √3/2*(2*((z.1*z.2)*r) + 1/3*((z.1^3*z.2)*r^3)) := by
      rw [hV12, hr]
      field_simp
    have e3 : hV22 z = -(√3/6*(z.1^4*r^3)) := by
      rw [hV22, hr]
      field_simp
    have mul_bd (c x y B : ℝ) (hc : 0 ≤ c) (hc' : c ≤ y) (hx : |x| ≤ B) : |c*x| ≤ y*B := by
      rw [abs_mul, abs_of_nonneg hc]
      have := abs_nonneg x
      gcongr
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      refine (mul_bd _ _ (7/8) 6 (by positivity) (by linarith) ?_).trans (by norm_num)
      rw [abs_le]
      constructor <;> linarith
    · rw [e2]
      refine (mul_bd _ _ (7/8) 10 (by positivity) (by linarith) ?_).trans (by norm_num)
      rw [abs_le]
      constructor <;> linarith
    · rw [e3, abs_neg]
      refine (mul_bd _ _ (7/24) 13 (by positivity) (by linarith) ?_).trans (by norm_num)
      rw [abs_le]
      constructor <;> linarith

/-- The layer distance of the unit crystal. -/
theorem hcpH_one : hcpH (1,1) = √2/√3 := by
  rw [hcpH, ← sqrt_div (by norm_num)]
  norm_num

/-- The volume per site of the unit crystal, and its two equal first partial derivatives. -/
theorem hcpVol_one : hcpVol (1,1) = 1/√2 ∧ hV1 (1,1) = 3/2*(1/√2) ∧ hV2 (1,1) = 3/2*(1/√2) := by
  have h2 : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have h3 : √3^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have p2 : √2 ≠ 0 := by positivity
  have p3 : √3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcpVol, hcpH_one]
    field_simp
    linear_combination h2
  · rw [hV1, hcpH_one]
    field_simp
    linear_combination 6*h2 - h3
  · rw [hV2, hcpH_one]
    field_simp
    linear_combination h3

end Crystal.Branch
