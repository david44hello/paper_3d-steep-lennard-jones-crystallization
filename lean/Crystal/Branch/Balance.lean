-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.LatticeSums
public import Crystal.Branch.UnitCondition

/-! The balance of the first two shells with the pressure, and the common value of the two pure
crystals up to the tail. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-! ### Splitting the lattice sums -/

/-- The sum of a term over the first shell, as a function of the layer. -/
theorem sum_sh1_of {q : Cr} {e : Ix → ℝ × ℝ → ℝ} {z : ℝ × ℝ} (f : ℝ → ℝ)
    (h : ∀ i, nn q i = 1 → e i z = f ((i.2.2:ℝ)^2)) :
    ∑ i ∈ sh1 q, e i z = 6*f 0 + 6*f 1 := by
  rw [← sum_sh1 q f]
  exact Finset.sum_congr rfl fun i hi ↦ h i (mem_sh1.1 hi)

/-- The sum of a term over the second shell, as a function of the layer. -/
theorem sum_sh2_of {q : Cr} {e : Ix → ℝ × ℝ → ℝ} {z : ℝ × ℝ} (f : ℝ → ℝ)
    (h : ∀ i, nn q i = 2 → e i z = f ((i.2.2:ℝ)^2)) :
    ∑ i ∈ sh2 q, e i z = 6*f 1 := by
  rw [← sum_sh2 q f]
  exact Finset.sum_congr rfl fun i hi ↦ h i (mem_sh2.1 hi)

/-- Splitting off the first shell. -/
theorem TS_split1 {q : Cr} {e : Ix → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hs : Summable fun i : {i : Ix // 1 ≤ nn q i} ↦ |e i z|) :
    TS e q 1 z = ∑ i ∈ sh1 q, e i z + TS e q 2 z :=
  tsum_sh1 (g := fun i ↦ e i z) (summable_abs_iff.1 hs)

/-- Splitting off the second shell. -/
theorem TS_split2 {q : Cr} {e : Ix → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hs : Summable fun i : {i : Ix // 2 ≤ nn q i} ↦ |e i z|) :
    TS e q 2 z = ∑ i ∈ sh2 q, e i z + TS e q (8/3) z :=
  tsum_sh2 (g := fun i ↦ e i z) (summable_abs_iff.1 hs)

/-! ### The balance identity -/

/-- The first derivatives of the interaction at the two shortest distances balance the
pressure. -/
theorem balance {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    deriv W 1 + √2/2*deriv W √2 + 1/√2/2*P = 0 := by
  have h1 := (unit_condition hb hs h).1
  linarith

/-- The balance in terms of the derivatives in the squared distance. -/
theorem balance_sq {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) :
    2*sqp1 W 1 + 2*sqp1 W 2 + 1/√2/2*P = 0 := by
  have h1 := balance hb (by linarith) h
  have h2 := (adm_deriv hb hs h one_pos).1
  have h3 := (adm_deriv hb hs h (t := √2) (by positivity)).1
  have h4 : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
  rw [h2, h3, h4, one_pow] at h1
  linear_combination h1 - sqp1 W 2*h4

/-- The pressure term and the first two shells of either crystal. -/
def Near (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ :=
  P*hcpVol z + 3*W z.1 + 3*W z.2 + 3*W √(z.1^2+z.2^2)

/-- The common value of the first two shells and the pressure term at the unit crystal. -/
def H0 (W : ℝ → ℝ) (P : ℝ) : ℝ := 6*W 1 + 3*W √2 + P*(1/√2)

theorem near_one_eq (W : ℝ → ℝ) (P : ℝ) : Near W P (1,1) = H0 W P := by
  rw [Near, H0, hcpVol_one.1]
  norm_num
  ring

/-- Both first partial derivatives of the near part vanish at the unit crystal. -/
theorem near_stationary {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s)
    (h : Adm b s W A P) : HasFDerivAt (Near W P) (0 : ℝ × ℝ →L[ℝ] ℝ) (1,1) := by
  have hT := adm_tail hb hs le_rfl h
  have hv := (hcpVol_C2 (z := (1,1)) (by simp)).1
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,1) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,1) :=
    hasFDerivAt_snd
  have w1 : HasDerivAt W (2*1*sqp1 W (1^2)) 1 := (hT.deriv_eq one_pos).1
  have k1 : HasFDerivAt (fun y : ℝ × ℝ ↦ W y.1) _ (1,1) := w1.comp_hasFDerivAt ((1,1) : ℝ × ℝ) h1
  have k2 : HasFDerivAt (fun y : ℝ × ℝ ↦ W y.2) _ (1,1) := w1.comp_hasFDerivAt ((1,1) : ℝ × ℝ) h2
  have w2 : HasDerivAt (sqp W) (sqp1 W 2) (((1,1) : ℝ × ℝ).1^2 + ((1,1) : ℝ × ℝ).2^2) := by
    have : ((1,1) : ℝ × ℝ).1^2 + ((1,1) : ℝ × ℝ).2^2 = 2 := by norm_num
    rw [this]
    exact hT.d1 2 two_pos
  have k3 := HasDerivAt.comp_hasFDerivAt (f := fun y : ℝ × ℝ ↦ y.1^2+y.2^2) ((1,1) : ℝ × ℝ) w2
    ((h1.pow 2).add (h2.pow 2))
  have k := (((hv.const_mul P).add (k1.const_mul 3)).add (k2.const_mul 3)).add (k3.const_mul 3)
  have hbal := balance_sq hb hs h
  refine k.congr_fderiv ?_
  rw [hcpVol_one.2.1, hcpVol_one.2.2]
  ext
  · simp
    linear_combination 3*hbal
  · simp
    linear_combination 3*hbal

/-! ### The near part and the tail -/

section

variable {b s P : ℝ} {W A : ℝ → ℝ} {z : ℝ × ℝ}

/-- In the box the crystal enthalpy is the pressure term plus half of the lattice sum. -/
theorem H2_eq_TS (hb : 1 < b) (hs : 5 ≤ s) (hz : z ∈ box b s) (q : Cr) (W : ℝ → ℝ) (P : ℝ) :
    H2 q W P z = P*hcpVol z + 1/2*TS (e0 q W) q 1 z := by
  rw [H2, tsum_ne_zero q fun i ↦ W ‖pt q z i‖, lattice_sum_eq hb hs hz]

/-- In the box each crystal enthalpy is the near part plus half of the sum over the sites with
squared norm at least `8/3`. -/
theorem H2_eq_near (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (hz : z ∈ box b s) (q : Cr) :
    H2 q W P z = Near W P z + 1/2*TS (e0 q W) q (8/3) z := by
  obtain ⟨-, -, -, -, z1, -, z2, -, -⟩ := box_bounds hb hs hz
  have s1 := (lattice_summable hb hs le_rfl (adm_tail hb hs le_rfl h) hz q).1
  have s2 := (lattice_summable hb hs one_le_two (adm_tail hb hs one_le_two h) hz q).1
  have a1 := sum_sh1_of (q := q) (e := e0 q W) (z := z)
    (fun c ↦ sqp W ((1-c)*z.1^2 + c*z.2^2)) (fun i hi ↦ by rw [e0, sqd, hi])
  have a2 := sum_sh2_of (q := q) (e := e0 q W) (z := z)
    (fun c ↦ sqp W ((2-c)*z.1^2 + c*z.2^2)) (fun i hi ↦ by rw [e0, sqd, hi])
  have w1 : sqp W ((1-0)*z.1^2 + 0*z.2^2) = W z.1 := by
    rw [show (1-0)*z.1^2 + 0*z.2^2 = z.1^2 by ring, sqp, sqrt_sq z1.le]
  have w2 : sqp W ((1-1)*z.1^2 + 1*z.2^2) = W z.2 := by
    rw [show (1-1)*z.1^2 + 1*z.2^2 = z.2^2 by ring, sqp, sqrt_sq z2.le]
  have w3 : sqp W ((2-1)*z.1^2 + 1*z.2^2) = W √(z.1^2+z.2^2) := by
    rw [show (2-1)*z.1^2 + 1*z.2^2 = z.1^2+z.2^2 by ring, sqp]
  simp only [w1, w2] at a1
  simp only [w3] at a2
  rw [H2_eq_TS hb hs hz, TS_split1 s1, TS_split2 s2, a1, a2, Near]
  ring

/-- The constant of the tail bounds. -/
def K0 (b n₀ : ℝ) : ℝ := 4*b^2 + exp (5*n₀)

theorem K0_pos (b n₀ : ℝ) : 0 < K0 b n₀ := by
  unfold K0
  positivity

theorem S4_nonneg (q : Cr) : 0 ≤ S4 q := tsum_nonneg fun _ ↦ by positivity

/-- The larger of the two lattice constants. -/
def S4max : ℝ := max (S4 .F) (S4 .H)

theorem S4_le (q : Cr) : S4 q ≤ S4max := by
  cases q
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem S4max_nonneg : 0 ≤ S4max := (S4_nonneg .F).trans (S4_le .F)

/-- The constant in the gradient and the value at the unit crystal. -/
def Cg (b : ℝ) : ℝ := 160/3*K0 b (8/3)*S4max

theorem Cg_nonneg (b : ℝ) : 0 ≤ Cg b := by
  have := K0_pos b (8/3)
  have := S4max_nonneg
  unfold Cg
  positivity

/-- At the unit crystal the two enthalpies equal the same number up to the envelope at the distance
`√(8/3)`. -/
theorem H2_one_near (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) (q : Cr) :
    |H2 q W P (1,1) - H0 W P| ≤ Cg b*A T0 := by
  have hz := one_mem_box hb (by linarith : 0 < s)
  have h1 := (abs_TS_le hb hs (by norm_num) (adm_tail hb hs (by norm_num : (1:ℝ) ≤ 8/3) h) hz q).1
  have hA : 0 < A T0 := by
    have : 0 < T0 := sqrt_pos.2 (by norm_num)
    cases h with
    | pow u h0 _ => unfold Apow; positivity
    | gauss => exact exp_pos _
  have hK := K0_pos b (8/3)
  rw [H2_eq_near hb hs h hz, near_one_eq, add_sub_cancel_left, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc 1/2*|TS (e0 q W) q (8/3) (1,1)|
      ≤ 1/2*(15*(K0 b (8/3)*A T0)*(8/3)^2*S4 q) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 160/3*K0 b (8/3)*S4 q*A T0 := by ring
    _ ≤ 160/3*K0 b (8/3)*S4max*A T0 := by
        gcongr
        exact S4_le q
    _ = _ := by rw [Cg]

end

end Crystal.Branch
