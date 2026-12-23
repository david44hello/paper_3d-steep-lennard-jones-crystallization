-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.SplitBalance

/-! The parts of the two site sums beyond squared length three, with their first two derivatives,
are small near the unit crystal. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Crystal.Pure

/-! ### A uniform bound for weighted tails -/

/-- The inverse fourth power of the index size, summed over all sites. -/
def sizSum : ℝ := ∑' i : Ix, (siz i)^(-(2:ℝ))

theorem sizSum_nonneg : 0 ≤ sizSum :=
  tsum_nonneg fun i => Real.rpow_nonneg (by linarith [one_le_siz i]) _

/-- A power of a number at least three is at most the same power of three times a square. -/
theorem rpow_tail {q τ : ℝ} (hq : 3 ≤ q) (hτ : 2 ≤ τ) :
    q^(-τ) ≤ 9*3^(-τ)*q^(-(2:ℝ)) := by
  have h1 : 1 ≤ q/3 := by linarith
  have h2 : (q/3)^(-τ) ≤ (q/3)^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 : ∀ r : ℝ, q^r = 3^r*(q/3)^r := fun r => by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
  have h4 : (3:ℝ)^(-(2:ℝ)) = 1/9 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have h5 : (0:ℝ) < 3^(-τ) := by positivity
  rw [h3 (-τ), h3 (-(2:ℝ)), h4]
  calc (3:ℝ)^(-τ)*(q/3)^(-τ) ≤ 3^(-τ)*(q/3)^(-(2:ℝ)) := by gcongr
    _ = _ := by ring

/-- A squared length is nearly the unit squared length when both squared spacings are near one. -/
theorem lin_near {ε : ℝ} {y : R2} (h1 : |y.1-1| ≤ ε) (h2 : |y.2-1| ≤ ε) (i : Ix) :
    (aH i + bH i)*(1-30*ε) ≤ aH i*y.1 + bH i*y.2 := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have a1 : |aH i| ≤ 4*siz i := aH_upper i
  have a2 : |bH i| ≤ siz i := by rw [abs_of_nonneg (bH_nonneg i)]; exact bH_upper i
  have a3 : siz i/6 ≤ aH i + bH i := abH_lower i
  have hs := one_le_siz i
  have b1 : |aH i*(y.1-1)| ≤ 4*siz i*ε := by rw [abs_mul]; gcongr
  have b2 : |bH i*(y.2-1)| ≤ siz i*ε := by rw [abs_mul]; gcongr
  have c1 := (abs_le.mp b1).1
  have c2 := (abs_le.mp b2).1
  have c3 : siz i/6*ε ≤ (aH i + bH i)*ε := by gcongr
  nlinarith

/-- Shrinking by a small relative amount costs an exponential factor. -/
theorem shrink_rpow {x r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hr : 0 ≤ r) :
    (1-x)^(-r) ≤ Real.exp (2*x*r) := by
  have h1 : Real.exp (-(2*x)) ≤ 1-x := by
    have h4 := Real.add_one_le_exp (2*x)
    have h5 : Real.exp (-(2*x))*Real.exp (2*x) = 1 := by rw [← Real.exp_add]; simp
    have h6 := Real.exp_pos (-(2*x))
    by_contra hc
    push Not at hc
    nlinarith
  calc (1-x)^(-r) ≤ (Real.exp (-(2*x)))^(-r) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 (by linarith)
    _ = Real.exp (2*x*r) := by rw [← Real.exp_mul]; congr 1; ring

/-- A site sum over squared lengths at least three with weights of degree `k` at most two. -/
theorem siteSum_tail_le {w : Ix → ℝ} {k : ℕ} (hk : k ≤ 2) (hw : ∀ i, |w i| ≤ 16*siz i^k)
    (h0 : ∀ i, ¬ 3 ≤ aH i + bH i → w i = 0) {τ ε κ : ℝ} (hτ : 2 ≤ τ) {y : R2}
    (h1 : |y.1-1| ≤ ε) (h2 : |y.2-1| ≤ ε) (hε : ε ≤ 1/60) (hκ : 60*ε*(τ+k) ≤ κ) :
    |siteSum w (τ+k) y| ≤ 186624*sizSum*Real.exp κ*3^(-τ) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h1
  have hS := (siz_summable (r := 2) (by norm_num)).hasSum.mul_left (186624*Real.exp κ*3^(-τ))
  have hp3 : (0:ℝ) < 3^(-τ) := by positivity
  have key : 186624*sizSum*Real.exp κ*3^(-τ) =
      186624*Real.exp κ*3^(-τ)*∑' i : Ix, (siz i)^(-(2:ℝ)) := by unfold sizSum; ring
  rw [key, ← Real.norm_eq_abs, siteSum]
  refine tsum_of_norm_bounded hS fun i => ?_
  have hs := one_le_siz i
  have hs0 : 0 < siz i := by linarith
  by_cases hq : 3 ≤ aH i + bH i
  · set q := aH i + bH i with hqd
    have hq0 : 0 < q := by linarith
    have a3 : siz i/6 ≤ q := abH_lower i
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have L1 : q*(1-30*ε) ≤ aH i*y.1 + bH i*y.2 := lin_near h1 h2 i
    have L2 : 0 < 1-30*ε := by linarith
    have L3 : (aH i*y.1 + bH i*y.2)^(-(τ+k)) ≤ q^(-(τ+k))*Real.exp κ := by
      calc (aH i*y.1 + bH i*y.2)^(-(τ+k)) ≤ (q*(1-30*ε))^(-(τ+k)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) L1 (by linarith)
        _ = q^(-(τ+k))*(1-30*ε)^(-(τ+k)) := Real.mul_rpow hq0.le L2.le
        _ ≤ q^(-(τ+k))*Real.exp κ := by
            gcongr
            refine (shrink_rpow (by linarith) (by linarith) (by linarith)).trans ?_
            exact Real.exp_le_exp.2 (by linarith)
    have L4 : siz i^k ≤ 36*q^k := by
      calc siz i^k ≤ (6*q)^k := by gcongr; linarith
        _ = 6^k*q^k := mul_pow _ _ _
        _ ≤ 6^2*q^k := by gcongr; norm_num
        _ = 36*q^k := by norm_num
    have L5 : q^k*q^(-(τ+k)) = q^(-τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; ring
    have L6 : q^(-(2:ℝ)) ≤ 36*siz i^(-(2:ℝ)) := by
      calc q^(-(2:ℝ)) ≤ (siz i/6)^(-(2:ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) a3 (by norm_num)
        _ = 36*siz i^(-(2:ℝ)) := by
            rw [Real.div_rpow hs0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 6)]
            norm_num
            ring
    have L7 := rpow_tail hq hτ
    have L8 : 0 ≤ (aH i*y.1 + bH i*y.2)^(-(τ+k)) :=
      Real.rpow_nonneg (le_trans (by positivity) L1) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg L8]
    calc |w i| * (aH i*y.1 + bH i*y.2)^(-(τ+k))
        ≤ (16*(36*q^k))*(q^(-(τ+k))*Real.exp κ) := by
          gcongr
          exact (hw i).trans (by gcongr)
      _ = 576*Real.exp κ*(q^k*q^(-(τ+k))) := by ring
      _ = 576*Real.exp κ*q^(-τ) := by rw [L5]
      _ ≤ 576*Real.exp κ*(9*3^(-τ)*(36*siz i^(-(2:ℝ)))) := by
          gcongr
          exact L7.trans (by gcongr)
      _ = _ := by ring
  · rw [h0 i hq, zero_mul, norm_zero]
    positivity

/-! ### The HCP tail -/

/-- The indicator of squared lengths at least three. -/
def tw (i : Ix) : ℝ := if 3 ≤ aH i + bH i then 1 else 0

theorem tw_abs (i : Ix) : |tw i| ≤ 1*siz i^0 := by
  unfold tw; split_ifs <;> simp

theorem tw_zero {i : Ix} (h : ¬ 3 ≤ aH i + bH i) : tw i = 0 := ite_eq_right h

/-- The squares of both spacings. -/
def sqs (z : R2) : R2 := (z.1^2, z.2^2)

theorem tailH_eq (σ : ℝ) (z : R2) : tailH σ z = 1/2*siteSum tw (σ/2) (sqs z) := by
  rw [tailH, siteSum, div_eq_mul_one_div, mul_comm]
  congr 1
  refine tsum_congr fun i => ?_
  unfold tw sqs ell
  split_ifs <;> simp [neg_div]

theorem hasFDerivAt_sqs (z : R2) : HasFDerivAt sqs
    (((2*z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    z := by
  have h1 : HasFDerivAt (fun y : R2 => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : R2 => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  refine ((h1.pow 2).prodMk (h2.pow 2)).congr_fderiv ?_
  ext <;> simp

/-- The derivative of a weighted site sum in the spacings. -/
theorem hasFDerivAt_sqSum {k : ℕ} {w : Ix → ℝ} {A τ : ℝ} (hw : ∀ i, |w i| ≤ A*siz i^k)
    (hτ : 3 < 2*τ - 2*k) {z : R2} (hz : z ∈ Adm) :
    HasFDerivAt (fun z => siteSum w τ (sqs z))
      ((-(2*τ)*(z.1*siteSum (fun i => w i*aH i) (τ+1) (sqs z))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(2*τ)*(z.2*siteSum (fun i => w i*bH i) (τ+1) (sqs z))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h := (hasFDerivAt_siteSum hw hτ (y := sqs z) (sq_mem_Cone hz)).comp z (hasFDerivAt_sqs z)
  refine h.congr_fderiv ?_
  ext <;> simp <;> ring

theorem abs_sq_sub {t ρ : ℝ} (hρ : ρ ≤ 1) (h : |t-1| ≤ ρ) : |t^2-1| ≤ 3*ρ := by
  have h' := abs_le.mp h
  rw [abs_le]; constructor <;> nlinarith

/-- The derivative of the HCP tail. -/
theorem tailH_first {σ : ℝ} (hσ : 4 ≤ σ) {y : R2} (hy : y ∈ Adm) :
    HasFDerivAt (tailH σ)
      ((-(σ/2)*(y.1*siteSum (fun i => tw i*aH i) (σ/2+1) (sqs y))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(σ/2)*(y.2*siteSum (fun i => tw i*bH i) (σ/2+1) (sqs y))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have hτ0 : 3 < 2*(σ/2) - 2*((0:ℕ):ℝ) := by push_cast; linarith
  refine (((hasFDerivAt_sqSum tw_abs hτ0 hy).const_mul (1/2)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => tailH_eq σ x)).congr_fderiv ?_
  ext <;> simp <;> ring

/-- One coordinate of the second derivative of the HCP tail. -/
def tailCoord (τ x x1 x2 p r r' : ℝ) (v : R2) (v0 : ℝ) : ℝ :=
  -τ*(x*(-(2*(τ+1))*(x1*r)*v.1 + -(2*(τ+1))*(x2*r')*v.2) + p*v0)

/-- The second derivative of the HCP tail. -/
theorem tailH_second {σ : ℝ} (hσ : 4 ≤ σ) {z : R2} (hz : z ∈ Adm) (v w : R2) :
    fderiv ℝ (fderiv ℝ (tailH σ)) z v w =
      tailCoord (σ/2) z.1 z.1 z.2 (siteSum (fun i => tw i*aH i) (σ/2+1) (sqs z))
        (siteSum (fun i => tw i*aH i*aH i) (σ/2+1+1) (sqs z))
        (siteSum (fun i => tw i*aH i*bH i) (σ/2+1+1) (sqs z)) v v.1*w.1 +
      tailCoord (σ/2) z.2 z.1 z.2 (siteSum (fun i => tw i*bH i) (σ/2+1) (sqs z))
        (siteSum (fun i => tw i*bH i*aH i) (σ/2+1+1) (sqs z))
        (siteSum (fun i => tw i*bH i*bH i) (σ/2+1+1) (sqs z)) v v.2*w.2 := by
  have hτ1 : 3 < 2*(σ/2+1) - 2*((0+1:ℕ):ℝ) := by push_cast; linarith
  have g1 : HasFDerivAt (fun y : R2 => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have g2 : HasFDerivAt (fun y : R2 => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have ea := hasFDerivAt_sqSum (coeff_a tw_abs) hτ1 hz
  have eb := hasFDerivAt_sqSum (coeff_b tw_abs) hτ1 hz
  have d2 := (((g1.fun_mul ea).const_mul (-(σ/2))).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (((g2.fun_mul eb).const_mul (-(σ/2))).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have d3 := d2.congr_of_eventuallyEq (f₁ := fderiv ℝ (tailH σ)) (by
    filter_upwards [isOpen_Adm.mem_nhds hz] with y hy
    exact (tailH_first hσ hy).fderiv)
  rw [d3.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, tailCoord]

theorem tailCoord_le {τ x x1 x2 p r r' v0 B : ℝ} {v : R2} (hτ : 2 ≤ τ) (hx : |x| ≤ 2)
    (hx1 : |x1| ≤ 2) (hx2 : |x2| ≤ 2) (hp : |p| ≤ B) (hr : |r| ≤ B) (hr' : |r'| ≤ B)
    (hv0 : |v0| ≤ ‖v‖) : |tailCoord τ x x1 x2 p r r' v v0| ≤ 25*τ^2*B*‖v‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hp
  have hτn : 0 ≤ τ := by linarith
  have hτ1n : 0 ≤ 2*(τ+1) := by linarith
  have k1 : |-(2*(τ+1))*(x1*r)*v.1| ≤ 2*(τ+1)*(2*B)*‖v‖ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ1n, abs_mul]
    gcongr
    exact abs_fst_le v
  have k2 : |-(2*(τ+1))*(x2*r')*v.2| ≤ 2*(τ+1)*(2*B)*‖v‖ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ1n, abs_mul]
    gcongr
    exact abs_snd_le v
  have k3 : |x*(-(2*(τ+1))*(x1*r)*v.1 + -(2*(τ+1))*(x2*r')*v.2)| ≤
      2*(2*(τ+1)*(2*B)*‖v‖ + 2*(τ+1)*(2*B)*‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul hx ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _) (by norm_num)
  have k4 : |p*v0| ≤ B*‖v‖ := by rw [abs_mul]; gcongr
  have k5 := (abs_add_le (x*(-(2*(τ+1))*(x1*r)*v.1 + -(2*(τ+1))*(x2*r')*v.2)) (p*v0)).trans
    (add_le_add k3 k4)
  have hBv : 0 ≤ B*‖v‖ := by positivity
  have k6 : τ*(16*τ+17) ≤ 25*τ^2 := by nlinarith
  rw [tailCoord, abs_mul, abs_neg, abs_of_nonneg hτn]
  calc _ ≤ τ*(2*(2*(τ+1)*(2*B)*‖v‖ + 2*(τ+1)*(2*B)*‖v‖) + B*‖v‖) :=
        mul_le_mul_of_nonneg_left k5 hτn
    _ = τ*(16*τ+17)*(B*‖v‖) := by ring
    _ ≤ (25*τ^2)*(B*‖v‖) := mul_le_mul_of_nonneg_right k6 hBv
    _ = _ := by ring

/-- The size of the weighted tails that occur in the HCP tail and its first two derivatives. -/
theorem tail_sums {b s σ : ℝ} (hs : 4 ≤ s) (h1 : s ≤ σ) (h2 : σ ≤ b*s) {z : R2}
    (hz : ‖z-1‖ ≤ 1/100/s) :
    let B := 186624*sizSum*Real.exp (2*b)*3^(-(σ/2))
    |siteSum tw (σ/2) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*aH i) (σ/2+1) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*bH i) (σ/2+1) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*aH i*aH i) (σ/2+1+1) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*aH i*bH i) (σ/2+1+1) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*bH i*aH i) (σ/2+1+1) (sqs z)| ≤ B ∧
    |siteSum (fun i => tw i*bH i*bH i) (σ/2+1+1) (sqs z)| ≤ B := by
  intro B
  have hs0 : 0 < s := by linarith
  have hρ : 1/100/s ≤ 1/400 := by
    rw [div_le_iff₀ hs0]; linarith
  have hτ2 : 2 ≤ σ/2 := by linarith
  have q1 : |(sqs z).1-1| ≤ 3*(1/100/s) :=
    abs_sq_sub (by linarith) (by simpa using (abs_fst_le (z-1)).trans hz)
  have q2 : |(sqs z).2-1| ≤ 3*(1/100/s) :=
    abs_sq_sub (by linarith) (by simpa using (abs_snd_le (z-1)).trans hz)
  have hκ : ∀ k : ℕ, k ≤ 2 → 60*(3*(1/100/s))*(σ/2+k) ≤ 2*b := fun k hk => by
    have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    have e : 60*(3*(1/100/s))*(σ/2+k) = 9/5*(σ/2+k)/s := by field_simp; ring
    rw [e, div_le_iff₀ hs0]
    nlinarith
  have big : ∀ {x A : ℝ} (i : Ix) (k : ℕ), A ≤ 16 → x ≤ A*siz i^k → x ≤ 16*siz i^k :=
    fun i k hA hx => hx.trans (by have := one_le_siz i; gcongr)
  have hε : 3*(1/100/s) ≤ 1/60 := by linarith
  have bd1 : ∀ {w : Ix → ℝ}, (∀ i, |w i| ≤ 16*siz i^1) → (∀ i, ¬ 3 ≤ aH i + bH i → w i = 0) →
      |siteSum w (σ/2+1) (sqs z)| ≤ B := fun hw h0 => by
    have := siteSum_tail_le (k := 1) (by norm_num) hw h0 hτ2 q1 q2 hε (hκ 1 (by norm_num))
    rwa [Nat.cast_one] at this
  have bd2 : ∀ {w : Ix → ℝ}, (∀ i, |w i| ≤ 16*siz i^2) → (∀ i, ¬ 3 ≤ aH i + bH i → w i = 0) →
      |siteSum w (σ/2+1+1) (sqs z)| ≤ B := fun hw h0 => by
    have := siteSum_tail_le (k := 2) le_rfl hw h0 hτ2 q1 q2 hε (hκ 2 le_rfl)
    rwa [show σ/2+(2:ℕ) = σ/2+1+1 by push_cast; ring] at this
  have wa := coeff_a tw_abs
  have wb := coeff_b tw_abs
  refine ⟨?_, bd1 (fun i => big i 1 (by norm_num) (wa i)) (fun i h => by simp [tw_zero h]),
    bd1 (fun i => big i 1 (by norm_num) (wb i)) (fun i h => by simp [tw_zero h]),
    bd2 (fun i => big i 2 (by norm_num) (coeff_a wa i)) (fun i h => by simp [tw_zero h]),
    bd2 (fun i => big i 2 (by norm_num) (coeff_b wa i)) (fun i h => by simp [tw_zero h]),
    bd2 (fun i => big i 2 (by norm_num) (coeff_a wb i)) (fun i h => by simp [tw_zero h]),
    bd2 (fun i => big i 2 (by norm_num) (coeff_b wb i)) (fun i h => by simp [tw_zero h])⟩
  have := siteSum_tail_le (k := 0) (by norm_num) (fun i => big i 0 (by norm_num) (tw_abs i))
    (fun i => tw_zero) hτ2 q1 q2 hε (hκ 0 (by norm_num))
  rwa [Nat.cast_zero, add_zero] at this

theorem tailH_contDiffAt {σ : ℝ} (hσ : 4 ≤ σ) {z : R2} (hz : z ∈ Adm) :
    ContDiffAt ℝ 2 (tailH σ) z := by
  have hτ0 : 3 < 2*(σ/2) - 2*((0:ℕ):ℝ) := by push_cast; linarith
  have c1 : ContDiffOn ℝ 2 (siteSum tw (σ/2)) Cone := by
    exact_mod_cast siteSum_smooth_nat 2 0 tw 1 (σ/2) tw_abs hτ0
  have c2 : ContDiffAt ℝ 2 sqs z := by
    unfold sqs; apply ContDiff.contDiffAt; fun_prop
  have c3 : ContDiffAt ℝ 2 (siteSum tw (σ/2)) (sqs z) :=
    c1.contDiffAt (isOpen_Cone.mem_nhds (sq_mem_Cone hz))
  have c4 : ContDiffAt ℝ 2 (fun z => siteSum tw (σ/2) (sqs z)) z := c3.comp z c2
  have c5 : ContDiffAt ℝ 2 (fun z => 1/2*siteSum tw (σ/2) (sqs z)) z := contDiffAt_const.mul c4
  exact c5.congr_of_eventuallyEq (Eventually.of_forall fun x => tailH_eq σ x)

/-- The HCP tail and its first two derivatives near the unit crystal. -/
theorem tailH_bound {b s σ : ℝ} (hb : 1 < b) (hs : 4 ≤ s) (h1 : s ≤ σ) (h2 : σ ≤ b*s) {z : R2}
    (hz : ‖z-1‖ ≤ 1/100/s) :
    TailBound (100*b^2*(186624*sizSum*Real.exp (2*b))) s σ (tailH σ) z := by
  have hs0 : 0 < s := by linarith
  have hσ4 : 4 ≤ σ := by linarith
  have hρ : 1/100/s ≤ 1/400 := by
    rw [div_le_iff₀ hs0]; linarith
  have hzA : z ∈ Adm := box_sub_Adm (hz.trans (by linarith))
  have z1 : |z.1-1| ≤ 1/400 := by simpa using (abs_fst_le (z-1)).trans (hz.trans hρ)
  have z2 : |z.2-1| ≤ 1/400 := by simpa using (abs_snd_le (z-1)).trans (hz.trans hρ)
  have n1 : |z.1| ≤ 2 := by
    have := abs_le.mp z1
    rw [abs_le]; constructor <;> linarith
  have n2 : |z.2| ≤ 2 := by
    have := abs_le.mp z2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨b0, pa, pb, paa, pab, pba, pbb⟩ := tail_sums hs h1 h2 hz
  have hτ2 : 2 ≤ σ/2 := by linarith
  have hτn : 0 ≤ σ/2 := by linarith
  have hτs : σ/2 ≤ b*s/2 := by linarith
  have hS := sizSum_nonneg
  have e3 : (3:ℝ)^(-σ/2) = 3^(-(σ/2)) := by rw [neg_div]
  set B := 186624*sizSum*Real.exp (2*b)*3^(-(σ/2)) with hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans b0
  have hbb : b ≤ b^2 := by nlinarith
  have hb2 : 1 ≤ b^2 := by linarith
  refine ⟨tailH_contDiffAt hσ4 hzA, ?_, ?_, ?_⟩
  · have hC : 100*b^2*(186624*sizSum*Real.exp (2*b))*3^(-σ/2) = 100*b^2*B := by
      rw [e3, hB]; ring
    rw [hC, tailH_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    nlinarith
  · have hC : 100*b^2*(186624*sizSum*Real.exp (2*b))*s*3^(-σ/2) = 100*b^2*(s*B) := by
      rw [e3, hB]; ring
    rw [hC, (tailH_first hσ4 hzA).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
    generalize siteSum (fun i => tw i*aH i) (σ/2+1) (sqs z) = p at pa
    generalize siteSum (fun i => tw i*bH i) (σ/2+1) (sqs z) = q at pb
    have t1 : |-(σ/2)*(z.1*p)*e.1| ≤ (b*s/2)*(2*B)*‖e‖ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτn, abs_mul]
      gcongr
      exact abs_fst_le e
    have t2 : |-(σ/2)*(z.2*q)*e.2| ≤ (b*s/2)*(2*B)*‖e‖ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτn, abs_mul]
      gcongr
      exact abs_snd_le e
    have t3 : 2*b ≤ 100*b^2 := by linarith
    calc _ = |-(σ/2)*(z.1*p)*e.1 + -(σ/2)*(z.2*q)*e.2| := by simp
      _ ≤ (b*s/2)*(2*B)*‖e‖ + (b*s/2)*(2*B)*‖e‖ := (abs_add_le _ _).trans (add_le_add t1 t2)
      _ = 2*b*(s*B*‖e‖) := by ring
      _ ≤ 100*b^2*(s*B*‖e‖) := mul_le_mul_of_nonneg_right t3 (by positivity)
      _ = _ := by ring
  · have hC : 100*b^2*(186624*sizSum*Real.exp (2*b))*s^2*3^(-σ/2) = 100*(b*s)^2*B := by
      rw [e3, hB]; ring
    rw [hC]
    refine second_norm_le (by positivity) fun v w => ?_
    rw [tailH_second hσ4 hzA]
    have o1 := tailCoord_le hτ2 n1 n1 n2 pa paa pab (abs_fst_le v)
    have o2 := tailCoord_le hτ2 n2 n1 n2 pb pba pbb (abs_snd_le v)
    have hτs2 : (σ/2)^2 ≤ (b*s/2)^2 := by gcongr
    have hP : 0 ≤ B*‖v‖*‖w‖ := by positivity
    have t3 : 50*(σ/2)^2 ≤ 100*(b*s)^2 := by nlinarith [sq_nonneg (b*s)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 25*(σ/2)^2*B*‖v‖*‖w‖ + 25*(σ/2)^2*B*‖v‖*‖w‖ :=
          add_le_add (mul_le_mul o1 (abs_fst_le w) (abs_nonneg _) (by positivity))
            (mul_le_mul o2 (abs_snd_le w) (abs_nonneg _) (by positivity))
      _ = 50*(σ/2)^2*(B*‖v‖*‖w‖) := by ring
      _ ≤ 100*(b*s)^2*(B*‖v‖*‖w‖) := mul_le_mul_of_nonneg_right t3 hP
      _ = _ := by ring

/-! ### The FCC tail -/

/-- The FCC tail is a multiple of one power of the spacing. -/
theorem tailF_scale (σ z : ℝ) :
    tailF σ z = tailF σ 1*(ell 1 0 (z,z))^(-σ/2) := by
  have h : ∀ i : Ix, (if 3 ≤ qF i then (qF i*z^2)^(-σ/2) else 0) =
      (z^2)^(-σ/2)*(if 3 ≤ qF i then (qF i*1^2)^(-σ/2) else 0) := fun i => by
    split_ifs with hq
    · rw [Real.mul_rpow (by linarith) (sq_nonneg z), one_pow, mul_one, mul_comm]
    · rw [mul_zero]
  have e : ell 1 0 (z,z) = z^2 := by simp [ell]
  rw [tailF, tailF, tsum_congr h, tsum_mul_left, e]; ring

theorem tailF_one {σ : ℝ} (hσ : 4 ≤ σ) : |tailF σ 1| ≤ 18*sizSum*3^(-σ/2) := by
  have hS := (siz_summable (r := 2) (by norm_num)).hasSum.mul_left (36*(3:ℝ)^(-σ/2))
  have h : ‖∑' i : Ix, if 3 ≤ qF i then (qF i*1^2)^(-σ/2) else 0‖ ≤
      36*(3:ℝ)^(-σ/2)*∑' i : Ix, (siz i)^(-(2:ℝ)) := by
    refine tsum_of_norm_bounded hS fun i => ?_
    have hs := one_le_siz i
    have hs0 : 0 < siz i := by linarith
    split_ifs with hq
    · have a3 : siz i/2 ≤ qF i := qF_lower i
      have hq0 : 0 < qF i := by linarith
      have L6 : (qF i)^(-(2:ℝ)) ≤ 4*siz i^(-(2:ℝ)) := by
        calc (qF i)^(-(2:ℝ)) ≤ (siz i/2)^(-(2:ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) a3 (by norm_num)
          _ = 4*siz i^(-(2:ℝ)) := by
              rw [Real.div_rpow hs0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
              norm_num
              ring
      have L7 := rpow_tail hq (τ := σ/2) (by linarith)
      rw [one_pow, mul_one, neg_div, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
      calc (qF i)^(-(σ/2)) ≤ 9*3^(-(σ/2))*(4*siz i^(-(2:ℝ))) := L7.trans (by gcongr)
        _ = _ := by ring
    · rw [norm_zero]; positivity
  rw [tailF, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  rw [sizSum]; ring

/-- The FCC tail and its first two derivatives near the unit crystal. -/
theorem tailF_bound {b s σ : ℝ} (hb : 1 < b) (hs : 4 ≤ s) (h1 : s ≤ σ) (h2 : σ ≤ b*s) {z : ℝ}
    (hz : ‖z-1‖ ≤ 1/100/s) :
    TailBound (18*sizSum*(2000*Real.exp (20*b))*b^2) s σ (tailF σ) z := by
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  have hσ0 : 0 < σ := by linarith
  have hρ : 1/100/s ≤ 1/400 := by
    rw [div_le_iff₀ hs0]; linarith
  set L : ℝ →L[ℝ] R2 := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ) with hL
  have hLv : ∀ v : ℝ, L v = (v, v) := fun v => rfl
  have hLn : ∀ v, ‖L v‖ ≤ ‖v‖ := fun v => by rw [hLv, Prod.norm_mk, max_self]
  have hLz : ‖L z - 1‖ ≤ 1/100/s := by
    have : L z - 1 = L (z-1) := by rw [hLv, hLv]; rfl
    rw [this]; exact (hLn _).trans hz
  have hκ : 1/100/s*σ ≤ b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; nlinarith
  have sh := one_shell (α := 1) (β := 0) (σ := σ) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (hρ.trans (by norm_num)) hκ (L z) hLz
  simp only [add_zero, Real.one_rpow, mul_one] at sh
  obtain ⟨s1, s2, s3, s4, -⟩ := sh
  set M := 2000*Real.exp (20*b) with hM
  have hM0 : 0 < M := by positivity
  have hT := tailF_one (h1.trans' hs)
  set T := tailF σ 1 with hTd
  have hS := sizSum_nonneg
  set D := 18*sizSum*3^(-σ/2) with hD
  have hD0 : 0 ≤ D := by positivity
  have B := ((Bd.comp_linear L hLn ⟨s1, s3, s4⟩).const_mul T).congr (g := tailF σ)
    (Eventually.of_forall fun y => tailF_scale σ y)
  have hb2 : 1 ≤ b^2 := by nlinarith
  have hbb : b ≤ b^2 := by nlinarith
  refine ⟨B.1, ?_, B.2.1.trans ?_, B.2.2.trans ?_⟩
  · rw [tailF_scale σ z,Real.norm_eq_abs, abs_mul]
    calc |T| * |(ell 1 0 (z,z))^(-σ/2)| ≤ D*M := by gcongr; exact s2
      _ ≤ D*M*b^2 := le_mul_of_one_le_right (by positivity) hb2
      _ = _ := by rw [hD]; ring
  · calc |T| * (M*σ) ≤ D*(M*(b*s)) := by gcongr
      _ = b*(D*M*s) := by ring
      _ ≤ b^2*(D*M*s) := by gcongr
      _ = _ := by rw [hD]; ring
  · calc |T| * (M*σ^2) ≤ D*(M*(b*s)^2) := by gcongr
      _ = _ := by rw [hD]; ring

/-! ### The second input -/

theorem TailBound.mono {C C' s σ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (h : TailBound C s σ f y) (hC : C ≤ C') (hs : 0 ≤ s) :
    TailBound C' s σ f y := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨h0, h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- Both site sums converge, and both tails are small to second order in the box. -/
theorem in2 (b c : ℝ) (hb : 1 < b) (hc' : c ≤ 1/100) : IN2 b c := by
  refine ⟨fun σ hσ => ⟨fun z hz => summable_F hσ hz, fun z hz => summable_H hσ hz⟩, ?_⟩
  set C₁ := 18*sizSum*(2000*Real.exp (20*b))*b^2
  set C₂ := 100*b^2*(186624*sizSum*Real.exp (2*b))
  refine ⟨max C₁ C₂, 4, fun s hs σ hσ => ?_⟩
  have hs0 : 0 < s := by linarith
  have h1 : s ≤ σ := by rcases hσ with h | h <;> rw [h]; nlinarith
  have h2 : σ ≤ b*s := by rcases hσ with h | h <;> rw [h]; nlinarith
  have hr : c/s ≤ 1/100/s := by gcongr
  exact ⟨fun y hy => (tailF_bound hb hs h1 h2
      ((mem_closedBall_iff_norm.1 hy).trans hr)).mono (le_max_left _ _) hs0.le,
    fun y hy => (tailH_bound hb hs h1 h2
      ((mem_closedBall_iff_norm.1 hy).trans hr)).mono (le_max_right _ _) hs0.le⟩

end Crystal.Pure
