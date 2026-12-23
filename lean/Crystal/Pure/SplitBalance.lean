-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Numbers
public import Crystal.Pure.OneShell
public import Crystal.Pure.SiteSums

/-! The first shells of both crystals split off, the balance of forces at the unit crystal, and
bounds for the derivative of the enthalpies in `u`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
open Crystal.Branch (Wpow)
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

/-! ### Splitting off the first shells -/

theorem hasSum_shell (P : Ix → Prop) [DecidablePred P] (h : {i | P i}.ncard ≠ 0) (v : ℝ) :
    HasSum (fun i => if P i then v else 0) (({i | P i}.ncard : ℝ)*v) := by
  have hf : {i | P i}.Finite := Set.finite_of_ncard_ne_zero h
  have h1 : HasSum (fun i => if P i then v else 0) (∑ i ∈ hf.toFinset, if P i then v else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      have : ¬ P i := by simpa using hi
      simp [this]
  have h2 : (∑ i ∈ hf.toFinset, if P i then v else 0) = ({i | P i}.ncard : ℝ)*v := by
    rw [Finset.sum_congr rfl (g := fun _ => v) (fun i hi => by
      have : P i := by simpa using hi
      simp [this]), Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hf]
  rwa [h2] at h1

theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (σ : ℝ) : (x^2)^(-σ/2) = x^(-σ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

theorem tailF_summable {σ z : ℝ} (hσ : 3 < σ) (hz : 0 < z) :
    Summable fun i : Ix => if 3 ≤ qF i then (qF i*z^2)^(-σ/2) else 0 := by
  classical
  refine ((summable_F hσ hz).indicator {i | 3 ≤ qF i}).congr fun i => ?_
  simp [Set.indicator_apply]

theorem tailH_summable {σ : ℝ} {z : R2} (hσ : 3 < σ) (hz : z ∈ Adm) :
    Summable fun i : Ix => if 3 ≤ aH i + bH i then (ell (aH i) (bH i) z)^(-σ/2) else 0 := by
  classical
  refine ((summable_H hσ hz).indicator {i | 3 ≤ aH i + bH i}).congr fun i => ?_
  simp [Set.indicator_apply]

/-- The FCC site sum is its first two shells and the tail. -/
theorem SF_split {σ z : ℝ} (hσ : 3 < σ) (hz : 0 < z) :
    SF σ z = 6*z^(-σ) + 3*(2*z^2)^(-σ/2) + tailF σ z := by
  classical
  obtain ⟨n1, n2, n3⟩ := shells_F
  have h1 := hasSum_shell (fun i => qF i = 1) (by rw [n1]; norm_num) (z^(-σ))
  have h2 := hasSum_shell (fun i => qF i = 2) (by rw [n2]; norm_num) ((2*z^2)^(-σ/2))
  rw [n1] at h1
  rw [n2] at h2
  have h3 := ((h1.add h2).add (tailF_summable hσ hz).hasSum)
  have h4 : ∀ i : Ix, (qF i*z^2)^(-σ/2) = ((if qF i = 1 then z^(-σ) else 0) +
      if qF i = 2 then (2*z^2)^(-σ/2) else 0) +
        if 3 ≤ qF i then (qF i*z^2)^(-σ/2) else 0 := fun i => by
    rcases n3 i with h | h | h
    · rw [h]; norm_num; exact sq_rpow_half hz.le σ
    · rw [h]; norm_num
    · have a1 : qF i ≠ 1 := by intro h'; linarith
      have a2 : qF i ≠ 2 := by intro h'; linarith
      simp [a1, a2, h]
  rw [SF, tsum_congr h4, h3.tsum_eq, tailF]
  push_cast; ring

/-- The HCP site sum is its first four shells and the tail, all as powers of squared lengths. -/
theorem SH_split_ell {σ : ℝ} {z : R2} (hσ : 3 < σ) (hz : z ∈ Adm) :
    SH σ z = 3*(ell 1 0 z)^(-σ/2) + 3*(ell 0 1 z)^(-σ/2) + 3*(ell 1 1 z)^(-σ/2) +
      (ell (-4/3) 4 z)^(-σ/2) + tailH σ z := by
  classical
  obtain ⟨n1, n2, n3, n4, n5⟩ := shells_H
  have h1 := hasSum_shell (fun i => (aH i, bH i) = ((1:ℝ),(0:ℝ))) (by rw [n1]; norm_num)
    ((ell 1 0 z)^(-σ/2))
  have h2 := hasSum_shell (fun i => (aH i, bH i) = ((0:ℝ),(1:ℝ))) (by rw [n2]; norm_num)
    ((ell 0 1 z)^(-σ/2))
  have h3 := hasSum_shell (fun i => (aH i, bH i) = ((1:ℝ),(1:ℝ))) (by rw [n3]; norm_num)
    ((ell 1 1 z)^(-σ/2))
  have h4 := hasSum_shell (fun i => (aH i, bH i) = ((-4/3:ℝ),(4:ℝ))) (by rw [n4]; norm_num)
    ((ell (-4/3) 4 z)^(-σ/2))
  rw [n1] at h1
  rw [n2] at h2
  rw [n3] at h3
  rw [n4] at h4
  have h5 := (((h1.add h2).add h3).add h4).add (tailH_summable hσ hz).hasSum
  have h6 : ∀ i : Ix, (ell (aH i) (bH i) z)^(-σ/2) =
      ((((if (aH i, bH i) = ((1:ℝ),(0:ℝ)) then (ell 1 0 z)^(-σ/2) else 0) +
      if (aH i, bH i) = ((0:ℝ),(1:ℝ)) then (ell 0 1 z)^(-σ/2) else 0) +
      if (aH i, bH i) = ((1:ℝ),(1:ℝ)) then (ell 1 1 z)^(-σ/2) else 0) +
      if (aH i, bH i) = ((-4/3:ℝ),(4:ℝ)) then (ell (-4/3) 4 z)^(-σ/2) else 0) +
        if 3 ≤ aH i + bH i then (ell (aH i) (bH i) z)^(-σ/2) else 0 := fun i => by
    simp only [Prod.mk.injEq]
    rcases n5 i with h | h
    · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
    · have a1 : ¬ (aH i = 1 ∧ bH i = 0) := by rintro ⟨a, b⟩; linarith
      have a2 : ¬ (aH i = 0 ∧ bH i = 1) := by rintro ⟨a, b⟩; linarith
      have a3 : ¬ (aH i = 1 ∧ bH i = 1) := by rintro ⟨a, b⟩; linarith
      have a4 : ¬ (aH i = -4/3 ∧ bH i = 4) := by rintro ⟨a, b⟩; linarith
      simp only [a1, a2, a3, a4, h, ite_true, ite_false]; ring
  rw [SH, tsum_congr h6, h5.tsum_eq, tailH]
  push_cast; ring

/-- The HCP site sum is its first four shells and the tail. -/
theorem SH_split {σ : ℝ} {z : R2} (hσ : 3 < σ) (hz : z ∈ Adm) :
    SH σ z = 3*z.1^(-σ) + 3*z.2^(-σ) + 3*(z.1^2+z.2^2)^(-σ/2) +
      (4*z.2^2 - 4/3*z.1^2)^(-σ/2) + tailH σ z := by
  have e1 : ell 1 0 z = z.1^2 := by simp [ell]
  have e2 : ell 0 1 z = z.2^2 := by simp [ell]
  have e3 : ell 1 1 z = z.1^2 + z.2^2 := by simp [ell]
  have e4 : ell (-4/3) 4 z = 4*z.2^2 - 4/3*z.1^2 := by simp only [ell]; ring
  rw [SH_split_ell hσ hz, e1, e2, e3, e4, sq_rpow_half hz.1.le, sq_rpow_half hz.2.1.le]

/-! ### Balance of forces at the unit crystal -/

/-- The FCC enthalpy with its first two shells only. -/
def nearF (b s u z : ℝ) : ℝ := Pn b s u*volF z + 6*Wpow b s u z + 3*Wpow b s u (√2*z)

/-- The HCP enthalpy with the shells that it shares with FCC only. -/
def nearH (b s u : ℝ) (z : R2) : ℝ :=
  Pn b s u*volH z + 3*Wpow b s u z.1 + 3*Wpow b s u z.2 + 3*Wpow b s u √(z.1^2+z.2^2)

theorem hasDerivAt_W (b s u : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Wpow b s u) ((-(b*s)*t^(-(b*s)) + u*s*t^(-s))/t) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := -(b*s)) (Or.inl ht.ne')
  have h2 := Real.hasDerivAt_rpow_const (p := -s) (Or.inl ht.ne')
  refine (h1.sub (h2.const_mul u)).congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one ht.ne']; ring

theorem hasDerivAt_volF (z : ℝ) : HasDerivAt volF (3*z^2/√2) z := by
  refine ((hasDerivAt_pow 3 z).div_const √2).congr_deriv ?_
  norm_num

theorem sqrt_two_thirds : √(2/3) = √2/√3 := Real.sqrt_div (by norm_num) 3

theorem volF_one : volF 1 = 1/√2 := by simp [volF]

theorem volH_one : volH 1 = 1/√2 := by
  have h2 : √2*√2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have h30 : √3 ≠ 0 := by positivity
  rw [volH, Prod.fst_one, Prod.snd_one, show (1:ℝ)^2 - 1^2/3 = 2/3 by norm_num, sqrt_two_thirds]
  field_simp
  nlinarith

/-- At the unit crystal both partial derivatives of the HCP volume are equal. -/
theorem hasFDerivAt_volH_one : HasFDerivAt volH
    ((3/(2*√2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) 1 := by
  have h1 : HasFDerivAt (fun y : R2 => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 1 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : R2 => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 1 := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun y : R2 => y.2^2 - y.1^2/3)
      ((2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ - (2/3:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) 1 := by
    refine ((h2.pow 2).sub ((h1.pow 2).mul_const (1/3))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp; ring) |>.congr_fderiv ?_
    ext <;> simp; ring
  have h4 := (((h1.pow 2).const_mul (√3/2)).mul (h3.sqrt (by norm_num)))
  have s2 : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have h30 : √3 ≠ 0 := by positivity
  refine h4.congr_fderiv ?_
  have e : √((1:R2).2^2 - (1:R2).1^2/3) = √2/√3 := by
    rw [← sqrt_two_thirds]; norm_num
  simp only [e]
  ext
  · simp
    field_simp
    nlinarith
  · simp
    field_simp
    nlinarith

theorem Pn_div (b s u : ℝ) :
    Pn b s u/√2 = s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s))) := by
  have h20 : √2 ≠ 0 := by positivity
  rw [Pn]; field_simp

/-- The balancing pressure makes the unit FCC crystal stationary, for every `u`. -/
theorem balance_F (b s u : ℝ) : HasDerivAt (nearF b s u) 0 1 := by
  have h20 : 0 < √2 := by positivity
  have h1 := (hasDerivAt_volF 1).const_mul (Pn b s u)
  have h2 := (hasDerivAt_W b s u one_pos).const_mul 6
  have h3 : HasDerivAt (fun z => Wpow b s u (√2*z)) _ 1 :=
    (hasDerivAt_W b s u (t := √2*1) (by positivity)).comp 1 ((hasDerivAt_id (1:ℝ)).const_mul √2)
  refine ((h1.add h2).add (h3.const_mul 3)).congr_deriv ?_
  have h4 := Pn_div b s u
  simp only [Real.one_rpow, mul_one, one_pow, div_one]
  rw [show Pn b s u*(3/√2) = 3*(Pn b s u/√2) by ring, h4]
  field_simp
  ring

/-- The balancing pressure makes the unit HCP crystal stationary without its extra shell. -/
theorem balance_H (b s u : ℝ) : HasFDerivAt (nearH b s u) (0 : R2 →L[ℝ] ℝ) 1 := by
  have h20 : 0 < √2 := by positivity
  have s2 : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  have g1 : HasFDerivAt (fun y : R2 => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 1 := hasFDerivAt_fst
  have g2 : HasFDerivAt (fun y : R2 => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 1 := hasFDerivAt_snd
  have g3 : HasFDerivAt (fun y : R2 => √(y.1^2+y.2^2))
      ((1/√2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) 1 := by
    refine (((g1.pow 2).add (g2.pow 2)).sqrt (by norm_num)).congr_fderiv ?_
    have e : √((1:R2).1^2 + (1:R2).2^2) = √2 := by norm_num
    simp only [Pi.add_apply, e]
    ext <;> simp
  have e : √((1:R2).1^2 + (1:R2).2^2) = √2 := by norm_num
  have h1 := hasFDerivAt_volH_one.const_mul (Pn b s u)
  have h2 := ((hasDerivAt_W b s u (t := (1:R2).1) (by norm_num)).comp_hasFDerivAt (1:R2)
    g1).const_mul 3
  have h3 := ((hasDerivAt_W b s u (t := (1:R2).2) (by norm_num)).comp_hasFDerivAt (1:R2)
    g2).const_mul 3
  have h4 := ((hasDerivAt_W b s u (t := √((1:R2).1^2 + (1:R2).2^2)) (by rw [e]; exact
    h20)).comp_hasFDerivAt (1:R2) g3).const_mul 3
  refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
  have h5 := Pn_div b s u
  have h6 : Pn b s u = √2*(s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s)))) := by rw [Pn]; ring
  rw [e]
  ext
  · simp [h6]
    field_simp
    rw [s2]; ring
  · simp [h6]
    field_simp
    rw [s2]; ring

/-! ### Bounds for first and second derivatives -/

section Bounds
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : E → ℝ} {y : E} {A B A' B' : ℝ}

/-- `f` is twice continuously differentiable at `y` with derivatives bounded by `A` and `B`. -/
def Bd (f : E → ℝ) (y : E) (A B : ℝ) : Prop :=
  ContDiffAt ℝ 2 f y ∧ ‖fderiv ℝ f y‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B

theorem differentiable_near (h : ContDiffAt ℝ 2 f y) :
    ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w := by
  filter_upwards [h.eventually (by simp)] with w hw
  exact hw.differentiableAt (by norm_num)

theorem differentiable_fderiv (h : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

theorem Bd.mono (h : Bd f y A B) (hA : A ≤ A') (hB : B ≤ B') : Bd f y A' B' :=
  ⟨h.1, h.2.1.trans hA, h.2.2.trans hB⟩

theorem Bd.congr (h : Bd f y A B) (e : g =ᶠ[𝓝 y] f) : Bd g y A B :=
  ⟨h.1.congr_of_eventuallyEq e, by rw [e.fderiv_eq]; exact h.2.1,
    by rw [e.fderiv.fderiv_eq]; exact h.2.2⟩

theorem Bd.add (h : Bd f y A B) (h' : Bd g y A' B') :
    Bd (fun w => f w + g w) y (A+A') (B+B') := by
  have e : fderiv ℝ (fun w => f w + g w) =ᶠ[𝓝 y] fun w => fderiv ℝ f w + fderiv ℝ g w := by
    filter_upwards [differentiable_near h.1, differentiable_near h'.1] with w h1 h2
    exact fderiv_fun_add h1 h2
  refine ⟨h.1.add h'.1, ?_, ?_⟩
  · rw [e.self_of_nhds]
    exact (norm_add_le _ _).trans (add_le_add h.2.1 h'.2.1)
  · rw [e.fderiv_eq, fderiv_fun_add (differentiable_fderiv h.1) (differentiable_fderiv h'.1)]
    exact (norm_add_le _ _).trans (add_le_add h.2.2 h'.2.2)

theorem Bd.const_mul (h : Bd f y A B) (a : ℝ) : Bd (fun w => a*f w) y (|a| * A) (|a| * B) := by
  have e : fderiv ℝ (fun w => a*f w) =ᶠ[𝓝 y] fun w => a • fderiv ℝ f w := by
    filter_upwards [differentiable_near h.1] with w h1
    exact fderiv_const_mul h1 a
  refine ⟨contDiffAt_const.mul h.1, ?_, ?_⟩
  · rw [e.self_of_nhds, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _)
  · have hB : 0 ≤ B := (norm_nonneg _).trans h.2.2
    rw [e.fderiv_eq, fderiv_fun_const_smul (differentiable_fderiv h.1)]
    refine second_norm_le (by positivity) fun v w => ?_
    have h1 : |fderiv ℝ (fderiv ℝ f) y v w| ≤ B*‖v‖*‖w‖ :=
      (fderiv ℝ (fderiv ℝ f) y).le_of_opNorm₂_le_of_le h.2.2 le_rfl le_rfl
    calc |(a • fderiv ℝ (fderiv ℝ f) y) v w| = |a| * |fderiv ℝ (fderiv ℝ f) y v w| := by
          simp [abs_mul]
      _ ≤ |a| * (B*‖v‖*‖w‖) := by gcongr
      _ = |a| * B*‖v‖*‖w‖ := by ring

theorem Bd.comp_linear {f : F → ℝ} (L : E →L[ℝ] F) (hL : ∀ v, ‖L v‖ ≤ ‖v‖)
    (h : Bd f (L y) A B) : Bd (fun w => f (L w)) y A B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans h.2.1
  have hB : 0 ≤ B := (norm_nonneg _).trans h.2.2
  have e : fderiv ℝ (fun w => f (L w)) =ᶠ[𝓝 y] fun w => (fderiv ℝ f (L w)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually (differentiable_near h.1)] with w h1
    exact (h1.hasFDerivAt.comp w L.hasFDerivAt).fderiv
  refine ⟨h.1.comp y L.contDiff.contDiffAt, ?_, ?_⟩
  · rw [e.self_of_nhds]
    refine ContinuousLinearMap.opNorm_le_bound _ hA fun v => ?_
    exact (ContinuousLinearMap.le_of_opNorm_le _ h.2.1 (L v)).trans
      (mul_le_mul_of_nonneg_left (hL v) hA)
  · have h1 : HasFDerivAt (fun w => fderiv ℝ f (L w))
        ((fderiv ℝ (fderiv ℝ f) (L y)).comp L) y :=
      (differentiable_fderiv h.1).hasFDerivAt.comp y L.hasFDerivAt
    have h2 := h1.clm_comp (hasFDerivAt_const L y)
    rw [e.fderiv_eq, h2.fderiv]
    refine second_norm_le hB fun v w => ?_
    have h3 : |fderiv ℝ (fderiv ℝ f) (L y) (L v) (L w)| ≤ B*‖v‖*‖w‖ :=
      (fderiv ℝ (fderiv ℝ f) (L y)).le_of_opNorm₂_le_of_le h.2.2 (hL v) (hL w)
    simpa using h3

/-- A smooth function has uniformly bounded derivatives on a compact set. -/
theorem exists_Bd {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, Bd f y C C := by
  have h1 : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    (hf.fderiv_of_isOpen (m := 1) hU (by norm_cast)).continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (h1.mono hKU)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (h2.mono hKU)
  refine ⟨max 0 (max C1 C2), le_max_left _ _, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact (hf.contDiffAt (hU.mem_nhds (hKU hy))).of_le (by norm_cast)
  · exact (hC1 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

end Bounds

/-! ### The derivative of the enthalpies in `u` -/

theorem box_sub_Adm {y : R2} (hy : ‖y-1‖ ≤ 1/100) : y ∈ Adm := by
  have h1 := abs_le.mp ((abs_fst_le (y-1)).trans hy)
  have h2 := abs_le.mp ((abs_snd_le (y-1)).trans hy)
  simp only [Prod.fst_sub, Prod.fst_one, Prod.snd_sub, Prod.snd_one] at h1 h2
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

theorem box_sub_pos {y : ℝ} (hy : ‖y-1‖ ≤ 1/100) : y ∈ Ioi (0:ℝ) := by
  have h1 := abs_le.mp hy
  exact mem_Ioi.2 (by linarith)

/-- One shell of the power `s` near the unit crystal, with derivatives of order `s` and `s²`. -/
theorem shell_Bd {α β c s : ℝ} (hα : |α| ≤ 4) (hβ : |β| ≤ 4) (h1 : 1 ≤ α+β) (hs : 1 ≤ s)
    (hc : 0 < c) (hc' : c ≤ 1/100) {y : R2} (hy : ‖y-1‖ ≤ c/s) :
    Bd (fun y => (ell α β y)^(-s/2)) y (2000*Real.exp (20*c)*s*(α+β)^(-s/2))
      (2000*Real.exp (20*c)*s^2*(α+β)^(-s/2)) := by
  have hs0 : 0 < s := by linarith
  have h2 : c/s ≤ 1/40 := (div_le_self hc.le hs).trans (by linarith)
  have h := one_shell hα hβ h1 hs h2 (κ := c) (by rw [div_mul_cancel₀ _ hs0.ne']) y hy
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- The enthalpies, their derivatives in `u` and the volumes are twice continuously
differentiable at every point of the box. -/
theorem smooth_box {b c s : ℝ} (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hs : 3 < s) (u : ℝ) :
    (∀ y ∈ closedBall (1:R2) (c/s), ContDiffAt ℝ 2 (HH b s u) y ∧ ContDiffAt ℝ 2 (KH s) y ∧
      ContDiffAt ℝ 2 volH y) ∧
    ∀ y ∈ closedBall (1:ℝ) (c/s), ContDiffAt ℝ 2 (HF b s u) y ∧ ContDiffAt ℝ 2 (KF s) y ∧
      ContDiffAt ℝ 2 volF y := by
  have h1 : c/s ≤ 1/100 := (div_le_self hc.le (by linarith)).trans hc'
  have two : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  constructor
  · intro y hy
    have hU := isOpen_Adm.mem_nhds (box_sub_Adm ((mem_closedBall_iff_norm.1 hy).trans h1))
    exact ⟨((HH_smooth hb hs u).contDiffAt hU).of_le two, ((KH_smooth hs).contDiffAt hU).of_le two,
      (volH_smooth.contDiffAt hU).of_le two⟩
  · intro y hy
    have hU := isOpen_Ioi.mem_nhds (box_sub_pos ((mem_closedBall_iff_norm.1 hy).trans h1))
    exact ⟨((HF_smooth u).contDiffAt hU).of_le two, ((KF_smooth s).contDiffAt hU).of_le two,
      volF_smooth.contDiffAt.of_le two⟩

theorem KH_split {s : ℝ} {z : R2} (hs : 3 < s) (hz : z ∈ Adm) :
    KH s z = ((((dP s*volH z + (-3)*(ell 1 0 z)^(-s/2)) + (-3)*(ell 0 1 z)^(-s/2)) +
      (-3)*(ell 1 1 z)^(-s/2)) + (-1)*(ell (-4/3) 4 z)^(-s/2)) + (-1)*tailH s z := by
  rw [KH, SH_split_ell hs hz]; ring

theorem KF_split {s z : ℝ} (hs : 3 < s) (hz : 0 < z) :
    KF s z = ((dP s*volF z + (-6)*(ell 1 0 (z,z))^(-s/2)) + (-3)*(ell 2 0 (z,z))^(-s/2)) +
      (-1)*tailF s z := by
  rw [KF, SF_split hs hz, ← sq_rpow_half hz.le]
  simp only [ell, one_mul, zero_mul, add_zero]; ring

theorem nearH_diff {s : ℝ} {z : R2} (hz : z ∈ Adm) :
    nearH 1 s 1 z - nearH 1 s 0 z = ((dP s*volH z + (-3)*(ell 1 0 z)^(-s/2)) +
      (-3)*(ell 0 1 z)^(-s/2)) + (-3)*(ell 1 1 z)^(-s/2) := by
  have h : √(z.1^2+z.2^2)^(-s) = (z.1^2+z.2^2)^(-s/2) := by
    rw [sqrt_rpow (by positivity)]
  simp only [nearH, Wpow, Pn, dP, ell, h, ← sq_rpow_half hz.1.le, ← sq_rpow_half hz.2.1.le,
    one_mul, zero_mul, add_zero, zero_add]
  ring

theorem nearF_diff {s z : ℝ} (hz : 0 < z) :
    nearF 1 s 1 z - nearF 1 s 0 z = (dP s*volF z + (-6)*(ell 1 0 (z,z))^(-s/2)) +
      (-3)*(ell 2 0 (z,z))^(-s/2) := by
  have h : (√2*z)^(-s) = (2*z^2)^(-s/2) := by
    rw [← sq_rpow_half (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [nearF, Wpow, Pn, dP, ell, h, ← sq_rpow_half hz.le, one_mul, zero_mul, add_zero]
  ring

theorem one_mem_Adm : (1:R2) ∈ Adm := box_sub_Adm (by norm_num)

/-- At the unit crystal the FCC derivative in `u` has only the tail as force. -/
theorem KF_force {s : ℝ} (hs : 3 < s) (ht : DifferentiableAt ℝ (tailF s) 1) :
    fderiv ℝ (KF s) 1 = -fderiv ℝ (tailF s) 1 := by
  have h1 : HasFDerivAt (fun z => nearF 1 s 1 z - nearF 1 s 0 z) (0:ℝ →L[ℝ] ℝ) 1 := by
    have := ((balance_F 1 s 1).sub (balance_F 1 s 0)).hasFDerivAt
    simpa using! this
  have h2 := h1.sub ht.hasFDerivAt
  rw [zero_sub] at h2
  refine (h2.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with z hz
  rw [KF_split hs hz, ← nearF_diff hz]; simp; ring

/-- At the unit crystal the HCP derivative in `u` has only the extra shell and the tail as
force. -/
theorem KH_force {s : ℝ} (hs : 3 < s) (ht : DifferentiableAt ℝ (tailH s) 1) :
    fderiv ℝ (KH s) 1 =
      -fderiv ℝ (fun z => (ell (-4/3) 4 z)^(-s/2)) 1 - fderiv ℝ (tailH s) 1 := by
  have h1 := ((balance_H 1 s 1).sub (balance_H 1 s 0))
  have h3 : HasFDerivAt (fun z => (ell (-4/3) 4 z)^(-s/2)) _ (1:R2) :=
    hasFDerivAt_shell (by norm_num [ell])
  have h2 := (h1.sub h3.differentiableAt.hasFDerivAt).sub ht.hasFDerivAt
  rw [sub_zero, zero_sub] at h2
  refine (h2.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_Adm.mem_nhds one_mem_Adm] with z hz
  have h4 := nearH_diff (s := s) hz
  rw [KH_split hs hz, ← h4]; simp; ring

/-- Bounds for the derivative of the enthalpies in `u`: small force at the unit crystal, and
derivatives of order `s` and `s²` in the box. -/
theorem K_bounds {b c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) :
    ∃ C s₀ : ℝ, ∀ s ≥ s₀,
    ‖fderiv ℝ (KF s) 1‖ ≤ C*s*3^(-s/2) ∧ ‖fderiv ℝ (KH s) 1‖ ≤ C*s*TT^(-s) ∧
    (∀ y ∈ closedBall (1:R2) (c/s), ContDiffAt ℝ 2 (KH s) y ∧ ‖fderiv ℝ (KH s) y‖ ≤ C*s ∧
      ‖fderiv ℝ (fderiv ℝ (KH s)) y‖ ≤ C*s^2) ∧
    (∀ y ∈ closedBall (1:ℝ) (c/s), ContDiffAt ℝ 2 (KF s) y ∧ ‖fderiv ℝ (KF s) y‖ ≤ C*s ∧
      ‖fderiv ℝ (fderiv ℝ (KF s)) y‖ ≤ C*s^2) := by
  obtain ⟨_, C₂, s₂, hT⟩ := hin
  obtain ⟨CH, hCH0, hCH⟩ := exists_Bd isOpen_Adm volH_smooth
    (isCompact_closedBall (1:R2) (1/100)) fun y hy => box_sub_Adm (mem_closedBall_iff_norm.1 hy)
  obtain ⟨CF, hCF0, hCF⟩ := exists_Bd isOpen_Ioi volF_smooth.contDiffOn
    (isCompact_closedBall (1:ℝ) (1/100)) fun y hy => box_sub_pos (mem_closedBall_iff_norm.1 hy)
  set M := 2000*Real.exp (20*c) with hM
  have hM0 : 0 < M := by positivity
  set K := |C₂| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  have r2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨6*CH + 6*CF + 10*M + K, max s₂ 4, fun s hs => ?_⟩
  have hs2 : s₂ ≤ s := (le_max_left _ _).trans hs
  have hs4 : 4 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs3 : 3 < s := by linarith
  have hss : s ≤ s^2 := by nlinarith
  have hbox : c/s ≤ 1/100 := (div_le_self hc.le hs1).trans hc'
  have hρ : 0 ≤ c/s := by positivity
  obtain ⟨tF, tH⟩ := hT s hs2 s (Or.inl rfl)
  have low1 : ∀ x : ℝ, 1 ≤ x → x^(-s/2) ≤ 1 := fun x hx =>
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have p3 : (0:ℝ) < 3^(-s/2) := by positivity
  have hC2 : C₂ ≤ K := le_abs_self _
  have hdP : |dP s| ≤ 6*s := (abs_dP_le hs0.le).trans (by nlinarith)
  have tail1 : C₂*s*3^(-s/2) ≤ K*s*3^(-s/2) := by gcongr
  have tail1' : K*s*3^(-s/2) ≤ K*s := mul_le_of_le_one_right (by positivity) (low1 3 (by norm_num))
  have tail2 : C₂*s^2*3^(-s/2) ≤ K*s^2 :=
    (by gcongr : C₂*s^2*3^(-s/2) ≤ K*s^2*3^(-s/2)).trans
      (mul_le_of_le_one_right (by positivity) (low1 3 (by norm_num)))
  have shellB : ∀ {α β : ℝ}, |α| ≤ 4 → |β| ≤ 4 → 1 ≤ α+β → ∀ {y : R2}, ‖y-1‖ ≤ c/s →
      Bd (fun y => (ell α β y)^(-s/2)) y (M*s) (M*s^2) := fun hα hβ h1 y hy =>
    (shell_Bd hα hβ h1 hs1 hc hc' hy).mono
      (mul_le_of_le_one_right (by positivity) (low1 _ h1))
      (mul_le_of_le_one_right (by positivity) (low1 _ h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t := tF 1 (mem_closedBall_self hρ)
    rw [KF_force hs3 (t.1.differentiableAt (by norm_num)), norm_neg]
    refine t.2.2.1.trans (tail1.trans ?_)
    gcongr
    linarith
  · have t := tH 1 (mem_closedBall_self hρ)
    have sh := shell_Bd (α := -4/3) (β := 4) (by norm_num [abs_le]) (by norm_num) (by norm_num) hs1
      hc hc' (y := 1) (by simpa using hρ)
    have e : (-4/3+4:ℝ)^(-s/2) = TT^(-s) := by rw [TT_rpow]; norm_num
    have e3 : (3:ℝ)^(-s/2) ≤ TT^(-s) := by
      rw [TT_rpow]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by linarith)
    have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
    rw [KH_force hs3 (t.1.differentiableAt (by norm_num))]
    have a1 := sh.2.1
    rw [e] at a1
    have a2 := t.2.2.1.trans (tail1.trans (by gcongr : K*s*3^(-s/2) ≤ K*s*TT^(-s)))
    calc _ ≤ ‖-fderiv ℝ (fun z => (ell (-4/3) 4 z)^(-s/2)) (1:R2)‖ + ‖fderiv ℝ (tailH s) 1‖ :=
          norm_sub_le _ _
      _ ≤ M*s*TT^(-s) + K*s*TT^(-s) := by rw [norm_neg]; exact add_le_add a1 a2
      _ = (M+K)*s*TT^(-s) := by ring
      _ ≤ _ := by gcongr; linarith
  · intro y hy
    have hy' := mem_closedBall_iff_norm.1 hy
    have hyA := box_sub_Adm (hy'.trans hbox)
    have t := tH y hy
    have v := (hCH y (mem_closedBall_iff_norm.2 (hy'.trans hbox))).const_mul (dP s)
    have b1 := (shellB (α := 1) (β := 0) (by norm_num) (by norm_num) (by norm_num) hy').const_mul (-3)
    have b2 := (shellB (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num) hy').const_mul (-3)
    have b3 := (shellB (α := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num) hy').const_mul (-3)
    have b4 := (shellB (α := -4/3) (β := 4) (by norm_num [abs_le]) (by norm_num) (by norm_num)
      hy').const_mul (-1)
    have b5 := (Bd.mono (A' := K*s) (B' := K*s^2) ⟨t.1, t.2.2.1, t.2.2.2⟩ (tail1.trans tail1')
      tail2).const_mul (-1)
    have h := (((((v.add b1).add b2).add b3).add b4).add b5).congr (g := KH s) (by
      filter_upwards [isOpen_Adm.mem_nhds hyA] with z hz
      exact KH_split hs3 hz)
    norm_num [abs_of_pos] at h
    refine h.mono ?_ ?_
    · have : |dP s| * CH ≤ 6*s*CH := by gcongr
      nlinarith [mul_nonneg hCF0 hs0.le]
    · have : |dP s| * CH ≤ 6*s^2*CH := by
        have : |dP s| ≤ 6*s^2 := hdP.trans (by linarith)
        gcongr
      nlinarith [mul_nonneg hCF0 (sq_nonneg s)]
  · intro y hy
    have hy' := mem_closedBall_iff_norm.1 hy
    have hyA := box_sub_pos (hy'.trans hbox)
    have t := tF y hy
    set L : ℝ →L[ℝ] R2 := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ) with hL
    have hLv : ∀ v : ℝ, L v = (v, v) := fun v => rfl
    have hLn : ∀ v, ‖L v‖ ≤ ‖v‖ := fun v => by rw [hLv, Prod.norm_mk, max_self]
    have hLy : ‖L y - 1‖ ≤ c/s := by
      have : L y - 1 = L (y-1) := by rw [hLv, hLv]; rfl
      rw [this]; exact (hLn _).trans hy'
    have v := (hCF y (mem_closedBall_iff_norm.2 (hy'.trans hbox))).const_mul (dP s)
    have b1 := (Bd.comp_linear L hLn (shellB (α := 1) (β := 0) (by norm_num) (by norm_num)
      (by norm_num) hLy)).const_mul (-6)
    have b2 := (Bd.comp_linear L hLn (shellB (α := 2) (β := 0) (by norm_num) (by norm_num)
      (by norm_num) hLy)).const_mul (-3)
    have b5 := (Bd.mono (A' := K*s) (B' := K*s^2) ⟨t.1, t.2.2.1, t.2.2.2⟩ (tail1.trans tail1')
      tail2).const_mul (-1)
    have h := (((v.add b1).add b2).add b5).congr (g := KF s) (by
      filter_upwards [isOpen_Ioi.mem_nhds hyA] with z hz
      exact KF_split hs3 hz)
    norm_num [abs_of_pos] at h
    refine h.mono ?_ ?_
    · have : |dP s| * CF ≤ 6*s*CF := by gcongr
      nlinarith [mul_nonneg hCH0 hs0.le, mul_pos hM0 hs0]
    · have : |dP s| * CF ≤ 6*s^2*CF := by
        have : |dP s| ≤ 6*s^2 := hdP.trans (by linarith)
        gcongr
      nlinarith [mul_nonneg hCH0 (sq_nonneg s), mul_pos hM0 (pow_pos hs0 2)]

end Crystal.Pure
