-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Family
public import Crystal.Pure.Gap

/-! Leading terms of the two enthalpies near the unit crystals: the gradient at the unit crystal is
the force of the extra HCP shell, and the second derivative is the one of the contacts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
open Crystal.Branch (Wpow)
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

/-- The weighted difference of the two powers at length `TT`; it drives the distortion of HCP. -/
def YY (b s u : ℝ) : ℝ := u*TT^(-s) - b*TT^(-(b*s))

/-- The logarithmic gradient of the length of the extra HCP shell at the unit crystal. -/
def axG : R2 →L[ℝ] ℝ :=
  (-1/2:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (3/2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem axG_apply (e : R2) : axG e = -1/2*e.1 + 3/2*e.2 := by simp [axG]

theorem norm_axG_le : ‖axG‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun e => ?_
  rw [axG_apply, Real.norm_eq_abs]
  have h1 := abs_le.1 (abs_fst_le e)
  have h2 := abs_le.1 (abs_snd_le e)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Second derivatives close to a fixed form -/

section Near
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {y : E}
  {L L' : E →L[ℝ] E →L[ℝ] ℝ} {ε ε' : ℝ}

/-- `f` is twice continuously differentiable at `y`, with second derivative within `ε` of `L`. -/
def Nr (f : E → ℝ) (y : E) (L : E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) : Prop :=
  ContDiffAt ℝ 2 f y ∧ ‖fderiv ℝ (fderiv ℝ f) y - L‖ ≤ ε

theorem Nr.affine (h0 : Nr f y L ε) (hK : Nr g y L' ε') (u : ℝ) :
    Nr (fun w => f w + u*g w) y (L + u • L') (ε + |u| * ε') := by
  refine ⟨h0.1.add (contDiffAt_const.mul hK.1), ?_⟩
  rw [(fderiv_affine h0.1 hK.1 u).2]
  have e : fderiv ℝ (fderiv ℝ f) y + u • fderiv ℝ (fderiv ℝ g) y - (L + u • L') =
      (fderiv ℝ (fderiv ℝ f) y - L) + u • (fderiv ℝ (fderiv ℝ g) y - L') := by
    rw [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h0.2 ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hK.2 (abs_nonneg _)

theorem Nr.congr (h : Nr f y L ε) (e : g =ᶠ[𝓝 y] f) : Nr g y L ε :=
  ⟨h.1.congr_of_eventuallyEq e, by rw [e.fderiv.fderiv_eq]; exact h.2⟩

theorem Nr.mono (h : Nr f y L ε) (hL : L = L') (hε : ε ≤ ε') : Nr f y L' ε' :=
  ⟨h.1, by rw [← hL]; exact h.2.trans hε⟩

theorem Nr_zero (y : E) : Nr (fun _ : E => (0:ℝ)) y 0 0 := by
  refine ⟨contDiffAt_const, ?_⟩
  have h : fderiv ℝ (fun _ : E => (0:ℝ)) = fun _ => 0 := by
    funext w; exact fderiv_const_apply 0
  rw [h, fderiv_const_apply]; simp

theorem Nr_of_le (h : ContDiffAt ℝ 2 f y) (hε : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ ε) : Nr f y 0 ε :=
  ⟨h, by rw [sub_zero]; exact hε⟩

end Near

/-- The second derivative of a contact shell near the unit crystal. -/
theorem contact_Nr {α β σ ρ κ : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (h0 : α*β = 0) (h1 : α+β = 1)
    (hσ : 1 ≤ σ) (hρ : ρ ≤ 1/40) (hκ : ρ*σ ≤ κ) {y : R2} (hy : ‖y-1‖ ≤ ρ) :
    Nr (fun y => (ell α β y)^(-σ/2)) y (σ^2 • ellQ α β)
      (8*(6*(2000*Real.exp (20*(3*κ)))*σ^3*‖y-1‖ + σ)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  have hα4 : |α| ≤ 4 := by linarith
  have hβ4 : |β| ≤ 4 := by linarith
  have hpos : 0 < ell α β y := by
    have := ell_lower hα4 hβ4 h1.ge hρ hy
    rw [h1] at this; linarith
  set M := 2000*Real.exp (20*(3*κ)) with hM
  have hM0 : 0 < M := by positivity
  set q := (ell α β y)^(-(σ+2)/2) with hq
  have hq1 : |q - 1| ≤ M*(σ+2)*‖y-1‖ := by
    have h := (one_shell hα4 hβ4 h1.ge (σ := σ+2) (κ := 3*κ) (by linarith) hρ (by nlinarith) y
      hy).2.2.2.2
    rwa [h1, Real.one_rpow, mul_one] at h
  have e1 : (ell α β y)^(-σ/2-1) = q := by rw [hq]; congr 1; ring
  have e2 : (ell α β y)^(-σ/2-2)*ell α β y = q := by
    rw [← Real.rpow_add_one hpos.ne', hq]; congr 1; ring
  have hfac : |σ*(σ+1)*q - σ^2| ≤ 6*M*σ^3*‖y-1‖ + σ := by
    have h2 : σ*(σ+1)*q - σ^2 = σ*(σ+1)*(q-1) + σ := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ σ*(σ+1)), abs_of_nonneg (by linarith : 0 ≤ σ)]
    have h3 : σ*(σ+1)*|q-1| ≤ σ*(2*σ)*(M*(3*σ)*‖y-1‖) := by
      gcongr
      · linarith
      · refine hq1.trans ?_
        gcongr
        linarith
    linarith [show σ*(2*σ)*(M*(3*σ)*‖y-1‖) = 6*M*σ^3*‖y-1‖ by ring]
  refine ⟨contDiffAt_shell hpos, second_norm_le (by positivity) fun e e' => ?_⟩
  have h4 : (fderiv ℝ (fderiv ℝ fun y => (ell α β y)^(-σ/2)) y - σ^2 • ellQ α β) e e' =
      (σ*(σ+1)*q - σ^2)*ellQ α β e e' := by
    have h5 := (shell_derivs (σ := σ) hpos e e').2
    have h6 : (α*y.1*e.1 + β*y.2*e.2)*(α*y.1*e'.1 + β*y.2*e'.2) =
        ell α β y*(α*e.1*e'.1 + β*e.2*e'.2) := by
      rw [ell]
      linear_combination (y.1*e.1*y.2*e'.2 + y.2*e.2*y.1*e'.1 - y.1^2*e.2*e'.2
        - y.2^2*e.1*e'.1)*h0
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [h5, ellQ_apply, e1]
    linear_combination (σ*(σ+2)*(ell α β y)^(-σ/2-2))*h6 +
      (σ*(σ+2)*(α*e.1*e'.1 + β*e.2*e'.2))*e2
  have h7 : |ellQ α β e e'| ≤ 8*‖e‖*‖e'‖ :=
    (ellQ α β).le_of_opNorm₂_le_of_le (norm_ellQ_le hα4 hβ4) le_rfl le_rfl
  rw [h4, abs_mul]
  calc _ ≤ (6*M*σ^3*‖y-1‖ + σ)*(8*‖e‖*‖e'‖) := by gcongr
    _ = _ := by ring

variable {b c C₁ m s u : ℝ}

theorem ellQ_sum (k : ℝ) : (k • ellQ 1 0 + k • ellQ 0 1) = k • ellQ 1 1 := by
  ext <;> simp [ellQ_apply]

/-- Near the unit crystal the second derivative of the HCP site sum is the one of the contacts, up
to order `s`. -/
theorem SH_Nr (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (K : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ σ, σ = s ∨ σ = b*s → ∀ y : R2, ‖y-1‖ ≤ K*TT^(-s)/s →
      Nr (SH σ) y ((3*σ^2) • ellQ 1 1) (C*s) := by
  obtain ⟨_, C₂, s₂, hT⟩ := hin
  have hb0 : 0 < b := by linarith
  set M := 2000*Real.exp (20*(3*(b*c))) with hM
  set M' := 2000*Real.exp (20*(b*c)) with hM'
  have hM0 : 0 < M := by positivity
  have hM0' : 0 < M' := by positivity
  set D := 8*(6*M*(b^3*(3*|K|)) + b) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨3*|C₂| + 6*D + 12*(M'*b), max s₂ (max 4 (3*|K|/c)), by positivity,
    fun s hs σ hσ y hy => ?_⟩
  obtain ⟨hs2, hs4, hsK⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hsσ : s ≤ σ := by rcases hσ with h | h <;> rw [h]; nlinarith
  have hσb : σ ≤ b*s := by rcases hσ with h | h <;> rw [h]; nlinarith
  have hσ1 : 1 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσ3 : 3 < σ := by linarith
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hsT := s_TT hs0.le
  have hd : ‖y-1‖ ≤ |K| *TT^(-s)/s := hy.trans (by gcongr; exact le_abs_self _)
  have hyc : ‖y-1‖ ≤ c/s := by
    refine hd.trans ?_
    gcongr
    rw [div_le_iff₀ hc] at hsK
    refine le_of_mul_le_mul_right ?_ hs0
    calc |K| *TT^(-s)*s = |K| *(s*TT^(-s)) := by ring
      _ ≤ |K| *3 := by gcongr
      _ ≤ c*s := by linarith
  have hcs : c/s ≤ 1/100 := (div_le_self hc.le (by linarith)).trans hc'
  have hρ : c/s ≤ 1/40 := by linarith
  have hκ : c/s*σ ≤ b*c := by
    calc c/s*σ ≤ c/s*(b*s) := by gcongr
      _ = b*c := by field_simp
  have hyA := box_sub_Adm (hyc.trans hcs)
  have hcub : σ^3*‖y-1‖ ≤ b^3*(3*|K|)*s := by
    calc σ^3*‖y-1‖ ≤ (b*s)^3*(|K| *TT^(-s)/s) := by gcongr
      _ = b^3*|K| *s*(s*TT^(-s)) := by field_simp
      _ ≤ b^3*|K| *s*3 := by gcongr
      _ = _ := by ring
  have contact : ∀ {α β : ℝ}, |α| ≤ 1 → |β| ≤ 1 → α*β = 0 → α+β = 1 →
      Nr (fun y => (ell α β y)^(-σ/2)) y (σ^2 • ellQ α β) (D*s) := fun h1 h2 h3 h4 =>
    (contact_Nr h1 h2 h3 h4 hσ1 hρ hκ hyc).mono rfl (by
      rw [← hM]
      calc 8*(6*M*σ^3*‖y-1‖ + σ) = 8*(6*M*(σ^3*‖y-1‖) + σ) := by ring
        _ ≤ 8*(6*M*(b^3*(3*|K|)*s) + b*s) := by gcongr
        _ = D*s := by rw [hD]; ring)
  have shell : ∀ {α β : ℝ}, |α| ≤ 4 → |β| ≤ 4 → 1 ≤ α+β → σ*(α+β)^(-σ/2) ≤ 3 →
      Nr (fun y => (ell α β y)^(-σ/2)) y 0 (3*(M'*b)*s) := fun {α β} h1 h2 h3 h4 => by
    have h := one_shell h1 h2 h3 hσ1 hρ hκ y hyc
    refine Nr_of_le h.1 (h.2.2.2.1.trans ?_)
    calc M'*σ^2*(α+β)^(-σ/2) = M'*σ*(σ*(α+β)^(-σ/2)) := by ring
      _ ≤ M'*(b*s)*3 := by gcongr
      _ = _ := by ring
  have t := (hT s hs2 σ hσ).2 y (mem_closedBall_iff_norm.2 hyc)
  have t' : Nr (tailH σ) y 0 (3*|C₂| *s) := by
    refine Nr_of_le t.1 (t.2.2.2.trans ?_)
    have h3 : σ*3^(-σ/2) ≤ 3 := (linear_absorbed (by norm_num) hσ0.le).trans (by norm_num)
    calc C₂*s^2*3^(-σ/2) ≤ |C₂| *s^2*3^(-σ/2) := by gcongr; exact le_abs_self _
      _ = |C₂| *s*(s*3^(-σ/2)) := by ring
      _ ≤ |C₂| *s*(σ*3^(-σ/2)) := by gcongr
      _ ≤ |C₂| *s*3 := by gcongr
      _ = _ := by ring
  have a1 := contact (α := 1) (β := 0) (by simp) (by simp) (by simp) (by simp)
  have a2 := contact (α := 0) (β := 1) (by simp) (by simp) (by simp) (by simp)
  have a3 := shell (α := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [one_add_one_eq_two]; exact s_two hσ0.le)
  have a4 := shell (α := -4/3) (β := 4) (by norm_num [abs_le]) (by norm_num) (by norm_num)
    (by rw [show (-4/3+4:ℝ) = 8/3 by norm_num, TT_sq_half]; exact s_TT hσ0.le)
  refine ((((t'.affine a1 3).affine a2 3).affine a3 3).affine a4 1 |>.congr
    (g := SH σ) ?_).mono ?_ ?_
  · filter_upwards [isOpen_Adm.mem_nhds hyA] with z hz
    rw [SH_split_ell hσ3 hz]; ring
  · rw [smul_zero, smul_zero, add_zero, add_zero, zero_add, smul_smul, smul_smul, ellQ_sum]
  · norm_num
    nlinarith

/-- Near the unit crystal the second derivative of the HCP enthalpy is `3s²(b²-u)` times the
Euclidean form, up to order `s`. -/
theorem hess_HH_KH (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (K : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ y : R2, ‖y-1‖ ≤ K*TT^(-s)/s →
      (∀ u ∈ Icc 0 (umax b s), Nr (HH b s u) y ((3*s^2*(b^2-u)) • ellQ 1 1) (C*s)) ∧
      Nr (KH s) y ((-(3*s^2)) • ellQ 1 1) (C*s) := by
  obtain ⟨C, s₀, hC, h⟩ := SH_Nr hb hc hc' hin K
  obtain ⟨CH, hCH0, hCH⟩ := exists_Bd isOpen_Adm volH_smooth
    (isCompact_closedBall (1:R2) (1/100)) fun y hy => box_sub_Adm (mem_closedBall_iff_norm.1 hy)
  have r2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hb0 : 0 < b := by linarith
  refine ⟨(1+b)*C + 6*b*CH, max s₀ (max 4 (300*|K|)), by positivity, fun s hs y hy => ?_⟩
  obtain ⟨hs1, hs4, hsK⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hyc : ‖y-1‖ ≤ 1/100 := by
    refine hy.trans ?_
    rw [div_le_iff₀ hs0]
    have h1 : TT^(-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_lt_TT.le (by linarith)
    calc K*TT^(-s) ≤ |K| *TT^(-s) := by gcongr; exact le_abs_self _
      _ ≤ |K| *1 := by gcongr
      _ ≤ 1/100*s := by linarith [abs_nonneg K]
  have v := hCH y (mem_closedBall_iff_norm.2 hyc)
  have v' : Nr volH y 0 CH := Nr_of_le v.1 v.2.2
  have h1 := h s hs1 s (Or.inl rfl) y hy
  have h2 := h s hs1 (b*s) (Or.inr rfl) y hy
  constructor
  · intro u hu
    have hub : u ≤ b := hu.2.trans (umax_lt hb hs0).le
    refine (((h2.affine v' (Pn b s u)).affine h1 (-u)).congr (g := HH b s u)
      (Eventually.of_forall fun z => by rw [HH]; ring)).mono ?_ ?_
    · rw [smul_zero, add_zero, smul_smul, ← add_smul]; congr 1; ring
    · have h3 : |Pn b s u| ≤ 6*(b*s) := by
        rw [abs_of_nonneg (Pn_nonneg hs0.le hu.2)]
        refine (Pn_le hb hs0.le hu.1).trans ?_
        gcongr
        linarith
      rw [abs_neg, abs_of_nonneg hu.1]
      calc C*s + |Pn b s u| *CH + u*(C*s) ≤ C*s + 6*(b*s)*CH + b*(C*s) := by gcongr
        _ = _ := by ring
  · refine ((((Nr_zero y).affine v' (dP s)).affine h1 (-1)).congr (g := KH s)
      (Eventually.of_forall fun z => by rw [KH]; ring)).mono ?_ ?_
    · rw [smul_zero, add_zero, zero_add, smul_smul]; congr 1; ring
    · have h3 : |dP s| ≤ 6*s := by
        refine (abs_dP_le hs0.le).trans ?_
        gcongr
        linarith
      rw [abs_neg, abs_one, one_mul, zero_add]
      have k1 : 0 ≤ (b-1)*(s*CH) := mul_nonneg (by linarith) (by positivity)
      have k2 : 0 < b*C*s := by positivity
      have k3 : |dP s| *CH ≤ 6*s*CH := by gcongr
      nlinarith

/-! ### The gradients at the unit crystals -/

/-- The gradient of the extra HCP shell at the unit crystal. -/
theorem hasFDerivAt_shellT (σ : ℝ) :
    HasFDerivAt (fun z => (ell (-4/3) 4 z)^(-σ/2)) ((-(σ*TT^(-σ))) • axG) (1:R2) := by
  have e : ell (-4/3) 4 (1:R2) = 8/3 := by norm_num [ell]
  refine (hasFDerivAt_shell (α := -4/3) (β := 4) (σ := σ) (y := 1)
    (by rw [e]; norm_num)).congr_fderiv ?_
  rw [e, Real.rpow_sub_one (by norm_num), TT_sq_half]
  ext <;> simp [ellD_apply, axG_apply] <;> ring

/-- The HCP enthalpy is its part shared with FCC, the extra shell and the tails. -/
theorem HH_near (hb : 1 < b) (hs : 3 < s) (u : ℝ) {z : R2} (hz : z ∈ Adm) :
    HH b s u z = (((nearH b s u z + (ell (-4/3) 4 z)^(-(b*s)/2)) +
      (-u)*(ell (-4/3) 4 z)^(-s/2)) + tailH (b*s) z) + (-u)*tailH s z := by
  have h : ∀ σ : ℝ, √(z.1^2+z.2^2)^(-σ) = (z.1^2+z.2^2)^(-σ/2) := fun σ => by
    rw [sqrt_rpow (by positivity)]
  rw [HH, SH_split_ell (by nlinarith) hz, SH_split_ell hs hz]
  simp only [nearH, Wpow, ell, h, ← sq_rpow_half hz.1.le, ← sq_rpow_half hz.2.1.le,
    one_mul, zero_mul, add_zero, zero_add]
  ring

/-- The FCC enthalpy is its first two shells and the tails. -/
theorem HF_near (hb : 1 < b) (hs : 3 < s) (u : ℝ) {z : ℝ} (hz : 0 < z) :
    HF b s u z = (nearF b s u z + tailF (b*s) z) + (-u)*tailF s z := by
  have h : ∀ σ : ℝ, (√2*z)^(-σ) = (2*z^2)^(-σ/2) := fun σ => by
    rw [← sq_rpow_half (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
  rw [HF, SF_split (by nlinarith) hz, SF_split hs hz]
  simp only [nearF, Wpow, h]
  ring

/-- The two tails of order one together are below the envelope at `TT`. -/
theorem tails_le {C₂ : ℝ} (hb : 1 < b) (hs : 0 < s) :
    |C₂| *s*3^(-(b*s)/2) + u*(|C₂| *s*3^(-s/2)) ≤ |C₂| *(s*th^s*BB b s u) := by
  have h := envelope_ratio (u := u) hb hs.le
  rw [sqrt3_half, sqrt3_half]
  calc _ = |C₂| *s*(√3^(-(b*s)) + u*√3^(-s)) := by ring
    _ ≤ |C₂| *s*(th^s*BB b s u) := by gcongr
    _ = _ := by ring

/-- The gradients at the unit crystals: for HCP the force of the extra shell, for FCC and for all
remainders an exponentially smaller term. -/
theorem forces (hb : 1 < b) (hc : 0 < c) (hin : IN2 b c) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    (∀ u ∈ Icc 0 (umax b s),
      ‖fderiv ℝ (HH b s u) 1 - (s*YY b s u) • axG‖ ≤ C*(s*th^s*BB b s u) ∧
      ‖fderiv ℝ (HF b s u) 1‖ ≤ C*(s*th^s*BB b s u)) ∧
    ‖fderiv ℝ (KH s) 1 - (s*TT^(-s)) • axG‖ ≤ C*(s*3^(-s/2)) := by
  obtain ⟨_, C₂, s₂, hT⟩ := hin
  refine ⟨|C₂|+1, max s₂ 4, by positivity, fun s hs => ?_⟩
  obtain ⟨hs2, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hs3 : 3 < s := by linarith
  have hcs : 0 ≤ c/s := by positivity
  have hT0 : 0 < th^s := Real.rpow_pos_of_pos th_pos _
  have bd : ∀ {x σ : ℝ}, x ≤ C₂*s*3^(-σ/2) → x ≤ |C₂| *s*3^(-σ/2) := fun h =>
    h.trans (by gcongr; exact le_abs_self _)
  obtain ⟨f1, g1⟩ := hT s hs2 s (Or.inl rfl)
  obtain ⟨f2, g2⟩ := hT s hs2 (b*s) (Or.inr rfl)
  have f1 := f1 1 (mem_closedBall_self hcs)
  have f2 := f2 1 (mem_closedBall_self hcs)
  have g1 := g1 1 (mem_closedBall_self hcs)
  have g2 := g2 1 (mem_closedBall_self hcs)
  refine ⟨fun u hu => ⟨?_, ?_⟩, ?_⟩
  · have hB := BB_pos (b := b) (s := s) hu.1
    have h1 := (((((balance_H b s u).add (hasFDerivAt_shellT (b*s))).add
      ((hasFDerivAt_shellT s).const_mul (-u))).add
      (g2.1.differentiableAt (by norm_num)).hasFDerivAt).add
      ((g1.1.differentiableAt (by norm_num)).hasFDerivAt.const_mul (-u)))
    have h2 := (h1.congr_of_eventuallyEq (f₁ := HH b s u) (by
      filter_upwards [isOpen_Adm.mem_nhds one_mem_Adm] with z hz
      exact HH_near hb hs3 u hz)).fderiv
    have h3 : fderiv ℝ (HH b s u) 1 - (s*YY b s u) • axG =
        fderiv ℝ (tailH (b*s)) 1 - u • fderiv ℝ (tailH s) 1 := by
      rw [h2, YY]
      ext <;> simp [axG_apply] <;> ring
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    refine (add_le_add (bd g2.2.2.1) (mul_le_mul_of_nonneg_left (bd g1.2.2.1) hu.1)).trans ?_
    refine (tails_le hb hs0).trans ?_
    gcongr
    linarith
  · have hB := BB_pos (b := b) (s := s) hu.1
    have h1 := (((balance_F b s u).hasFDerivAt).add
      (f2.1.differentiableAt (by norm_num)).hasFDerivAt).add
      ((f1.1.differentiableAt (by norm_num)).hasFDerivAt.const_mul (-u))
    have h2 := (h1.congr_of_eventuallyEq (f₁ := HF b s u) (by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with z hz
      exact HF_near hb hs3 u hz)).fderiv
    have h3 : fderiv ℝ (HF b s u) 1 =
        fderiv ℝ (tailF (b*s)) 1 - u • fderiv ℝ (tailF s) 1 := by
      rw [h2]
      ext; simp; ring
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    refine (add_le_add (bd f2.2.2.1) (mul_le_mul_of_nonneg_left (bd f1.2.2.1) hu.1)).trans ?_
    refine (tails_le hb hs0).trans ?_
    gcongr
    linarith
  · rw [KH_force hs3 (g1.1.differentiableAt (by norm_num)), (hasFDerivAt_shellT s).fderiv]
    have h3 : -((-(s*TT^(-s))) • axG) - fderiv ℝ (tailH s) 1 - (s*TT^(-s)) • axG =
        -fderiv ℝ (tailH s) 1 := by
      rw [neg_smul, neg_neg]; abel
    rw [h3, norm_neg]
    refine (bd g1.2.2.1).trans ?_
    calc |C₂| *s*3^(-s/2) = |C₂| *(s*3^(-s/2)) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The ball of radius `C₁B/s` lies in a ball whose radius does not depend on `u`. -/
theorem zone_le {y : R2} (hb : 1 < b) (hs : 0 < s) (hu : u ∈ Icc 0 (umax b s))
    (hy : ‖y-1‖ ≤ C₁*BB b s u/s) : ‖y-1‖ ≤ |C₁| *(1+b)*TT^(-s)/s := by
  refine hy.trans (div_le_div_of_nonneg_right ?_ hs.le)
  have hB := BB_pos (b := b) (s := s) hu.1
  have h3 := BB_le hb hs.le (hu.2.trans (umax_lt hb hs).le)
  calc C₁*BB b s u ≤ |C₁| *BB b s u := by gcongr; exact le_abs_self _
    _ ≤ |C₁| *((1+b)*TT^(-s)) := by gcongr
    _ = _ := by ring

/-- Leading terms of the gradients and second derivatives of the enthalpies, tested on vectors. -/
theorem hcp_expansion (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ u ∈ Icc 0 (umax b s),
      (∀ e : R2, |fderiv ℝ (HH b s u) 1 e - s*YY b s u*(-1/2*e.1 + 3/2*e.2)| ≤
        C*(s*th^s*BB b s u)*‖e‖) ∧
      ‖fderiv ℝ (HF b s u) 1‖ ≤ C*(s*th^s*BB b s u) ∧
      (∀ e : R2, |fderiv ℝ (KH s) 1 e - s*TT^(-s)*(-1/2*e.1 + 3/2*e.2)| ≤
        C*(s*3^(-s/2))*‖e‖) ∧
      ∀ y : R2, ‖y-1‖ ≤ C₁*BB b s u/s → ∀ e e' : R2,
        |fderiv ℝ (fderiv ℝ (HH b s u)) y e e' - 3*s^2*(b^2-u)*(e.1*e'.1 + e.2*e'.2)| ≤
          C*s*‖e‖*‖e'‖ ∧
        |fderiv ℝ (fderiv ℝ (KH s)) y e e' + 3*s^2*(e.1*e'.1 + e.2*e'.2)| ≤ C*s*‖e‖*‖e'‖ := by
  obtain ⟨C, s₀, hC, h1⟩ := forces hb hc hin
  obtain ⟨C', s₁, hC', h2⟩ := hess_HH_KH hb hc hc' hin (|C₁| *(1+b))
  refine ⟨C + C', max (max s₀ s₁) 1, by positivity, fun s hs u hu => ?_⟩
  obtain ⟨⟨hs0, hs1⟩, hs2⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hsp : 0 < s := by linarith
  have hB := BB_pos (b := b) (s := s) hu.1
  have hθ : 0 < th^s := Real.rpow_pos_of_pos th_pos _
  obtain ⟨a1, a2⟩ := h1 s hs0
  obtain ⟨a3, a4⟩ := a1 u hu
  refine ⟨fun e => ?_, a4.trans (by gcongr; linarith), fun e => ?_, fun y hy e e' => ?_⟩
  · have h := ContinuousLinearMap.le_of_opNorm_le _ a3 e
    simp only [sub_apply, smul_apply, axG_apply, smul_eq_mul, Real.norm_eq_abs] at h
    exact h.trans (by gcongr; linarith)
  · have h := ContinuousLinearMap.le_of_opNorm_le _ a2 e
    simp only [sub_apply, smul_apply, axG_apply, smul_eq_mul, Real.norm_eq_abs] at h
    exact h.trans (by gcongr; linarith)
  · obtain ⟨b1, b2⟩ := h2 s hs1 y (zone_le hb hsp hu hy)
    have k1 := (fderiv ℝ (fderiv ℝ (HH b s u)) y - (3*s^2*(b^2-u)) •
      ellQ 1 1).le_of_opNorm₂_le_of_le (b1 u hu).2 (le_refl ‖e‖) (le_refl ‖e'‖)
    have k2 := (fderiv ℝ (fderiv ℝ (KH s)) y - (-(3*s^2)) •
      ellQ 1 1).le_of_opNorm₂_le_of_le b2.2 (le_refl ‖e‖) (le_refl ‖e'‖)
    simp only [sub_apply, smul_apply, ellQ_apply, smul_eq_mul, Real.norm_eq_abs, one_mul] at k1 k2
    constructor
    · exact k1.trans (by gcongr; linarith)
    · rw [neg_mul, sub_neg_eq_add] at k2
      exact k2.trans (by gcongr; linarith)

end Crystal.Pure
