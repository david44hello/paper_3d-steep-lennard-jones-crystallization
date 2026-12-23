-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Crossing
public import Crystal.Pure.HCPExpansion
public import Crystal.Pure.PressureAsymptotics

/-! The leading distortion of the HCP branch, the much smaller one of the FCC branch, and the side
on which the axial ratio lies at zero pressure and at the crossing. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

variable {b c C₁ m s u : ℝ}

/-! ### A linear equation in the plane -/

theorem norm_le_ellQ (x : R2) : ‖x‖ ≤ ‖ellQ 1 1 x‖ := by
  have h1 : ‖x.1‖ ≤ ‖ellQ 1 1 x‖ := by
    have h := (ellQ 1 1 x).le_opNorm (1, 0)
    rw [ellQ_apply] at h
    simpa using h
  have h2 : ‖x.2‖ ≤ ‖ellQ 1 1 x‖ := by
    have h := (ellQ 1 1 x).le_opNorm (0, 1)
    rw [ellQ_apply] at h
    simpa using h
  exact max_le h1 h2

theorem ellQ_dir (k : ℝ) : ellQ 1 1 (k • ((1,-3) : R2)) = (-(2*k)) • axG := by
  ext <;> simp [ellQ_apply, axG_apply] <;> ring

/-- A vector is known up to `ε/D` if `D` times its Euclidean form is a multiple of `axG` up to
`ε`. -/
theorem solve_axG {D k ε : ℝ} {x : R2} (hD : 0 < D) (h : ‖D • ellQ 1 1 x + k • axG‖ ≤ ε) :
    ‖x - (k/(2*D)) • ((1,-3) : R2)‖ ≤ ε/D := by
  have e : D • ellQ 1 1 (x - (k/(2*D)) • ((1,-3) : R2)) = D • ellQ 1 1 x + k • axG := by
    rw [map_sub, ellQ_dir, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  have h1 := norm_le_ellQ (x - (k/(2*D)) • ((1,-3) : R2))
  rw [← e, norm_smul, Real.norm_eq_abs, abs_of_pos hD] at h
  rw [le_div_iff₀ hD]
  nlinarith

/-! ### The distortion -/

/-- The HCP branch leaves the unit crystal in the direction `(1,-3)`, with leading coefficient
`Y/(6s(b²-u))`. -/
theorem shape_H (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ m : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      ∀ u ∈ Icc 0 (umax b s),
        ‖zH u - 1 - (YY b s u/(6*s*(b^2-u))) • ((1,-3) : R2)‖ ≤ C*BB b s u/s^2 := by
  obtain ⟨C, s₁, hC, h1⟩ := forces hb hc hin
  obtain ⟨C', s₂, hC', h2⟩ := hess_HH_KH hb hc hc' hin (|C₁| *(1+b))
  have hbb : 0 < b^2-b := by nlinarith
  refine ⟨(C'*|C₁| + 17*C)/(3*(b^2-b)), max (max s₁ s₂) 1, by positivity,
    fun s hs zH hG u hu => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hB := BB_pos (b := b) (s := s) hu.1
  have hn := hG.near u hu
  have hr : 0 ≤ C₁*BB b s u/s := (norm_nonneg _).trans hn
  obtain ⟨g1, _⟩ := (h1 s hs1).1 u hu
  have hN : ∀ w ∈ closedBall (1:R2) (C₁*BB b s u/s),
      Nr (HH b s u) w ((3*s^2*(b^2-u)) • ellQ 1 1) (C'*s) := fun w hw =>
    (h2 s hs2 w (zone_le hb hs0 hu (mem_closedBall_iff_norm.1 hw))).1 u hu
  have h3 := Crystal.Branch.tt_a (convex_closedBall _ _) (fun w hw => (hN w hw).1) _
    (fun w hw => (hN w hw).2) (mem_closedBall_iff_norm.2 hn) (mem_closedBall_self hr)
  rw [hG.critical hu] at h3
  have hgap := (curvature_gap hb hs0 hu.2).1
  have hD : 0 < 3*s^2*(b^2-u) := mul_pos (by positivity) (by linarith)
  have hsn : s*‖zH u - 1‖ ≤ |C₁| *BB b s u := by
    rw [le_div_iff₀ hs0] at hn
    calc s*‖zH u - 1‖ = ‖zH u - 1‖*s := mul_comm _ _
      _ ≤ C₁*BB b s u := hn
      _ ≤ _ := by gcongr; exact le_abs_self _
  have hsth := s_th hs0.le
  have h4 : ‖(3*s^2*(b^2-u)) • ellQ 1 1 (zH u - 1) + (s*YY b s u) • axG‖ ≤
      (C'*|C₁| + 17*C)*BB b s u := by
    have e : (3*s^2*(b^2-u)) • ellQ 1 1 (zH u - 1) + (s*YY b s u) • axG =
        -(0 - fderiv ℝ (HH b s u) 1 - ((3*s^2*(b^2-u)) • ellQ 1 1) (zH u - 1)) -
          (fderiv ℝ (HH b s u) 1 - (s*YY b s u) • axG) := by
      rw [smul_apply]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add h3 g1).trans ?_
    calc C'*s*‖zH u - 1‖ + C*(s*th^s*BB b s u)
        = C'*(s*‖zH u - 1‖) + C*(s*th^s*BB b s u) := by ring
      _ ≤ C'*(|C₁| *BB b s u) + C*(17*BB b s u) := by gcongr
      _ = _ := by ring
  have h5 := solve_axG hD h4
  have hne : b^2-u ≠ 0 := by linarith
  rw [show s*YY b s u/(2*(3*s^2*(b^2-u))) = YY b s u/(6*s*(b^2-u)) by field_simp; ring] at h5
  refine h5.trans ?_
  calc (C'*|C₁| + 17*C)*BB b s u/(3*s^2*(b^2-u))
      ≤ (C'*|C₁| + 17*C)*BB b s u/(3*s^2*(b^2-b)) := by gcongr
    _ = _ := by field_simp

/-- The FCC branch stays exponentially closer to the unit crystal. -/
theorem shape_F (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zF, Good b c C₁ m s 1 (HF b s) zF →
      ∀ u ∈ Icc 0 (umax b s), |zF u - 1| ≤ C*th^s*BB b s u/s := by
  obtain ⟨C, s₁, hC, h1⟩ := forces hb hc hin
  refine ⟨C/m, max s₁ 4, by positivity, fun s hs zF hG u hu => ?_⟩
  obtain ⟨hs1, hs4⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hB := BB_pos (b := b) (s := s) hu.1
  have hθ : 0 < th^s := Real.rpow_pos_of_pos th_pos _
  have h2 := Crystal.Branch.tt_c (convex_closedBall (1:ℝ) (c/s))
    (fun w hw => ((smooth_box hb hc hc' (by linarith : 3 < s) u).2 w hw).1) (hG.low u hu)
    (hG.mem_box hu) (mem_closedBall_self (by positivity))
  rw [hG.critical hu, zero_sub] at h2
  have h3 : (-fderiv ℝ (HF b s u) 1) (zF u - 1) ≤ C*(s*th^s*BB b s u)*‖zF u - 1‖ :=
    (Real.le_norm_self _).trans (ContinuousLinearMap.le_of_opNorm_le _
      (by rw [norm_neg]; exact ((h1 s hs1).1 u hu).2) _)
  have h4 : m*s^2*‖zF u - 1‖ ≤ C*(s*th^s*BB b s u) := by
    rcases (norm_nonneg (zF u - 1)).eq_or_lt with h | h
    · rw [← h, mul_zero]; positivity
    · refine le_of_mul_le_mul_right ?_ h
      calc _ = m*s^2*‖zF u - 1‖^2 := by ring
        _ ≤ _ := h2.trans h3
  rw [← Real.norm_eq_abs, le_div_iff₀ hs0, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hm]
  refine le_of_mul_le_mul_right ?_ hs0
  linarith [show ‖zF u - 1‖*s*m*s = m*s^2*‖zF u - 1‖ by ring,
    show C*(s*th^s*BB b s u) = C*th^s*BB b s u*s by ring]

/-! ### Order of the two spacings -/

theorem YY_eq_lam (b s u : ℝ) : YY b s u = TT^(-s)*(u - b*lam b s) := by
  have h := lam_mul b s
  rw [YY]; linear_combination b*h

theorem lam_small (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ : ℝ, ∀ s ≥ s₀, lam b s ≤ ε :=
  eventually_atTop.1 (((base_tendsto one_lt_TT (k := b-1) (by linarith)).eventually
    (gt_mem_nhds hε)).mono fun _ h => le_of_lt h)

theorem th_tendsto : Tendsto (fun s : ℝ => th^s) atTop (𝓝 0) :=
  tendsto_rpow_atTop_of_base_lt_one th (by linarith [th_pos])
    (by rw [th, Real.sqrt_lt' one_pos]; norm_num)

/-- Where `Y` is not small against `B`, its sign decides which spacing of the HCP branch is the
larger one. -/
theorem order_of_YY (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ m : ℝ)
    {η : ℝ} (hη : 0 < η) : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      ∀ u ∈ Icc 0 (umax b s), (η*BB b s u ≤ YY b s u → (zH u).2 < (zH u).1) ∧
        (YY b s u ≤ -(η*BB b s u) → (zH u).1 < (zH u).2) := by
  obtain ⟨C, s₁, hC, h1⟩ := shape_H hb hc hc' hin C₁ m
  refine ⟨max s₁ (3*C*b^2/η + 1), fun s hs zH hG u hu => ?_⟩
  obtain ⟨hs1, hs2⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hq : 0 ≤ 3*C*b^2/η := by positivity
  have hs0 : 0 < s := by linarith
  have hB := BB_pos (b := b) (s := s) hu.1
  have hgap := curvature_gap hb hs0 hu.2
  have hg0 : 0 < b^2-u := by linarith [hgap.1, hgap.2]
  have hg1 : b^2-u ≤ b^2 := by linarith [hu.1]
  have hb2 : 0 < b^2 := by positivity
  have hsη : 3*C*b^2 < s*η := by
    have : 3*C*b^2/η < s := by linarith
    rwa [div_lt_iff₀ hη] at this
  have h2 := h1 s hs1 zH hG u hu
  have h3 := abs_le.1 ((abs_fst_le _).trans h2)
  have h4 := abs_le.1 ((abs_snd_le _).trans h2)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_one, Prod.snd_one, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one] at h3 h4
  set k := YY b s u/(6*s*(b^2-u)) with hk
  have key : C*BB b s u/s^2 < 2*(η*BB b s u/(6*s*b^2)) := by
    rw [show 2*(η*BB b s u/(6*s*b^2)) = (η*BB b s u)/(3*s*b^2) by field_simp; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h5 : 3*C*b^2*(BB b s u*s) < s*η*(BB b s u*s) :=
      mul_lt_mul_of_pos_right hsη (by positivity)
    nlinarith
  constructor
  · intro hY
    have h5 : η*BB b s u/(6*s*b^2) ≤ k := by
      rw [hk]
      gcongr
      exact le_trans (by positivity) hY
    linarith [h3.1, h4.2]
  · intro hY
    have h5 : η*BB b s u/(6*s*b^2) ≤ -k := by
      rw [hk, ← neg_div]
      have : η*BB b s u ≤ -YY b s u := by linarith
      gcongr
      exact le_trans (by positivity) this
    linarith [h3.2, h4.1]

/-- The first spacing is the larger one for `u ≥ (2b+1)λ`, in particular at zero pressure, and the
smaller one for `u ≤ (b+1)λ/2`. -/
theorem order_of_u (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hin : IN2 b c) (C₁ m : ℝ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ zH, Good b c C₁ m s 1 (HH b s) zH →
      (zH (umax b s)).2 < (zH (umax b s)).1 ∧
      ∀ u ∈ Icc 0 (umax b s), ((2*b+1)*lam b s ≤ u → (zH u).2 < (zH u).1) ∧
        (u ≤ (b+1)/2*lam b s → (zH u).1 < (zH u).2) := by
  obtain ⟨s₁, h1⟩ := order_of_YY hb hc hc' hin C₁ m (η := 1/2) (by norm_num)
  obtain ⟨s₂, h2⟩ := order_of_YY hb hc hc' hin C₁ m (η := (b-1)/(b+3))
    (div_pos (by linarith) (by linarith))
  obtain ⟨s₃, h3⟩ := lam_small hb (ε := 2*b/3/(2*b+1)) (by positivity)
  refine ⟨max (max s₁ s₂) (max s₃ 0), fun s hs zH hG => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, hs3, hs0⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have a1 : ∀ u ∈ Icc 0 (umax b s), (2*b+1)*lam b s ≤ u → (zH u).2 < (zH u).1 :=
    fun u hu h => (h1 s hs1 zH hG u hu).1 (by
      rw [YY_eq_lam, BB_eq_lam]
      calc 1/2*(TT^(-s)*(u + lam b s)) = TT^(-s)*(1/2*(u + lam b s)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) pT.le)
  have hum : umax b s ∈ Icc 0 (umax b s) := ⟨(umax_pos hb hs0).le, le_rfl⟩
  refine ⟨a1 _ hum ?_, fun u hu => ⟨a1 u hu, fun h => (h2 s hs2 zH hG u hu).2 ?_⟩⟩
  · refine le_trans ?_ (umax_ge hb hs0)
    have := h3 s hs3
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · rw [YY_eq_lam, BB_eq_lam]
    have hb3 : 0 < b+3 := by linarith
    have h4 : u - b*lam b s ≤ -((b-1)/(b+3)*(u + lam b s)) := by
      rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hb3]
      nlinarith
    calc TT^(-s)*(u - b*lam b s) ≤ TT^(-s)*(-((b-1)/(b+3)*(u + lam b s))) :=
          mul_le_mul_of_nonneg_left h4 pT.le
      _ = _ := by ring

/-! ### The axial ratio -/

/-- The axial ratio of the HCP crystal with spacings `y`. -/
def axr (y : R2) : ℝ := 2*√(y.2^2 - y.1^2/3)/y.1

theorem axr_smul {a : ℝ} (ha : 0 < a) (y : R2) : axr (a • y) = axr y := by
  have h : √((a*y.2)^2 - (a*y.1)^2/3) = a*√(y.2^2 - y.1^2/3) := by
    rw [show (a*y.2)^2 - (a*y.1)^2/3 = a^2*(y.2^2 - y.1^2/3) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  simp only [axr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [h, show 2*(a*√(y.2^2 - y.1^2/3)) = a*(2*√(y.2^2 - y.1^2/3)) by ring,
    mul_div_mul_left _ _ ha.ne']

/-- The axial ratio depends only on the quotient of the two spacings. -/
theorem axr_eq {y : R2} (hy : 0 < y.1) : axr y = 2*√((y.2/y.1)^2 - 1/3) := by
  have h : (y.2/y.1)^2 - 1/3 = (y.2^2 - y.1^2/3)/y.1^2 := by field_simp
  rw [h, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hy.le, axr, mul_div_assoc]

theorem ratio_strictMono : StrictMonoOn (fun t : ℝ => 2*√(t^2 - 1/3)) (Ici (1/√3)) := by
  intro t ht t' _ htt
  have h0 : 0 < 1/√3 := by positivity
  have h1 : (1/√3)^2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have h2 : (1/√3)^2 ≤ t^2 := pow_le_pow_left₀ h0.le ht 2
  have h3 : t^2 < t'^2 := pow_lt_pow_left₀ htt (h0.le.trans ht) (by norm_num)
  have h4 : √(t^2 - 1/3) < √(t'^2 - 1/3) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  change 2*√(t^2 - 1/3) < 2*√(t'^2 - 1/3)
  linarith

theorem ratio_mem {y : R2} (hy : y ∈ Adm) : y.2/y.1 ∈ Ici (1/√3) := by
  have h1 : (1/√3)^2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have h2 : 0 < y.2/y.1 := div_pos hy.2.1 hy.1
  rw [mem_Ici]
  refine le_of_sq_le_sq ?_ h2.le
  rw [h1, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hy.1 2)]
  linarith [hy.2.2]

theorem axr_lt_iff {y y' : R2} (hy : y ∈ Adm) (hy' : y' ∈ Adm) :
    axr y < axr y' ↔ y.2/y.1 < y'.2/y'.1 := by
  rw [axr_eq hy.1, axr_eq hy'.1]
  exact ratio_strictMono.lt_iff_lt (ratio_mem hy) (ratio_mem hy')

/-- The ideal axial ratio belongs to equal spacings. -/
theorem axr_one : axr 1 = TT := by
  rw [axr, TT, Prod.fst_one, Prod.snd_one, div_one]
  rw [show (8/3:ℝ) = 2^2*(1^2 - 1^2/3) by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- The axial ratio is below, at or above the ideal value according to the order of the two
spacings. -/
theorem axr_order {y : R2} (hy : y ∈ Adm) : (axr y < TT ↔ y.2 < y.1) ∧ (TT < axr y ↔ y.1 < y.2) ∧
    (axr y = TT ↔ y.2 = y.1) := by
  have h1 : axr y < TT ↔ y.2 < y.1 := by
    rw [← axr_one, axr_lt_iff hy one_mem_Adm, Prod.fst_one, Prod.snd_one, div_one,
      div_lt_one hy.1]
  have h2 : TT < axr y ↔ y.1 < y.2 := by
    rw [← axr_one, axr_lt_iff one_mem_Adm hy, Prod.fst_one, Prod.snd_one, div_one,
      one_lt_div hy.1]
  refine ⟨h1, h2, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact le_antisymm (not_lt.1 fun h' => (h2.2 h').ne' h) (not_lt.1 fun h' => (h1.2 h').ne h)
  · exact le_antisymm (not_lt.1 fun h' => (h2.1 h').ne' h) (not_lt.1 fun h' => (h1.1 h').ne h)

theorem Good.adm {zH : ℝ → R2} (hG : Good b c C₁ m s 1 (HH b s) zH) (hc : 0 < c)
    (hc' : c ≤ 1/100) (hs : 3 < s) (hu : u ∈ Icc 0 (umax b s)) : zH u ∈ Adm :=
  fam_H.box_sub hc hc' hs (hG.mem_box hu)

/-- The leading distortions of the two branches. The HCP axial ratio is below the ideal one at zero
pressure and above it at the crossing of the branches. -/
theorem shape (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
      (∀ u ∈ Icc 0 (umax b s),
        ‖zH u - 1 - ((u*TT^(-s) - b*TT^(-(b*s)))/(6*s*(b^2-u))) • ((1,-3) : R2)‖ ≤
          C*BB b s u/s^2 ∧
        |zF u - 1| ≤ C*th^s*BB b s u/s) ∧
      (zH (umax b s)).2 < (zH (umax b s)).1 ∧ axr (zH (umax b s)) < TT ∧
      ∀ us ∈ Icc 0 (umax b s), HF b s us (zF us) = HH b s us (zH us) →
        0 < us ∧ us ≤ (b+1)/2*lam b s ∧ (zH us).1 < (zH us).2 ∧ TT < axr (zH us) := by
  obtain ⟨C, s₁, hC, h1⟩ := shape_H hb hc hc' hin C₁ m
  obtain ⟨C', s₂, hC', h2⟩ := shape_F hb hc hc' hm hin C₁
  obtain ⟨s₃, h3⟩ := order_of_u hb hc hc' hin C₁ m
  obtain ⟨C'', s₄, hC'', h4⟩ := crossing hb hc hc' hm hin C₁
  refine ⟨C+C', max (max s₁ s₂) (max (max s₃ s₄) (max 4 (34*C''/(b-1)))), by positivity,
    fun s hs zF zH hF hH => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩, hs5, hs6⟩ := by
    simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have hs7 : 3 < s := by linarith
  have hθ : 0 < th^s := Real.rpow_pos_of_pos th_pos _
  obtain ⟨o1, o2⟩ := h3 s hs3 zH hH
  have hum : umax b s ∈ Icc 0 (umax b s) := ⟨(umax_pos hb hs0.le).le, le_rfl⟩
  refine ⟨fun u hu => ⟨?_, ?_⟩, o1, (axr_order (hH.adm hc hc' hs7 hum)).1.2 o1,
    fun us hus he => ?_⟩
  · have hB := BB_pos (b := b) (s := s) hu.1
    exact (h1 s hs1 zH hH u hu).trans (by gcongr; linarith)
  · have hB := BB_pos (b := b) (s := s) hu.1
    exact (h2 s hs2 zF hF u hu).trans (by gcongr; linarith)
  · obtain ⟨us', hus', h5, h6⟩ := h4 s hs4 zF zH hF hH
    have h7 : us = us' := (h6 us hus).2.1 he
    have hl := lam_pos b s
    have h8 : C''*th^s ≤ (b-1)/2 := by
      refine th_small hC''.le hs0 ?_
      rw [div_le_iff₀ (by linarith)] at hs6
      linarith
    have h9 : us ≤ (b+1)/2*lam b s := by
      have := (abs_le.1 (h5.trans h8)).2
      rw [← h7, tsub_le_iff_right, div_le_iff₀ hl] at this
      linarith
    have h10 := (o2 us hus).2 h9
    exact ⟨h7 ▸ hus'.1, h9, h10, (axr_order (hH.adm hc hc' hs7 hus)).2.1.2 h10⟩

end Crystal.Pure
