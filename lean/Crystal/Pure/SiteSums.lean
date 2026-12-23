-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Shells

/-! The site sums of the two pure crystals converge and are smooth in the spacings. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Crystal.Pure

/-- Squared Euclidean size of an index. -/
def siz (i : Ix) : ℝ := (i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2

theorem one_le_siz (i : Ix) : 1 ≤ siz i := one_le_size i

theorem line_summable {p : ℝ} (hp : 1 < p) : Summable fun m : ℤ => (1+|(m:ℝ)|)^(-p) := by
  have h := (Real.summable_abs_int_rpow hp).add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
  by_cases hm : m = 0
  · subst hm
    have : (0:ℝ) ≤ |((0:ℤ):ℝ)|^(-p) := by positivity
    simpa using this
  · have h1 : 0 < |(m:ℝ)| := abs_pos.2 (by exact_mod_cast hm)
    simpa [hm] using Real.rpow_le_rpow_of_nonpos h1 (by linarith : |(m:ℝ)| ≤ 1+|(m:ℝ)|)
      (by linarith : -p ≤ 0)

/-- Powers of the size are summable over the lattice beyond the critical exponent. -/
theorem siz_summable {r : ℝ} (hr : 3/2 < r) : Summable fun i : Ix => (siz i)^(-r) := by
  set p := 2*r/3 with hp
  have h1 := line_summable (p := p) (by linarith)
  have h0 : ∀ m : ℤ, 0 ≤ (1+|(m:ℝ)|)^(-p) := fun m => by positivity
  have h2 := h1.mul_of_nonneg (h1.mul_of_nonneg h1 h0 h0) h0
    (fun x : ℤ × ℤ => mul_nonneg (h0 x.1) (h0 x.2))
  have h3 := (h2.comp_injective (Subtype.val_injective (p := fun i : ℤ × ℤ × ℤ => i ≠ 0))).mul_left
    ((8:ℝ)^p)
  refine Summable.of_nonneg_of_le
    (fun i => Real.rpow_nonneg (by linarith [one_le_siz i]) _) (fun i => ?_) h3
  obtain ⟨⟨m, n, j⟩, hi⟩ := i
  have hs := one_le_siz ⟨(m, n, j), hi⟩
  set S := siz ⟨(m, n, j), hi⟩ with hS
  have hS' : S = (m:ℝ)^2 + (n:ℝ)^2 + (j:ℝ)^2 := rfl
  have ht : 1 ≤ √S := Real.one_le_sqrt.2 hs
  have hm : |(m:ℝ)| ≤ √S := Real.abs_le_sqrt (by rw [hS']; nlinarith [sq_nonneg (n:ℝ), sq_nonneg (j:ℝ)])
  have hn : |(n:ℝ)| ≤ √S := Real.abs_le_sqrt (by rw [hS']; nlinarith [sq_nonneg (m:ℝ), sq_nonneg (j:ℝ)])
  have hj : |(j:ℝ)| ≤ √S := Real.abs_le_sqrt (by rw [hS']; nlinarith [sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)])
  have hcube : √S^3 = S^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hP : (1+|(m:ℝ)|)*((1+|(n:ℝ)|)*(1+|(j:ℝ)|))/8 ≤ S^(3/2:ℝ) := by
    rw [← hcube, div_le_iff₀ (by norm_num)]
    calc (1+|(m:ℝ)|)*((1+|(n:ℝ)|)*(1+|(j:ℝ)|)) ≤ (2*√S)*((2*√S)*(2*√S)) := by
          gcongr <;> linarith
      _ = _ := by ring
  have hr' : S^(-r) = (S^(3/2:ℝ))^(-p) := by
    rw [← Real.rpow_mul (by linarith)]; congr 1; rw [hp]; ring
  rw [hr']
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hP (by linarith)).trans (le_of_eq ?_)
  have h8 : (8:ℝ)^p = (8⁻¹:ℝ)^(-p) := by
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  simp only [Function.comp]
  rw [h8, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1; ring

/-- The open cone of squared spacings with positive layer height. -/
def Cone : Set R2 := {y | 0 < y.1 ∧ y.1 < 3*y.2}

/-- A smaller cone on which all squared lengths are uniformly comparable to the index size. -/
def Sub (κ : ℝ) : Set R2 := {y | κ < y.1 ∧ κ < y.2 - y.1/3}

theorem isOpen_Cone : IsOpen Cone :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (continuous_const.mul continuous_snd))

theorem isOpen_Sub (κ : ℝ) : IsOpen (Sub κ) :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_snd.sub (continuous_fst.div_const 3)))

theorem convex_Sub (κ : ℝ) : Convex ℝ (Sub κ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have e : κ = a*κ + b*κ := by rw [← add_mul, hab, one_mul]
  constructor
  · show κ < a*x.1 + b*y.1
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  · show κ < (a*x.2 + b*y.2) - (a*x.1 + b*y.1)/3
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; linarith
    · nlinarith

theorem exists_Sub {y : R2} (hy : y ∈ Cone) : ∃ κ > 0, y ∈ Sub κ := by
  obtain ⟨h1, h2⟩ := hy
  have h3 : 0 < y.2 - y.1/3 := by linarith
  refine ⟨min y.1 (y.2 - y.1/3)/2, half_pos (lt_min h1 h3), ?_, ?_⟩
  · linarith [min_le_left y.1 (y.2 - y.1/3), lt_min h1 h3]
  · linarith [min_le_right y.1 (y.2 - y.1/3), lt_min h1 h3]

theorem inplane_nonneg (i : Ix) : 0 ≤ aH i + bH i/3 := by
  have h : 0 ≤ aZ i.1 + i.1.2.2^2 := by
    obtain ⟨⟨m, n, j⟩, hi⟩ := i
    unfold aZ
    dsimp only
    split_ifs with h
    · nlinarith [sq_nonneg (2*m+n), sq_nonneg n]
    · nlinarith [sq_nonneg (2*m+n+1), sq_nonneg (3*n+1)]
  have h' : (0:ℝ) ≤ (aZ i.1 : ℝ) + (i.1.2.2:ℝ)^2 := by exact_mod_cast h
  rw [aH_eq, bH]; linarith

theorem lin_lower {κ : ℝ} (hκ : 0 < κ) {y : R2} (hy : y ∈ Sub κ) (i : Ix) :
    κ/6*siz i ≤ aH i*y.1 + bH i*y.2 := by
  have h1 := inplane_nonneg i
  have h2 := bH_nonneg i
  have h3 : siz i/6 ≤ aH i + bH i := abH_lower i
  have h4 : 0 ≤ (aH i + bH i/3)*(y.1-κ) := mul_nonneg h1 (by linarith [hy.1])
  have h5 : 0 ≤ bH i*(y.2 - y.1/3 - κ) := mul_nonneg h2 (by linarith [hy.2])
  nlinarith

/-- The derivative of a squared length in the squared spacings. -/
def linD (i : Ix) : R2 →L[ℝ] ℝ :=
  aH i • ContinuousLinearMap.fst ℝ ℝ ℝ + bH i • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem linD_apply (i : Ix) (e : R2) : linD i e = aH i*e.1 + bH i*e.2 := by simp [linD]

theorem norm_linD_le (i : Ix) : ‖linD i‖ ≤ 5*siz i := by
  have h0 := one_le_siz i
  have h1 : |aH i| ≤ 4*siz i := aH_upper i
  have h2 : |bH i| ≤ siz i := by rw [abs_of_nonneg (bH_nonneg i)]; exact bH_upper i
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun e => ?_
  have h3 : |e.1| ≤ ‖e‖ := norm_fst_le e
  have h4 : |e.2| ≤ ‖e‖ := norm_snd_le e
  rw [linD_apply, Real.norm_eq_abs]
  calc |aH i*e.1 + bH i*e.2| ≤ |aH i*e.1| + |bH i*e.2| := abs_add_le _ _
    _ = |aH i| * |e.1| + |bH i| * |e.2| := by simp only [abs_mul]
    _ ≤ 4*siz i*‖e‖ + siz i*‖e‖ := by gcongr
    _ = 5*siz i*‖e‖ := by ring

/-- A weighted site sum as a function of the two squared spacings. -/
def siteSum (c : Ix → ℝ) (τ : ℝ) (y : R2) : ℝ := ∑' i : Ix, c i*(aH i*y.1 + bH i*y.2)^(-τ)

section
variable {k : ℕ} {c : Ix → ℝ} {A τ κ : ℝ} {y : R2}

theorem term_le (hc : ∀ i, |c i| ≤ A*siz i^k) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hy : y ∈ Sub κ) (i : Ix) :
    ‖c i*(aH i*y.1 + bH i*y.2)^(-τ)‖ ≤ A*(κ/6)^(-τ)*siz i^(-(τ-k)) := by
  have hs : 0 < siz i := by linarith [one_le_siz i]
  have h1 := lin_lower hκ hy i
  have h2 : 0 < κ/6*siz i := by positivity
  have h3 : (aH i*y.1 + bH i*y.2)^(-τ) ≤ (κ/6)^(-τ)*siz i^(-τ) := by
    rw [← Real.mul_rpow (by positivity) hs.le]
    exact Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
  have h4 : 0 ≤ (aH i*y.1 + bH i*y.2)^(-τ) := Real.rpow_nonneg (h2.le.trans h1) _
  have h5 : siz i^k*siz i^(-τ) = siz i^(-(τ-k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]; congr 1; ring
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h4]
  calc |c i| * (aH i*y.1 + bH i*y.2)^(-τ) ≤ (A*siz i^k)*((κ/6)^(-τ)*siz i^(-τ)) :=
        mul_le_mul (hc i) h3 h4 ((abs_nonneg _).trans (hc i))
    _ = A*(κ/6)^(-τ)*(siz i^k*siz i^(-τ)) := by ring
    _ = _ := by rw [h5]

theorem term_summable (hc : ∀ i, |c i| ≤ A*siz i^k) (hτ : 3 < 2*τ - 2*k) (hy : y ∈ Cone) :
    Summable fun i : Ix => c i*(aH i*y.1 + bH i*y.2)^(-τ) := by
  obtain ⟨κ, hκ, hyκ⟩ := exists_Sub hy
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  exact Summable.of_norm_bounded ((siz_summable (r := τ-k) (by linarith)).mul_left _)
    (term_le hc (by linarith) hκ hyκ)

theorem coeff_a (hc : ∀ i, |c i| ≤ A*siz i^k) (i : Ix) :
    |c i*aH i| ≤ 4*A*siz i^(k+1) := by
  rw [abs_mul]
  calc |c i| * |aH i| ≤ (A*siz i^k)*(4*siz i) :=
        mul_le_mul (hc i) (aH_upper i) (abs_nonneg _) ((abs_nonneg _).trans (hc i))
    _ = _ := by ring

theorem coeff_b (hc : ∀ i, |c i| ≤ A*siz i^k) (i : Ix) :
    |c i*bH i| ≤ A*siz i^(k+1) := by
  rw [abs_mul, abs_of_nonneg (bH_nonneg i)]
  calc |c i| * bH i ≤ (A*siz i^k)*siz i :=
        mul_le_mul (hc i) (bH_upper i) (bH_nonneg i) ((abs_nonneg _).trans (hc i))
    _ = _ := by ring

/-- A weighted site sum is differentiable term by term; its derivative is built from two sums of
the same kind. -/
theorem hasFDerivAt_siteSum (hc : ∀ i, |c i| ≤ A*siz i^k) (hτ : 3 < 2*τ - 2*k) (hy : y ∈ Cone) :
    HasFDerivAt (siteSum c τ)
      ((-τ) • (siteSum (fun i => c i*aH i) (τ+1) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        siteSum (fun i => c i*bH i) (τ+1) y • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
  obtain ⟨κ, hκ, hyκ⟩ := exists_Sub hy
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hτ0 : 0 ≤ τ := by linarith
  have hd := hasFDerivAt_tsum_of_isPreconnected
    (f := fun (i : Ix) (y : R2) => c i*(aH i*y.1 + bH i*y.2)^(-τ))
    (f' := fun (i : Ix) (y : R2) => (-τ*(c i*(aH i*y.1 + bH i*y.2)^(-(τ+1)))) • linD i)
    (u := fun i : Ix => 5*τ*(A*(κ/6)^(-(τ+1)))*siz i^(-(τ-k)))
    ((siz_summable (r := τ-k) (by linarith)).mul_left _) (isOpen_Sub κ)
    (convex_Sub κ).isPreconnected ?_ ?_ hyκ (term_summable hc hτ hy) hyκ
  · refine hd.congr_fderiv ?_
    have hτ' : 3 < 2*(τ+1) - 2*((k+1:ℕ):ℝ) := by push_cast; linarith
    have h1 := (term_summable (coeff_a hc) hτ' hy).hasSum.smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h2 := (term_summable (coeff_b hc) hτ' hy).hasSum.smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    refine HasSum.tsum_eq ?_
    refine ((h1.add h2).const_smul (-τ)).congr_fun ?_
    intro i
    ext <;> simp [linD_apply] <;> ring
  · intro i w hw
    have hpos : 0 < aH i*w.1 + bH i*w.2 :=
      lt_of_lt_of_le (by have := one_le_siz i; positivity) (lin_lower hκ hw i)
    have h1 : HasFDerivAt (fun y : R2 => aH i*y.1 + bH i*y.2) (linD i) w := by
      refine ((linD i).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (linD_apply i z).symm)
    refine ((h1.rpow_const (p := -τ) (Or.inl hpos.ne')).const_mul (c i)).congr_fderiv ?_
    rw [smul_smul, show -τ-1 = -(τ+1) by ring]; congr 1; ring
  · intro i w hw
    have hs : 0 < siz i := by linarith [one_le_siz i]
    have h1 := term_le hc (by linarith : 0 ≤ τ+1) hκ hw i
    have h2 : siz i^(-(τ+1-k))*siz i = siz i^(-(τ-k)) := by
      rw [← Real.rpow_add_one hs.ne']; congr 1; ring
    rw [norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg hτ0]
    calc τ*‖c i*(aH i*w.1 + bH i*w.2)^(-(τ+1))‖*‖linD i‖
        ≤ τ*(A*(κ/6)^(-(τ+1))*siz i^(-(τ+1-k)))*(5*siz i) := by
          gcongr
          · exact mul_nonneg hτ0 ((norm_nonneg _).trans h1)
          · exact norm_linD_le i
      _ = 5*τ*(A*(κ/6)^(-(τ+1)))*(siz i^(-(τ+1-k))*siz i) := by ring
      _ = _ := by rw [h2]

end

theorem siteSum_smooth_nat (n : ℕ) : ∀ (k : ℕ) (c : Ix → ℝ) (A τ : ℝ),
    (∀ i, |c i| ≤ A*siz i^k) → 3 < 2*τ - 2*k → ContDiffOn ℝ n (siteSum c τ) Cone := by
  induction n with
  | zero =>
    intro k c A τ hc hτ
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy => (hasFDerivAt_siteSum hc hτ hy).continuousAt.continuousWithinAt
  | succ n ih =>
    intro k c A τ hc hτ
    have hτ' : 3 < 2*(τ+1) - 2*((k+1:ℕ):ℝ) := by push_cast; linarith
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Cone]
    refine ⟨fun y hy => (hasFDerivAt_siteSum hc hτ hy).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have h1 := ih (k+1) _ _ (τ+1) (coeff_a hc) hτ'
    have h2 := ih (k+1) _ _ (τ+1) (coeff_b hc) hτ'
    exact (((h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)).const_smul (-τ)).congr
      fun y hy => (hasFDerivAt_siteSum hc hτ hy).fderiv

/-- Weighted site sums with polynomial weights are smooth in the squared spacings. -/
theorem site_smooth {c : Ix → ℝ} {A₀ τ : ℝ} (k : ℕ)
    (hc : ∀ i : Ix, |c i| ≤ A₀*((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2)^k)
    (hτ : 3 < 2*τ - 2*k) :
    ContDiffOn ℝ ∞ (fun y : R2 => ∑' i : Ix, c i*(aH i*y.1 + bH i*y.2)^(-τ))
      {y | 0 < y.1 ∧ y.1 < 3*y.2} :=
  contDiffOn_infty.2 fun n => siteSum_smooth_nat n k c A₀ τ hc hτ

theorem isOpen_Adm : IsOpen Adm :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.pow 2) (continuous_const.mul (continuous_snd.pow 2))))

theorem sq_mem_Cone {z : R2} (hz : z ∈ Adm) : (z.1^2, z.2^2) ∈ Cone :=
  ⟨pow_pos hz.1 2, hz.2.2⟩

/-- The HCP site sum converges at all admissible spacings. -/
theorem summable_H {σ : ℝ} (hσ : 3 < σ) {z : R2} (hz : z ∈ Adm) :
    Summable fun i : Ix => (ell (aH i) (bH i) z)^(-σ/2) := by
  have h := term_summable (k := 0) (c := fun _ => 1) (A := 1) (τ := σ/2) (by simp)
    (by push_cast; linarith) (sq_mem_Cone hz)
  refine h.congr fun i => ?_
  rw [one_mul, neg_div]; rfl

/-- The FCC site sum converges at all positive spacings. -/
theorem summable_F {σ : ℝ} (hσ : 3 < σ) {z : ℝ} (hz : 0 < z) :
    Summable fun i : Ix => (qF i*z^2)^(-σ/2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((siz_summable (r := σ/2) (by linarith)).mul_left ((z^2/2)^(-σ/2)))
  · have h1 : siz i/2 ≤ qF i := qF_lower i
    have h2 := one_le_siz i
    exact Real.rpow_nonneg (mul_nonneg (by linarith) (sq_nonneg z)) _
  · have h1 : siz i/2 ≤ qF i := qF_lower i
    have h2 := one_le_siz i
    rw [← neg_div, ← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg z]) (by linarith)

theorem SF_scale (σ : ℝ) {z : ℝ} (hz : 0 < z) : SF σ z = z^(-σ)*SF σ 1 := by
  have h : ∀ i : Ix, (qF i*z^2)^(-σ/2) = z^(-σ)*(qF i*1^2)^(-σ/2) := fun i => by
    have h1 : 0 ≤ qF i := by
      have h1 : siz i/2 ≤ qF i := qF_lower i
      linarith [one_le_siz i]
    rw [Real.mul_rpow h1 (sq_nonneg z), one_pow, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hz.le, mul_comm]
    congr 2; push_cast; ring
  rw [SF, SF, tsum_congr h, tsum_mul_left]; ring

theorem SH_smooth {σ : ℝ} (hσ : 3 < σ) : ContDiffOn ℝ ∞ (SH σ) Adm := by
  have h := site_smooth (c := fun _ => 1) (A₀ := 1) (τ := σ/2) 0 (by simp)
    (by push_cast; linarith)
  have h2 : ContDiffOn ℝ ∞ (fun z : R2 => (z.1^2, z.2^2)) Adm := by
    apply ContDiff.contDiffOn; fun_prop
  refine ((h.comp h2 fun z hz => sq_mem_Cone hz).div_const 2).congr fun z _ => ?_
  simp only [SH, ell, Function.comp, one_mul, neg_div]

theorem SF_smooth (σ : ℝ) : ContDiffOn ℝ ∞ (SF σ) (Ioi 0) := by
  refine ContDiffOn.congr (f := fun z : ℝ => z^(-σ)*SF σ 1) ?_ fun z hz => SF_scale σ hz
  exact (contDiffOn_id.rpow_const_of_ne fun z hz => (mem_Ioi.1 hz).ne').mul contDiffOn_const

theorem volF_smooth : ContDiff ℝ ∞ volF := by unfold volF; fun_prop

theorem volH_smooth : ContDiffOn ℝ ∞ volH Adm := by
  have h1 : ContDiffOn ℝ ∞ (fun z : R2 => √3/2*z.1^2) Adm := by
    apply ContDiff.contDiffOn; fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun z : R2 => z.2^2 - z.1^2/3) Adm := by
    apply ContDiff.contDiffOn; fun_prop
  exact h1.mul (h2.sqrt fun z hz => by linarith [hz.2.2])

theorem HF_smooth {b s : ℝ} (u : ℝ) : ContDiffOn ℝ ∞ (HF b s u) (Ioi 0) :=
  ((contDiffOn_const.mul volF_smooth.contDiffOn).add (SF_smooth _)).sub
    (contDiffOn_const.mul (SF_smooth _))

theorem KF_smooth (s : ℝ) : ContDiffOn ℝ ∞ (KF s) (Ioi 0) :=
  (contDiffOn_const.mul volF_smooth.contDiffOn).sub (SF_smooth _)

theorem HH_smooth {b s : ℝ} (hb : 1 < b) (hs : 3 < s) (u : ℝ) :
    ContDiffOn ℝ ∞ (HH b s u) Adm :=
  ((contDiffOn_const.mul volH_smooth).add (SH_smooth (by nlinarith))).sub
    (contDiffOn_const.mul (SH_smooth hs))

theorem KH_smooth {s : ℝ} (hs : 3 < s) : ContDiffOn ℝ ∞ (KH s) Adm :=
  (contDiffOn_const.mul volH_smooth).sub (SH_smooth hs)

/-- The site sums and the enthalpies built from them are smooth in the spacings. -/
theorem site_sums_smooth {b s : ℝ} (hb : 1 < b) (hs : 3 < s) (u : ℝ) :
    (∀ σ : ℝ, 3 < σ → ContDiffOn ℝ ∞ (SH σ) Adm ∧ ContDiffOn ℝ ∞ (SF σ) (Ioi 0)) ∧
    ContDiffOn ℝ ∞ (HH b s u) Adm ∧ ContDiffOn ℝ ∞ (KH s) Adm ∧
    ContDiffOn ℝ ∞ (HF b s u) (Ioi 0) ∧ ContDiffOn ℝ ∞ (KF s) (Ioi 0) :=
  ⟨fun σ hσ => ⟨SH_smooth hσ, SF_smooth σ⟩, HH_smooth hb hs u, KH_smooth hs, HF_smooth u,
    KF_smooth s⟩

end Crystal.Pure
