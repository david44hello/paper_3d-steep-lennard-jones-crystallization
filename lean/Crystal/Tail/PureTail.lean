-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.SiteValues
public import Crystal.Branch.IndexShells
public import Crystal.Paths.LabelGeometry

/-! The dyadic site sums of a pure crystal as finite sums over labels, and their dependence on the
two bond lengths. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-! ### Pure crystals near the unit crystal -/

theorem pt_zero (q : Cr) (z : ℝ × ℝ) : pt q z 0 = 0 := by
  ext j
  cases q <;> fin_cases j <;> simp [pt, off]

/-- For large exponents the relaxation box is small. -/
theorem box_near {b s : ℝ} {z : ℝ × ℝ} (hb : 1 < b) (hs : 125 ≤ s) (hz : z ∈ box b s) :
    ‖z - (1,1)‖ < 1/1000 := by
  have h1 : ‖z - (1,1)‖ < cb b/s := by
    rw [← dist_eq_norm]; exact mem_ball.1 hz
  refine h1.trans_le ?_
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  unfold cb
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem near_coords {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) :
    (|z.1-1| ≤ 1/1000 ∧ |z.2-1| ≤ 1/1000) ∧ |z.1^2-1| ≤ 21/10000 ∧ |z.2^2-1| ≤ 21/10000 ∧
      z.1^2 ≤ 3*z.2^2 := by
  have h1 : |z.1-1| ≤ 1/1000 := (norm_fst_le (z - (1,1))).trans hz
  have h2 : |z.2-1| ≤ 1/1000 := (norm_snd_le (z - (1,1))).trans hz
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [abs_le] at h1 h2
  refine ⟨?_, ?_, by nlinarith⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Near the unit crystal the sites of a pure crystal have distance at least `0.99`. -/
theorem pt_sep {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) {i k : Ix} (hik : i ≠ k) :
    0.99 ≤ dist (pt q z i) (pt q z k) := by
  obtain ⟨-, h1, h2, h3⟩ := near_coords hz
  have e := dist_sq_pt_of_le (q := q) h3 i k
  have p1 : (3:ℝ) ≤ dsq3 q i k := by exact_mod_cast three_le hik
  have p2 : (2:ℝ)*((k.2.2:ℝ) - i.2.2)^2 ≤ dsq3 q i k := by exact_mod_cast planar_nonneg q i k
  set d : ℝ := ((dsq3 q i k : ℤ) : ℝ)
  set c : ℝ := ((k.2.2:ℝ) - i.2.2)^2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  rw [abs_le] at h1 h2
  have h4 : (0.99:ℝ)^2 ≤ dist (pt q z i) (pt q z k)^2 := by
    rw [e]
    have a1 : (d - 2*c)/3*(9979/10000) ≤ (d - 2*c)/3*z.1^2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : c*(9979/10000 - 10021/30000) ≤ c*(z.2^2 - z.1^2/3) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    norm_num
    linarith
  exact le_of_sq_le_sq h4 dist_nonneg
where
  le_of_sq_le_sq {a d : ℝ} (h : a^2 ≤ d^2) (hd : 0 ≤ d) : a ≤ d :=
    le_of_abs_le (abs_le_of_sq_le_sq h hd)

theorem range_sep {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) :
    (range (pt q z)).Pairwise fun x y => 0.99 ≤ dist x y := by
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne
  exact pt_sep hz fun h => hne (by rw [h])

theorem pt_inj {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) :
    Function.Injective (pt q z) := fun i k h => by
  by_contra hne
  have := pt_sep (q := q) hz hne
  rw [h, dist_self] at this
  norm_num at this

/-- The sites of a pure crystal other than the origin, labelled. -/
def siteEquiv {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) :
    {i : Ix // i ≠ 0} ≃ {y // y ∈ range (pt q z) ∧ y ≠ pt q z 0} :=
  Equiv.ofBijective (fun i => ⟨pt q z i, mem_range_self _, fun h => i.2 (pt_inj hz h)⟩)
    ⟨fun i k h => Subtype.ext (pt_inj (q := q) hz (congrArg Subtype.val h)),
      fun ⟨y, ⟨i, hi⟩, hy⟩ => ⟨⟨i, fun h => hy (by rw [← hi, h])⟩, Subtype.ext hi⟩⟩

theorem siteEquiv_apply {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) (i : {i : Ix // i ≠ 0}) :
    ((siteEquiv (q := q) hz i : {y // y ∈ range (pt q z) ∧ y ≠ pt q z 0}) : E3) = pt q z i := rfl

/-- A site sum of a pure crystal as a sum over labels. -/
theorem RV_range {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) (V : ℝ → ℝ) :
    RV V (range (pt q z)) (pt q z 0) = 1/2*∑' i : {i : Ix // i ≠ 0}, V ‖pt q z i‖ := by
  unfold RV
  rw [← (siteEquiv (q := q) hz).tsum_eq]
  congr 1
  refine tsum_congr fun i => ?_
  rw [siteEquiv_apply, pt_zero, dist_zero_left]

/-! ### The dyadic site sums -/

/-- The labels that can contribute to the dyadic site sum at the scale `dy n`. -/
def ixBox (n : ℕ) : Finset Ix :=
  (Finset.Icc (-(5*2^(n+1):ℤ)) (5*2^(n+1)) ×ˢ (Finset.Icc (-(5*2^(n+1):ℤ)) (5*2^(n+1)) ×ˢ
    Finset.Icc (-(5*2^(n+1):ℤ)) (5*2^(n+1)))).erase 0

theorem ne_zero_of_mem_ixBox {n : ℕ} {i : Ix} (h : i ∈ ixBox n) : i ≠ 0 := (Finset.mem_erase.1 h).1

theorem dy_eq_int (n : ℕ) : dy n = ((2^(n+1) : ℤ) : ℝ) := by unfold dy; push_cast; rfl

theorem ixBox_card (n : ℕ) : ((ixBox n).card : ℝ) ≤ 1331*dy n^3 := by
  have h1 : (Finset.Icc (-(5*2^(n+1):ℤ)) (5*2^(n+1))).card = 10*2^(n+1)+1 := by
    rw [Int.card_Icc]
    have : (5*2^(n+1):ℤ) + 1 - -(5*2^(n+1)) = ((10*2^(n+1)+1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : (ixBox n).card ≤ (10*2^(n+1)+1)^3 := by
    refine (Finset.card_erase_le).trans ?_
    rw [Finset.card_product, Finset.card_product, h1]
    exact le_of_eq (by ring)
  have h3 : ((ixBox n).card : ℝ) ≤ ((10*2^(n+1)+1)^3 : ℕ) := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (((10*2^(n+1)+1)^3 : ℕ) : ℝ) = (10*dy n+1)^3 := by unfold dy; push_cast; rfl
  rw [h4]
  have hD := two_le_dy n
  calc (10*dy n+1)^3 ≤ (11*dy n)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    _ = _ := by ring

theorem norm_pt_eq {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) (i : Ix) :
    ‖pt q z i‖ = √(sqd q i z) := by
  rw [← norm_pt_sq (near_coords hz).2.2.2, sqrt_sq (norm_nonneg _)]

theorem sqd_bounds {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) (i : Ix) :
    995/1000*nn q i ≤ sqd q i z ∧ sqd q i z ≤ 1005/1000*nn q i := by
  have h := abs_le.1 (sq_near (q := q) (i := i) (by norm_num) hz)
  constructor <;> linarith [h.1, h.2]

/-- Labels outside the box do not contribute. -/
theorem mem_ixBox {W : ℝ → ℝ} {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) {n : ℕ} {i : Ix}
    (hi : i ≠ 0) (h : WD W n ‖pt q z i‖ ≠ 0) : i ∈ ixBox n := by
  have h1 := (WD_support h).2.1
  have h2 : sqd q i z ≤ (2*dy n)^2 := by
    rw [← norm_pt_sq (near_coords hz).2.2.2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  have h3 := (sqd_bounds (q := q) hz i).1
  have h4 := nn_lower q i
  have h5 : (i.1:ℝ)^2 + (i.2.1:ℝ)^2 + (i.2.2:ℝ)^2 ≤ (5*dy n)^2 := by
    nlinarith [sq_nonneg (dy n)]
  have key : ∀ c : ℤ, (c:ℝ)^2 ≤ (5*dy n)^2 → c ∈ Finset.Icc (-(5*2^(n+1):ℤ)) (5*2^(n+1)) := by
    intro c hc
    have h6 := abs_le.1 (abs_le_of_sq_le_sq hc (by linarith [dy_pos n]))
    rw [dy_eq_int] at h6
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h6.1
    · exact_mod_cast h6.2
  refine Finset.mem_erase.2 ⟨hi, ?_⟩
  simp only [Finset.mem_product]
  exact ⟨key _ (by linarith [sq_nonneg (i.2.1:ℝ), sq_nonneg (i.2.2:ℝ)]),
    key _ (by linarith [sq_nonneg (i.1:ℝ), sq_nonneg (i.2.2:ℝ)]),
    key _ (by linarith [sq_nonneg (i.1:ℝ), sq_nonneg (i.2.1:ℝ)])⟩

/-- The dyadic site sum of a pure crystal is a finite sum over a fixed set of labels. -/
theorem rD_eq_sum {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) (W : ℝ → ℝ) (n : ℕ) :
    rD W q z n = 1/2*∑ i ∈ ixBox n, WD W n √(sqd q i z) := by
  unfold rD
  rw [RV_range hz]
  congr 1
  refine (tsum_subtype {i : Ix | i ≠ 0} fun i => WD W n ‖pt q z i‖).trans ?_
  rw [tsum_eq_sum (s := ixBox n)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [indicator_of_mem (show i ∈ {i : Ix | i ≠ 0} from ne_zero_of_mem_ixBox hi), norm_pt_eq hz]
  · intro i hi
    by_cases h0 : i ∈ {i : Ix | i ≠ 0}
    · rw [indicator_of_mem h0]
      by_contra hc
      exact hi (mem_ixBox hz h0 hc)
    · rw [indicator_of_notMem h0]

/-! ### The derivative in the bond lengths -/

/-- The derivative of the length of a label vector in the two bond lengths. -/
def lenD (q : Cr) (i : Ix) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (1/(2*√(sqd q i z))) • ((2*(nn q i - (i.2.2:ℝ)^2)*z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
    + (2*(i.2.2:ℝ)^2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem sqd_pos {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) {i : Ix} (hi : i ≠ 0) :
    0 < sqd q i z := by
  linarith [(sqd_bounds (q := q) hz i).1, one_le_nn (q := q) hi]

theorem hasFDerivAt_len {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) {i : Ix} (hi : i ≠ 0) :
    HasFDerivAt (fun z => √(sqd q i z)) (lenD q i z) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => sqd q i z)
      ((2*(nn q i - (i.2.2:ℝ)^2)*z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (2*(i.2.2:ℝ)^2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have a1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).const_mul (nn q i - (i.2.2:ℝ)^2)
    have a2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).const_mul ((i.2.2:ℝ)^2)
    refine (a1.add a2).congr_fderiv ?_
    ext <;> simp <;> ring
  exact h1.sqrt (sqd_pos hz hi).ne'

/-- The derivative of the length of a label vector is at most a multiple of the length. -/
theorem norm_lenD_le {q : Cr} {z : ℝ × ℝ} (hz : ‖z - (1,1)‖ ≤ 1/1000) {i : Ix} (hi : i ≠ 0) :
    ‖lenD q i z‖ ≤ 3*√(sqd q i z) := by
  have hp := sqd_pos (q := q) hz hi
  have hr : 0 < √(sqd q i z) := sqrt_pos.2 hp
  have hb := (sqd_bounds (q := q) hz i).1
  have hn := nn_nonneg q i
  have hl := layer_sq_le q i
  have hl0 : 0 ≤ (i.2.2:ℝ)^2 := sq_nonneg _
  obtain ⟨⟨h1, h2⟩, -⟩ := near_coords hz
  have h1' : |z.1| ≤ 1001/1000 := by rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  have h2' : |z.2| ≤ 1001/1000 := by rw [abs_le] at h2 ⊢; constructor <;> linarith [h2.1, h2.2]
  have h3 : |nn q i - (i.2.2:ℝ)^2| ≤ nn q i := by rw [abs_le]; constructor <;> linarith
  have f1 : ‖(2*(nn q i - (i.2.2:ℝ)^2)*z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ‖
      ≤ 2*nn q i*(1001/1000) := by
    rw [norm_smul, norm_eq_abs, abs_mul, abs_mul, abs_two]
    refine (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans ?_
    gcongr
  have f2 : ‖(2*(i.2.2:ℝ)^2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
      ≤ 2*(3/2*nn q i)*(1001/1000) := by
    rw [norm_smul, norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg hl0]
    refine (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ?_
    gcongr
  unfold lenD
  rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity)]
  have f3 := (norm_add_le _ _).trans (add_le_add f1 f2)
  have f4 : 2*nn q i*(1001/1000) + 2*(3/2*nn q i)*(1001/1000) ≤ 6*√(sqd q i z)^2 := by
    rw [sq_sqrt hp.le]; linarith
  calc 1/(2*√(sqd q i z))*‖_‖ ≤ 1/(2*√(sqd q i z))*(6*√(sqd q i z)^2) := by
        refine mul_le_mul_of_nonneg_left (f3.trans f4) (by positivity)
    _ = _ := by field_simp; ring

/-- The dyadic site sums of a pure crystal and their derivatives in the bond lengths are bounded in
terms of the size of the piece, near the unit crystal. -/
theorem rD_bounds {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    ∀ (q : Cr) (n : ℕ) (z : ℝ × ℝ), ‖z - (1,1)‖ < 1/1000 →
      |rD W q z n| ≤ C*dy n^3*mD A s n ∧ DifferentiableAt ℝ (fun z => rD W q z n) z ∧
        ‖fderiv ℝ (fun z => rD W q z n) z‖ ≤ C*dy n^4*mD A s n := by
  obtain ⟨C₀, hC₀, H₀⟩ := RV_WD_bound hb
  obtain ⟨C, hC, H⟩ := WD_bounds hb
  refine ⟨C₀ + 4000*C, by positivity, fun s hs W A P h q n z hz => ?_⟩
  have hm := mD_nonneg h n
  have hD := dy_pos n
  obtain ⟨hsm, hbd⟩ := H s hs W A P h n
  have c1 := H₀ s hs W A P h _ (pt q z 0) (range_sep (q := q) hz.le) n
  have e1 : (fun z => rD W q z n) =ᶠ[𝓝 z]
      fun z => 1/2*∑ i ∈ ixBox n, WD W n √(sqd q i z) := by
    have : ∀ᶠ y : ℝ × ℝ in 𝓝 z, ‖y - (1,1)‖ < 1/1000 :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const hz
    filter_upwards [this] with y hy using rD_eq_sum hy.le W n
  have d1 : ∀ i ∈ ixBox n, HasFDerivAt (fun z => WD W n √(sqd q i z))
      (deriv (WD W n) √(sqd q i z) • lenD q i z) z := fun i hi =>
    (hsm.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt z
      (hasFDerivAt_len hz.le (ne_zero_of_mem_ixBox hi))
  have d2 := (HasFDerivAt.fun_sum d1).const_mul (1/2)
  have d3 := d2.congr_of_eventuallyEq e1
  refine ⟨c1.trans ?_, d3.differentiableAt, ?_⟩
  · have : 0 ≤ 4000*C*dy n^3*mD A s n := by positivity
    linarith
  · rw [d3.fderiv, norm_smul, norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have t1 : ∀ i ∈ ixBox n, ‖deriv (WD W n) √(sqd q i z) • lenD q i z‖ ≤ 6*C*dy n*mD A s n := by
      intro i hi
      have hi0 := ne_zero_of_mem_ixBox hi
      rw [norm_smul, norm_eq_abs]
      by_cases hr : 2*dy n < √(sqd q i z)
      · rw [(derivs_of_eventually_zero (WD_eventually_zero W n (Or.inr (Or.inr hr)))).2.1,
          abs_zero, zero_mul]
        positivity
      · have t2 := (norm_lenD_le (q := q) hz.le hi0).trans
          (mul_le_mul_of_nonneg_left (not_lt.1 hr) (by norm_num))
        calc _ ≤ C*mD A s n*(3*(2*dy n)) :=
              mul_le_mul (hbd _).2.1 t2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have t3 := (norm_sum_le _ _).trans (Finset.sum_le_sum t1)
    rw [Finset.sum_const, nsmul_eq_mul] at t3
    have t4 := mul_le_mul_of_nonneg_right (ixBox_card n)
      (show 0 ≤ 6*C*dy n*mD A s n by positivity)
    have t5 : 0 ≤ C*dy n^4*mD A s n := by positivity
    have t6 : 0 ≤ C₀*dy n^4*mD A s n := by positivity
    calc _ ≤ 1/2*(1331*dy n^3*(6*C*dy n*mD A s n)) :=
          mul_le_mul_of_nonneg_left (t3.trans t4) (by norm_num)
      _ = 3993*(C*dy n^4*mD A s n) := by ring
      _ ≤ _ := by linarith

/-- The dyadic site sums of a pure crystal are Lipschitz continuous in the bond lengths. -/
theorem rD_lipschitz {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    ∀ (q : Cr) (n : ℕ) (z z' : ℝ × ℝ), ‖z - (1,1)‖ < 1/1000 → ‖z' - (1,1)‖ < 1/1000 →
      |rD W q z n - rD W q z' n| ≤ C*(dy n^4*mD A s n)*‖z - z'‖ := by
  obtain ⟨C, hC, H⟩ := rD_bounds hb
  refine ⟨C, hC, fun s hs W A P h q n z z' hz hz' => ?_⟩
  have key := (convex_ball ((1,1) : ℝ × ℝ) (1/1000)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := fun z => rD W q z n) (C := C*dy n^4*mD A s n)
    (fun y hy => (H s hs W A P h q n y (by rwa [mem_ball, dist_eq_norm] at hy)).2.1)
    (fun y hy => (H s hs W A P h q n y (by rwa [mem_ball, dist_eq_norm] at hy)).2.2)
    (x := z') (y := z) (by rwa [mem_ball, dist_eq_norm]) (by rwa [mem_ball, dist_eq_norm])
  rw [norm_eq_abs] at key
  rw [← mul_assoc]
  exact key

end Crystal.Tail
