-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.TermBounds
public import Crystal.Branch.IndexShells

/-! Lattice sums over the pure crystals are twice continuously differentiable near the unit
crystal, with bounds that are uniform in the interaction. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-! ### The terms and their sums -/

/-- The coefficient of `z₁²` in the squared distance. -/
def c1 (q : Cr) (i : Ix) : ℝ := nn q i - (i.2.2:ℝ)^2

/-- The coefficient of `z₂²` in the squared distance. -/
def c2 (i : Ix) : ℝ := (i.2.2:ℝ)^2

/-- One term of the lattice sum. -/
def e0 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ := sqp W (sqd q i z)

/-- First partial derivative of a term in the first parameter. -/
def e1 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ := 2*c1 q i*z.1*sqp1 W (sqd q i z)

/-- First partial derivative of a term in the second parameter. -/
def e2 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ := 2*c2 i*z.2*sqp1 W (sqd q i z)

/-- Second partial derivative of a term in the first parameter. -/
def e11 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ :=
  4*c1 q i^2*z.1^2*sqp2 W (sqd q i z) + 2*c1 q i*sqp1 W (sqd q i z)

/-- Mixed second partial derivative of a term. -/
def e12 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ :=
  4*c1 q i*c2 i*z.1*z.2*sqp2 W (sqd q i z)

/-- Second partial derivative of a term in the second parameter. -/
def e22 (q : Cr) (W : ℝ → ℝ) (i : Ix) (z : ℝ × ℝ) : ℝ :=
  4*c2 i^2*z.2^2*sqp2 W (sqd q i z) + 2*c2 i*sqp1 W (sqd q i z)

/-- The sum of the terms with squared norm at least `n₀` in the unit crystal. -/
def TS (e : Ix → ℝ × ℝ → ℝ) (q : Cr) (n₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑' i : {i : Ix // n₀ ≤ nn q i}, e i z

/-- The linear form with the given two coefficients. -/
abbrev lin (x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lin_apply (x y : ℝ) (v : ℝ × ℝ) : lin x y v = x*v.1 + y*v.2 := by simp [lin]

theorem norm_lin_le (x y : ℝ) : ‖lin x y‖ ≤ |x| + |y| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h3 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h4 : |v.2| ≤ ‖v‖ := norm_snd_le v
  rw [lin_apply, norm_eq_abs]
  calc |x*v.1 + y*v.2| ≤ |x*v.1| + |y*v.2| := abs_add_le _ _
    _ = |x| * |v.1| + |y| * |v.2| := by simp only [abs_mul]
    _ ≤ |x| * ‖v‖ + |y| * ‖v‖ := by gcongr
    _ = _ := by ring

/-! ### Termwise differentiation -/

/-- A sum of functions of two variables may be differentiated term by term on an open convex set if
both partial derivatives have a common summable bound. -/
theorem hasFDerivAt_tsum_lin {ι : Type*} {F a c : ι → ℝ × ℝ → ℝ} {U : ι → ℝ}
    {B : Set (ℝ × ℝ)} (hB : IsOpen B) (hB' : Convex ℝ B) (hU : Summable U)
    (hd : ∀ i, ∀ z ∈ B, HasFDerivAt (F i) (lin (a i z) (c i z)) z)
    (ha : ∀ i, ∀ z ∈ B, |a i z| ≤ U i) (hc : ∀ i, ∀ z ∈ B, |c i z| ≤ U i)
    {z : ℝ × ℝ} (hz : z ∈ B) (h0 : Summable fun i ↦ F i z) :
    HasFDerivAt (fun y ↦ ∑' i, F i y) (lin (∑' i, a i z) (∑' i, c i z)) z := by
  have h := hasFDerivAt_tsum_of_isPreconnected (f := F) (f' := fun i y ↦ lin (a i y) (c i y))
    (u := fun i ↦ 2*U i) (hU.mul_left 2) hB hB'.isPreconnected hd
    (fun i y hy ↦ (norm_lin_le _ _).trans (by linarith [ha i y hy, hc i y hy])) hz h0 hz
  refine h.congr_fderiv ?_
  have s1 : Summable fun i ↦ a i z := hU.of_norm_bounded fun i ↦ ha i z hz
  have s2 : Summable fun i ↦ c i z := hU.of_norm_bounded fun i ↦ hc i z hz
  exact ((s1.hasSum.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (s2.hasSum.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).tsum_eq

/-! ### Geometry of the box -/

/-- The parameters in the box lie within `1/40` of one. -/
theorem box_bounds {b s : ℝ} (hb : 1 < b) (hs : 5 ≤ s) {z : ℝ × ℝ} (hz : z ∈ box b s) :
    ‖z - (1,1)‖ ≤ cb b/s ∧ cb b/s ≤ 1/40 ∧ |z.1 - 1| ≤ cb b/s ∧ |z.2 - 1| ≤ cb b/s ∧
      0 < z.1 ∧ z.1 ≤ 9/8 ∧ 0 < z.2 ∧ z.2 ≤ 9/8 ∧ z.1^2 ≤ 3*z.2^2 := by
  have h1 : ‖z - (1,1)‖ ≤ cb b/s := by
    rw [← dist_eq_norm]
    exact (mem_ball.1 hz).le
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have h2 : cb b/s ≤ 1/40 := by
    have h5 : 5 ≤ b*s := by nlinarith
    rw [cb, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : |z.1 - 1| ≤ cb b/s := (norm_fst_le (z - (1,1))).trans h1
  have h4 : |z.2 - 1| ≤ cb b/s := (norm_snd_le (z - (1,1))).trans h1
  have h3' := abs_le.1 (h3.trans h2)
  have h4' := abs_le.1 (h4.trans h2)
  refine ⟨h1, h2, h3, h4, by linarith [h3'.1], by linarith [h3'.2], by linarith [h4'.1],
    by linarith [h4'.2], ?_⟩
  nlinarith [h3'.1, h3'.2, h4'.1, h4'.2]

theorem isOpen_box (b s : ℝ) : IsOpen (box b s) := isOpen_ball

theorem convex_box (b s : ℝ) : Convex ℝ (box b s) := convex_ball _ _

/-- The unit crystal lies in the box. -/
theorem one_mem_box {b s : ℝ} (hb : 1 < b) (hs : 0 < s) : ((1,1) : ℝ × ℝ) ∈ box b s := by
  refine mem_ball_self ?_
  have hb0 : 0 < b := by linarith
  unfold cb
  positivity

/-- In the box the squared distances stay in the windows of the tail bounds. -/
theorem sqd_window {b s : ℝ} (hb : 1 < b) (hs : 5 ≤ s) {z : ℝ × ℝ} (hz : z ∈ box b s) {q : Cr}
    {i : Ix} (hi : 1 ≤ nn q i) :
    |sqd q i z - nn q i| ≤ 5*nn q i*(cb b/s) ∧ 0 < sqd q i z := by
  obtain ⟨h1, h2, -⟩ := box_bounds hb hs hz
  have h3 := sq_near (q := q) (i := i) (by linarith) h1
  exact ⟨h3, (window hb hs (by linarith) h3).2.2.2.2.2⟩

/-- In the box a term is the interaction at the distance of the site. -/
theorem e0_eq {b s : ℝ} (hb : 1 < b) (hs : 5 ≤ s) {z : ℝ × ℝ} (hz : z ∈ box b s) (q : Cr)
    (W : ℝ → ℝ) (i : Ix) : e0 q W i z = W ‖pt q z i‖ := by
  rw [e0, sqp, ← norm_pt_sq (box_bounds hb hs hz).2.2.2.2.2.2.2.2, sqrt_sq (norm_nonneg _)]

/-! ### Derivatives of one term -/

theorem hasFDerivAt_sqd (q : Cr) (i : Ix) (z : ℝ × ℝ) :
    HasFDerivAt (sqd q i) (lin (2*c1 q i*z.1) (2*c2 i*z.2)) z := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  refine (((h1.pow 2).const_mul (c1 q i)).add ((h2.pow 2).const_mul (c2 i))).congr_fderiv ?_
  ext <;> simp <;> ring

section Terms

variable {b s n₀ M : ℝ} {W : ℝ → ℝ} {q : Cr} {i : Ix} {z : ℝ × ℝ}

theorem hasFDerivAt_e0 (h : SqTail b s n₀ M W) (hρ : 0 < sqd q i z) :
    HasFDerivAt (e0 q W i) (lin (e1 q W i z) (e2 q W i z)) z := by
  refine ((h.d1 _ hρ).comp_hasFDerivAt z (hasFDerivAt_sqd q i z)).congr_fderiv ?_
  ext <;> simp [e1, e2] <;> ring

theorem hasFDerivAt_w1 (h : SqTail b s n₀ M W) (hρ : 0 < sqd q i z) :
    HasFDerivAt (fun y ↦ sqp1 W (sqd q i y))
      (sqp2 W (sqd q i z) • lin (2*c1 q i*z.1) (2*c2 i*z.2)) z :=
  (h.d2 _ hρ).comp_hasFDerivAt z (hasFDerivAt_sqd q i z)

theorem hasFDerivAt_e1 (h : SqTail b s n₀ M W) (hρ : 0 < sqd q i z) :
    HasFDerivAt (e1 q W i) (lin (e11 q W i z) (e12 q W i z)) z := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  refine ((h1.const_mul (2*c1 q i)).mul (hasFDerivAt_w1 h hρ)).congr_fderiv ?_
  ext <;> simp [e11, e12] <;> ring

theorem hasFDerivAt_e2 (h : SqTail b s n₀ M W) (hρ : 0 < sqd q i z) :
    HasFDerivAt (e2 q W i) (lin (e12 q W i z) (e22 q W i z)) z := by
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  refine ((h2.const_mul (2*c2 i)).mul (hasFDerivAt_w1 h hρ)).congr_fderiv ?_
  ext <;> simp [e12, e22] <;> ring

/-! ### Bounds for one term -/

/-- The common bound for the terms and their derivatives, up to a power of `s`. -/
def termBound (M n₀ : ℝ) (q : Cr) (i : Ix) : ℝ := 15*M*n₀^2*(nn q i)⁻¹^2

theorem SqTail.nonneg (hs : 0 < s) (hb : 1 < b) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W) :
    0 ≤ M := by
  have hb0 : 0 < b := by linarith
  have h1 := (h.bd n₀ le_rfl n₀ (by
    rw [sub_self, abs_zero]
    have : 0 < cb b := by unfold cb; positivity
    positivity)).1
  rw [div_self (by linarith), one_pow, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- In the box the terms and their first two derivatives are at most `15 M n₀²` times the inverse
fourth power of the distance, times `1`, `s` or `s²`. -/
theorem term_bounds (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (hz : z ∈ box b s) (hi : n₀ ≤ nn q i) :
    |e0 q W i z| ≤ termBound M n₀ q i ∧ |e1 q W i z| ≤ termBound M n₀ q i*s ∧
      |e2 q W i z| ≤ termBound M n₀ q i*s ∧ |e11 q W i z| ≤ termBound M n₀ q i*s^2 ∧
      |e12 q W i z| ≤ termBound M n₀ q i*s^2 ∧ |e22 q W i z| ≤ termBound M n₀ q i*s^2 := by
  have hn1 : 1 ≤ nn q i := hn.trans hi
  obtain ⟨-, -, -, -, a0, a1, b0, b1, -⟩ := box_bounds hb hs hz
  have hM := SqTail.nonneg (by linarith) hb hn h
  obtain ⟨w0, w1, w2⟩ := h.bd _ hi _ (sqd_window hb hs hz hn1).1
  have hl := layer_sq_le q i
  have hl0 : 0 ≤ (i.2.2:ℝ)^2 := sq_nonneg _
  set n := nn q i with hnn
  have hC1 : |c1 q i| ≤ n := by
    rw [c1, abs_le]
    constructor <;> linarith
  have hC2 : |c2 i| ≤ 3/2*n := by
    rw [c2, abs_of_nonneg hl0]
    exact hl
  set X := M*(n₀/n)^2 with hX
  have hX0 : 0 ≤ X := by positivity
  have eT : termBound M n₀ q i = 15*X := by
    rw [termBound, hX, ← hnn]
    field_simp
  have w1' : n*|sqp1 W (sqd q i z)| ≤ X*s := w1.trans_eq (by rw [hX]; ring)
  have w2' : n^2*|sqp2 W (sqd q i z)| ≤ X*s^2 := w2.trans_eq (by rw [hX]; ring)
  have hs0 : 0 < s := by linarith
  have hss : X*s ≤ X*s^2 := mul_le_mul_of_nonneg_left (by nlinarith) hX0
  have hXs : 0 ≤ X*s := by positivity
  have hXss : 0 ≤ X*s^2 := by positivity
  have az : |z.1| ≤ 9/8 := by rw [abs_of_pos a0]; exact a1
  have bz : |z.2| ≤ 9/8 := by rw [abs_of_pos b0]; exact b1
  have az2 : z.1^2 ≤ (9/8)^2 := by gcongr
  have bz2 : z.2^2 ≤ (9/8)^2 := by gcongr
  have p1 := abs_nonneg (sqp1 W (sqd q i z))
  have p2 := abs_nonneg (sqp2 W (sqd q i z))
  rw [eT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : |e0 q W i z| ≤ X := w0
    linarith
  · rw [e1, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
    calc 2*|c1 q i| * |z.1| * |sqp1 W (sqd q i z)|
        ≤ 2*n*(9/8)*|sqp1 W (sqd q i z)| := by gcongr
      _ = 9/4*(n*|sqp1 W (sqd q i z)|) := by ring
      _ ≤ 9/4*(X*s) := by gcongr
      _ ≤ _ := by linarith
  · rw [e2, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
    calc 2*|c2 i| * |z.2| * |sqp1 W (sqd q i z)|
        ≤ 2*(3/2*n)*(9/8)*|sqp1 W (sqd q i z)| := by gcongr
      _ = 27/8*(n*|sqp1 W (sqd q i z)|) := by ring
      _ ≤ 27/8*(X*s) := by gcongr
      _ ≤ _ := by linarith
  · calc |e11 q W i z| ≤ 4*|c1 q i|^2*z.1^2*|sqp2 W (sqd q i z)|
          + 2*|c1 q i| * |sqp1 W (sqd q i z)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul (2*c1 q i), abs_mul 2, sq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 4*c1 q i^2*z.1^2),
            abs_of_pos (two_pos : (0:ℝ) < 2)]
      _ ≤ 4*n^2*(9/8)^2*|sqp2 W (sqd q i z)| + 2*n*|sqp1 W (sqd q i z)| := by gcongr
      _ = 81/16*(n^2*|sqp2 W (sqd q i z)|) + 2*(n*|sqp1 W (sqd q i z)|) := by ring
      _ ≤ 81/16*(X*s^2) + 2*(X*s) := by gcongr
      _ ≤ _ := by linarith
  · calc |e12 q W i z| = 4*|c1 q i| * |c2 i| * |z.1| * |z.2| * |sqp2 W (sqd q i z)| := by
          simp only [e12, abs_mul, abs_of_pos (four_pos : (0:ℝ) < 4)]
      _ ≤ 4*n*(3/2*n)*(9/8)*(9/8)*|sqp2 W (sqd q i z)| := by gcongr
      _ = 243/32*(n^2*|sqp2 W (sqd q i z)|) := by ring
      _ ≤ 243/32*(X*s^2) := by gcongr
      _ ≤ _ := by linarith
  · calc |e22 q W i z| ≤ 4*|c2 i|^2*z.2^2*|sqp2 W (sqd q i z)|
          + 2*|c2 i| * |sqp1 W (sqd q i z)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul (2*c2 i), abs_mul 2, sq_abs,
            abs_of_nonneg (by positivity : 0 ≤ 4*c2 i^2*z.2^2),
            abs_of_pos (two_pos : (0:ℝ) < 2)]
      _ ≤ 4*(3/2*n)^2*(9/8)^2*|sqp2 W (sqd q i z)| + 2*(3/2*n)*|sqp1 W (sqd q i z)| := by gcongr
      _ = 729/64*(n^2*|sqp2 W (sqd q i z)|) + 3*(n*|sqp1 W (sqd q i z)|) := by ring
      _ ≤ 729/64*(X*s^2) + 3*(X*s) := by gcongr
      _ ≤ _ := by linarith

end Terms

/-! ### Summation -/

theorem summable_termBound (M n₀ : ℝ) (q : Cr) :
    Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ termBound M n₀ q i :=
  ((summable_nn q).comp_injective Subtype.val_injective).mul_left _

theorem tsum_termBound_le {M n₀ : ℝ} (hM : 0 ≤ M) (q : Cr) :
    ∑' i : {i : Ix // n₀ ≤ nn q i}, termBound M n₀ q i ≤ 15*M*n₀^2*S4 q := by
  unfold termBound
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Summable.tsum_subtype_le (fun i : Ix ↦ (nn q i)⁻¹^2) {i | n₀ ≤ nn q i}
    (fun i ↦ by positivity) (summable_nn q)

section Sums

variable {b s n₀ M : ℝ} {W : ℝ → ℝ} {z : ℝ × ℝ}

/-- All six lattice sums converge absolutely in the box. -/
theorem lattice_summable (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (hz : z ∈ box b s) (q : Cr) :
    (Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e0 q W i z|) ∧
    (Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e1 q W i z|) ∧
    (Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e2 q W i z|) ∧
    (Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e11 q W i z|) ∧
    (Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e12 q W i z|) ∧
    Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e22 q W i z| := by
  have hU := summable_termBound M n₀ q
  have key (e : Ix → ℝ × ℝ → ℝ) (r : ℝ)
      (he : ∀ i, n₀ ≤ nn q i → |e i z| ≤ termBound M n₀ q i*r) :
      Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e i z| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ he i i.2) (hU.mul_right r)
  have tb (i : Ix) (hi : n₀ ≤ nn q i) := term_bounds hb hs hn h hz hi
  exact ⟨key _ 1 fun i hi ↦ by rw [mul_one]; exact (tb i hi).1,
    key _ s fun i hi ↦ (tb i hi).2.1, key _ s fun i hi ↦ (tb i hi).2.2.1,
    key _ (s^2) fun i hi ↦ (tb i hi).2.2.2.1, key _ (s^2) fun i hi ↦ (tb i hi).2.2.2.2.1,
    key _ (s^2) fun i hi ↦ (tb i hi).2.2.2.2.2⟩

/-- The absolute lattice sums of order `j` are at most `15 M n₀² S₄ s^j` in the box. -/
theorem lattice_bd (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (hz : z ∈ box b s) (q : Cr) :
    (∑' i : {i : Ix // n₀ ≤ nn q i}, |e0 q W i z| ≤ 15*M*n₀^2*S4 q) ∧
    (∑' i : {i : Ix // n₀ ≤ nn q i}, |e1 q W i z| ≤ 15*M*n₀^2*S4 q*s) ∧
    (∑' i : {i : Ix // n₀ ≤ nn q i}, |e2 q W i z| ≤ 15*M*n₀^2*S4 q*s) ∧
    (∑' i : {i : Ix // n₀ ≤ nn q i}, |e11 q W i z| ≤ 15*M*n₀^2*S4 q*s^2) ∧
    (∑' i : {i : Ix // n₀ ≤ nn q i}, |e12 q W i z| ≤ 15*M*n₀^2*S4 q*s^2) ∧
    ∑' i : {i : Ix // n₀ ≤ nn q i}, |e22 q W i z| ≤ 15*M*n₀^2*S4 q*s^2 := by
  have hU := summable_termBound M n₀ q
  have hs0 : 0 < s := by linarith
  have hM := SqTail.nonneg hs0 hb hn h
  have key (e : Ix → ℝ × ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
      (he : ∀ i, n₀ ≤ nn q i → |e i z| ≤ termBound M n₀ q i*r)
      (hsum : Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e i z|) :
      ∑' i : {i : Ix // n₀ ≤ nn q i}, |e i z| ≤ 15*M*n₀^2*S4 q*r := by
    calc _ ≤ ∑' i : {i : Ix // n₀ ≤ nn q i}, termBound M n₀ q i*r :=
          hsum.tsum_le_tsum (fun i ↦ he i i.2) (hU.mul_right r)
      _ = (∑' i : {i : Ix // n₀ ≤ nn q i}, termBound M n₀ q i)*r := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right (tsum_termBound_le hM q) hr
  have tb (i : Ix) (hi : n₀ ≤ nn q i) := term_bounds hb hs hn h hz hi
  obtain ⟨t0, t1, t2, t11, t12, t22⟩ := lattice_summable hb hs hn h hz q
  refine ⟨?_, key _ s hs0.le (fun i hi ↦ (tb i hi).2.1) t1,
    key _ s hs0.le (fun i hi ↦ (tb i hi).2.2.1) t2,
    key _ (s^2) (sq_nonneg s) (fun i hi ↦ (tb i hi).2.2.2.1) t11,
    key _ (s^2) (sq_nonneg s) (fun i hi ↦ (tb i hi).2.2.2.2.1) t12,
    key _ (s^2) (sq_nonneg s) (fun i hi ↦ (tb i hi).2.2.2.2.2) t22⟩
  have := key _ 1 zero_le_one (fun i hi ↦ by rw [mul_one]; exact (tb i hi).1) t0
  rwa [mul_one] at this

theorem abs_TS_le_tsum {q : Cr} (e : Ix → ℝ × ℝ → ℝ)
    (hsum : Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e i z|) :
    |TS e q n₀ z| ≤ ∑' i : {i : Ix // n₀ ≤ nn q i}, |e i z| := by
  have h1 := norm_tsum_le_tsum_norm (f := fun i : {i : Ix // n₀ ≤ nn q i} ↦ e i z)
    (by simpa only [norm_eq_abs] using hsum)
  simpa only [norm_eq_abs, TS] using h1

/-- The lattice sums themselves obey the same bounds. -/
theorem abs_TS_le (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (hz : z ∈ box b s) (q : Cr) :
    |TS (e0 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q ∧ |TS (e1 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q*s ∧
    |TS (e2 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q*s ∧ |TS (e11 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q*s^2 ∧
    |TS (e12 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q*s^2 ∧
    |TS (e22 q W) q n₀ z| ≤ 15*M*n₀^2*S4 q*s^2 := by
  obtain ⟨t0, t1, t2, t11, t12, t22⟩ := lattice_summable hb hs hn h hz q
  obtain ⟨b0, b1, b2, b11, b12, b22⟩ := lattice_bd hb hs hn h hz q
  exact ⟨(abs_TS_le_tsum (e0 q W) t0).trans b0, (abs_TS_le_tsum (e1 q W) t1).trans b1,
    (abs_TS_le_tsum (e2 q W) t2).trans b2, (abs_TS_le_tsum (e11 q W) t11).trans b11,
    (abs_TS_le_tsum (e12 q W) t12).trans b12, (abs_TS_le_tsum (e22 q W) t22).trans b22⟩

/-- Termwise differentiation of a lattice sum on the box. -/
theorem hasFDerivAt_TS {q : Cr} {e a c : Ix → ℝ × ℝ → ℝ} {U : Ix → ℝ}
    (hU : Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ U i)
    (hd : ∀ i, n₀ ≤ nn q i → ∀ y ∈ box b s, HasFDerivAt (e i) (lin (a i y) (c i y)) y)
    (ha : ∀ i, n₀ ≤ nn q i → ∀ y ∈ box b s, |a i y| ≤ U i)
    (hc : ∀ i, n₀ ≤ nn q i → ∀ y ∈ box b s, |c i y| ≤ U i) (hz : z ∈ box b s)
    (h0 : Summable fun i : {i : Ix // n₀ ≤ nn q i} ↦ |e i z|) :
    HasFDerivAt (TS e q n₀) (lin (TS a q n₀ z) (TS c q n₀ z)) z :=
  hasFDerivAt_tsum_lin (F := fun (i : {i : Ix // n₀ ≤ nn q i}) ↦ e i)
    (a := fun (i : {i : Ix // n₀ ≤ nn q i}) ↦ a i) (c := fun (i : {i : Ix // n₀ ≤ nn q i}) ↦ c i)
    (isOpen_box b s) (convex_box b s) hU (fun i ↦ hd i i.2) (fun i ↦ ha i i.2)
    (fun i ↦ hc i i.2) hz (summable_abs_iff.1 h0)

/-- In the box the lattice sum is twice differentiable, and all derivatives may be taken term by
term. -/
theorem lattice_C2 (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (hz : z ∈ box b s) (q : Cr) :
    HasFDerivAt (TS (e0 q W) q n₀) (lin (TS (e1 q W) q n₀ z) (TS (e2 q W) q n₀ z)) z ∧
    HasFDerivAt (TS (e1 q W) q n₀) (lin (TS (e11 q W) q n₀ z) (TS (e12 q W) q n₀ z)) z ∧
    HasFDerivAt (TS (e2 q W) q n₀) (lin (TS (e12 q W) q n₀ z) (TS (e22 q W) q n₀ z)) z := by
  have hU := summable_termBound M n₀ q
  have pos (i : Ix) (hi : n₀ ≤ nn q i) (y : ℝ × ℝ) (hy : y ∈ box b s) : 0 < sqd q i y :=
    (sqd_window hb hs hy (hn.trans hi)).2
  obtain ⟨t0, t1, t2, -, -, -⟩ := lattice_summable hb hs hn h hz q
  refine ⟨?_, ?_, ?_⟩
  · exact hasFDerivAt_TS (U := fun i ↦ termBound M n₀ q i*s) (hU.mul_right s)
      (fun i hi y hy ↦ hasFDerivAt_e0 h (pos i hi y hy))
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.1)
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.2.1) hz t0
  · exact hasFDerivAt_TS (U := fun i ↦ termBound M n₀ q i*s^2) (hU.mul_right (s^2))
      (fun i hi y hy ↦ hasFDerivAt_e1 h (pos i hi y hy))
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.2.2.1)
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.2.2.2.1) hz t1
  · exact hasFDerivAt_TS (U := fun i ↦ termBound M n₀ q i*s^2) (hU.mul_right (s^2))
      (fun i hi y hy ↦ hasFDerivAt_e2 h (pos i hi y hy))
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.2.2.2.1)
      (fun i hi y hy ↦ (term_bounds hb hs hn h hy hi).2.2.2.2.2) hz t2

theorem continuous_sqd (q : Cr) (i : Ix) : Continuous (sqd q i) := by
  unfold sqd
  fun_prop

/-- The three second derivatives of the lattice sum are continuous on the box. -/
theorem lattice_continuousOn (hb : 1 < b) (hs : 5 ≤ s) (hn : 1 ≤ n₀) (h : SqTail b s n₀ M W)
    (q : Cr) : ContinuousOn (TS (e11 q W) q n₀) (box b s) ∧
      ContinuousOn (TS (e12 q W) q n₀) (box b s) ∧
      ContinuousOn (TS (e22 q W) q n₀) (box b s) := by
  have hU := (summable_termBound M n₀ q).mul_right (s^2)
  have tb (i : {i : Ix // n₀ ≤ nn q i}) (y : ℝ × ℝ) (hy : y ∈ box b s) :=
    term_bounds hb hs hn h hy i.2
  have maps (i : {i : Ix // n₀ ≤ nn q i}) : MapsTo (sqd q i) (box b s) (Ioi 0) := fun y hy ↦
    (sqd_window hb hs hy (hn.trans i.2)).2
  have g1 (i : {i : Ix // n₀ ≤ nn q i}) :
      ContinuousOn (fun y ↦ sqp1 W (sqd q i y)) (box b s) :=
    ContinuousOn.comp (t := Ioi 0)
      (fun ρ hρ ↦ (h.d2 ρ hρ).continuousAt.continuousWithinAt)
      (continuous_sqd q i).continuousOn (maps i)
  have g2 (i : {i : Ix // n₀ ≤ nn q i}) :
      ContinuousOn (fun y ↦ sqp2 W (sqd q i y)) (box b s) :=
    h.c2.comp (continuous_sqd q i).continuousOn (maps i)
  refine ⟨?_, ?_, ?_⟩
  · refine continuousOn_tsum (fun i ↦ ?_) hU fun i y hy ↦ (tb i y hy).2.2.2.1
    exact ((Continuous.continuousOn (by fun_prop)).mul (g2 i)).add
      (continuousOn_const.mul (g1 i))
  · refine continuousOn_tsum (fun i ↦ ?_) hU fun i y hy ↦ (tb i y hy).2.2.2.2.1
    exact (Continuous.continuousOn (by fun_prop)).mul (g2 i)
  · refine continuousOn_tsum (fun i ↦ ?_) hU fun i y hy ↦ (tb i y hy).2.2.2.2.2
    exact ((Continuous.continuousOn (by fun_prop)).mul (g2 i)).add
      (continuousOn_const.mul (g1 i))

/-- In the box the lattice sum is the sum of the interaction over the distances of the sites. -/
theorem lattice_sum_eq (hb : 1 < b) (hs : 5 ≤ s) (hz : z ∈ box b s) (q : Cr) (n₀ : ℝ)
    (W : ℝ → ℝ) : TS (e0 q W) q n₀ z = ∑' i : {i : Ix // n₀ ≤ nn q i}, W ‖pt q z i‖ :=
  tsum_congr fun i ↦ e0_eq hb hs hz q W i

end Sums

end Crystal.Branch
