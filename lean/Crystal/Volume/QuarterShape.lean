-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Shares
import Mathlib

/-!
# Quarters of octahedra in an accurate patch

In the layers four sites with the distances of a quarter belong to a regular octahedron. Its
twelve edges determine the diagonal, so in a packing the diagonal of a quarter differs from its
ideal length by at most a multiple of the excess of the contacts.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales
open scoped Classical RealInnerProductSpace

/-! ### The diagonals of a nearly regular octahedron -/

/-- Three vectors with nearly orthogonal directions and squared length near two dominate their
coefficients. -/
theorem coefficients_le {d₁ d₂ d₃ : Point} {s : ℝ} (hs : s ≤ 1 / 10)
    (h₁ : 3 / 2 ≤ ‖d₁‖ ^ 2) (h₂ : 3 / 2 ≤ ‖d₂‖ ^ 2) (h₃ : 3 / 2 ≤ ‖d₃‖ ^ 2)
    (h₁₂ : |⟪d₁, d₂⟫| ≤ s) (h₁₃ : |⟪d₁, d₃⟫| ≤ s) (h₂₃ : |⟪d₂, d₃⟫| ≤ s) (a b c : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ ‖a • d₁ + b • d₂ + c • d₃‖ ^ 2 := by
  have expand : ‖a • d₁ + b • d₂ + c • d₃‖ ^ 2 = a ^ 2 * ‖d₁‖ ^ 2 + b ^ 2 * ‖d₂‖ ^ 2 +
      c ^ 2 * ‖d₃‖ ^ 2 + 2 * (a * b * ⟪d₁, d₂⟫ + a * c * ⟪d₁, d₃⟫ + b * c * ⟪d₂, d₃⟫) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_smul, norm_smul, norm_smul,
      mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, sq_abs]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  have cross (x y m : ℝ) (hm : |m| ≤ s) : -((x ^ 2 + y ^ 2) / 20) ≤ x * y * m := by
    obtain ⟨l, u⟩ := abs_le.mp (hm.trans hs)
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (x - y)),
      mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (x + y)), sq_nonneg (x - y), sq_nonneg (x + y)]
  have c₁ := cross a b _ h₁₂
  have c₂ := cross a c _ h₁₃
  have c₃ := cross b c _ h₂₃
  have m₁ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)
  have m₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
  have m₃ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg c)
  rw [expand]
  linarith only [c₁, c₂, c₃, m₁, m₂, m₃, sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- A vector with small inner products with three such vectors is small. -/
theorem small_of_inner {d₁ d₂ d₃ u : Point} {s : ℝ} (hs : s ≤ 1 / 10)
    (h₁ : 3 / 2 ≤ ‖d₁‖ ^ 2) (h₂ : 3 / 2 ≤ ‖d₂‖ ^ 2) (h₃ : 3 / 2 ≤ ‖d₃‖ ^ 2)
    (h₁₂ : |⟪d₁, d₂⟫| ≤ s) (h₁₃ : |⟪d₁, d₃⟫| ≤ s) (h₂₃ : |⟪d₂, d₃⟫| ≤ s)
    (u₁ : |⟪u, d₁⟫| ≤ s) (u₂ : |⟪u, d₂⟫| ≤ s) (u₃ : |⟪u, d₃⟫| ≤ s) : ‖u‖ ^ 2 ≤ 9 * s ^ 2 := by
  have low := coefficients_le hs h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have indep : LinearIndependent ℝ ![d₁, d₂, d₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val] at hg
    have := low (g 0) (g 1) (g 2)
    rw [hg, norm_zero] at this
    have z₀ : g 0 ^ 2 = 0 := by
      nlinarith only [this, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    have z₁ : g 1 ^ 2 = 0 := by
      nlinarith only [this, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    have z₂ : g 2 ^ 2 = 0 := by
      nlinarith only [this, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    intro k
    fin_cases k
    · exact pow_eq_zero_iff two_ne_zero |>.mp z₀
    · exact pow_eq_zero_iff two_ne_zero |>.mp z₁
    · exact pow_eq_zero_iff two_ne_zero |>.mp z₂
  let basis := basisOfLinearIndependentOfCardEqFinrank indep (by simp)
  have value (k : Fin 3) : basis k = ![d₁, d₂, d₃] k := by simp [basis]
  obtain ⟨a, b, c, hu⟩ : ∃ a b c : ℝ, u = a • d₁ + b • d₂ + c • d₃ := by
    refine ⟨basis.repr u 0, basis.repr u 1, basis.repr u 2, ?_⟩
    have := basis.sum_repr u
    rw [Fin.sum_univ_three, value, value, value] at this
    simpa using this.symm
  have size : ‖u‖ ^ 2 = a * ⟪u, d₁⟫ + b * ⟪u, d₂⟫ + c * ⟪u, d₃⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hu]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  have coeff := low a b c
  rw [← hu] at coeff
  have term (x m : ℝ) (hm : |m| ≤ s) : x * m ≤ x ^ 2 / 2 + s ^ 2 / 2 := by
    have : m ^ 2 ≤ s ^ 2 := by rw [← sq_abs m]; exact pow_le_pow_left₀ (abs_nonneg m) hm 2
    nlinarith only [this, sq_nonneg (x - m)]
  have t₁ := term a _ u₁
  have t₂ := term b _ u₂
  have t₃ := term c _ u₃
  nlinarith only [size, coeff, t₁, t₂, t₃, sq_nonneg s]

/-- The four edges between two diagonals. -/
theorem diagonal_pair {a a' b b' : Point} {s : ℝ} (h₁ : |‖a - b‖ ^ 2 - 1| ≤ s)
    (h₂ : |‖a - b'‖ ^ 2 - 1| ≤ s) (h₃ : |‖a' - b‖ ^ 2 - 1| ≤ s) (h₄ : |‖a' - b'‖ ^ 2 - 1| ≤ s) :
    |⟪a - a', b - b'⟫| ≤ 2 * s ∧ |⟪(a + a') - (b + b'), a - a'⟫| ≤ 2 * s ∧
      |⟪(a + a') - (b + b'), b - b'⟫| ≤ 2 * s ∧
        |‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 + ‖(a + a') - (b + b')‖ ^ 2 - 4| ≤ 4 * s := by
  have sq (x y : Point) : ‖x - y‖ ^ 2 = ⟪x, x⟫ - 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [sq] at h₁ h₂ h₃ h₄ ⊢
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_comm a a', real_inner_comm a b, real_inner_comm a b', real_inner_comm a' b,
    real_inner_comm a' b', real_inner_comm b b'] at h₁ h₂ h₃ h₄ ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  obtain ⟨l₁, u₁⟩ := h₁
  obtain ⟨l₂, u₂⟩ := h₂
  obtain ⟨l₃, u₃⟩ := h₃
  obtain ⟨l₄, u₄⟩ := h₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [l₁, u₁, l₂, u₂, l₃, u₃, l₄, u₄]

/-- In a nearly regular octahedron the squared length of a diagonal is two up to a multiple of
the error of the twelve edges. -/
theorem diagonal_near {a a' b b' c c' : Point} {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 40)
    (ha : 3 / 2 ≤ ‖a - a'‖ ^ 2) (hb : 3 / 2 ≤ ‖b - b'‖ ^ 2) (hc : 3 / 2 ≤ ‖c - c'‖ ^ 2)
    (ab : |‖a - b‖ ^ 2 - 1| ≤ s) (ab' : |‖a - b'‖ ^ 2 - 1| ≤ s) (a'b : |‖a' - b‖ ^ 2 - 1| ≤ s)
    (a'b' : |‖a' - b'‖ ^ 2 - 1| ≤ s) (ac : |‖a - c‖ ^ 2 - 1| ≤ s) (ac' : |‖a - c'‖ ^ 2 - 1| ≤ s)
    (a'c : |‖a' - c‖ ^ 2 - 1| ≤ s) (a'c' : |‖a' - c'‖ ^ 2 - 1| ≤ s)
    (bc : |‖b - c‖ ^ 2 - 1| ≤ s) (bc' : |‖b - c'‖ ^ 2 - 1| ≤ s) (b'c : |‖b' - c‖ ^ 2 - 1| ≤ s)
    (b'c' : |‖b' - c'‖ ^ 2 - 1| ≤ s) : 2 - 10 * s ≤ ‖a - a'‖ ^ 2 := by
  obtain ⟨o₁, p₁, q₁, r₁⟩ := diagonal_pair ab ab' a'b a'b'
  obtain ⟨o₂, p₂, q₂, r₂⟩ := diagonal_pair ac ac' a'c a'c'
  obtain ⟨o₃, p₃, q₃, r₃⟩ := diagonal_pair bc bc' b'c b'c'
  have four (x : ℝ) (h : |x| ≤ 2 * s) : |x| ≤ 4 * s := h.trans (by linarith only [hs₀])
  have third {x y : ℝ} (hx : |x| ≤ 2 * s) (hy : |y| ≤ 2 * s) : |x - y| ≤ 4 * s :=
    (abs_sub _ _).trans (by linarith only [hx, hy])
  have t₁ : |⟪(a + a') - (b + b'), c - c'⟫| ≤ 4 * s := by
    have := third q₂ q₃
    rwa [← inner_sub_left, sub_sub_sub_cancel_right] at this
  have t₂ : |⟪(a + a') - (c + c'), b - b'⟫| ≤ 4 * s := by
    have := third q₁ (y := -⟪(b + b') - (c + c'), b - b'⟫) (by rwa [abs_neg])
    rw [sub_neg_eq_add, ← inner_add_left, sub_add_sub_cancel] at this
    exact this
  have small : 4 * s ≤ 1 / 10 := by linarith only [hs]
  have m₁ := small_of_inner small ha hb hc (four _ o₁) (four _ o₂) (four _ o₃)
    (four _ p₁) (four _ q₁) t₁
  have m₂ := small_of_inner small ha hb hc (four _ o₁) (four _ o₂) (four _ o₃)
    (four _ p₂) t₂ (four _ q₂)
  have e₁ := (abs_le.mp r₁).1
  have e₂ := (abs_le.mp r₂).1
  have e₃ := (abs_le.mp r₃).2
  have square : s ^ 2 ≤ s / 40 := by nlinarith only [hs₀, hs]
  have pos := sq_nonneg ‖(b + b') - (c + c')‖
  linarith only [m₁, m₂, e₁, e₂, e₃, square, pos, hs₀]

/-! ### The octahedron in the layers -/

/-- If the ends of a diagonal have a common neighbour, the opposite point is a site. -/
theorem opposite_site {σ : ℤ → ZMod 3} {P Q R : Geo.Z3} (hP : P ∈ Geo.Site σ)
    (hQ : Q ∈ Geo.Site σ) (hR : R ∈ Geo.Site σ) (PQ : Geo.N (P - Q) = 18)
    (PR : Geo.N (P - R) = 9) (QR : Geo.N (Q - R) = 9) : P + Q - R ∈ Geo.Site σ := by
  obtain ⟨p, q, k⟩ := P
  obtain ⟨p', q', k'⟩ := Q
  obtain ⟨u, v, l⟩ := R
  obtain ⟨h₁, h₂⟩ := hP
  obtain ⟨h₁', h₂'⟩ := hQ
  obtain ⟨g₁, g₂⟩ := hR
  simp only at h₁ h₂ h₁' h₂' g₁ g₂
  obtain ⟨a, rfl⟩ : ∃ a, p = u + a := ⟨p - u, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = v + b := ⟨q - v, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = l + m := ⟨k - l, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, p' = u + c := ⟨p' - u, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, q' = v + d := ⟨q' - v, by ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, k' = l + n := ⟨k' - l, by ring⟩
  have form₁ : a ^ 2 + a * b + b ^ 2 + 6 * m ^ 2 = 9 := by
    rw [← PR]; simp [Geo.N]
  have form₂ : c ^ 2 + c * d + d ^ 2 + 6 * n ^ 2 = 9 := by
    rw [← QR]; simp [Geo.N]
  have form₃ : (a - c) ^ 2 + (a - c) * (b - d) + (b - d) ^ 2 + 6 * (m - n) ^ 2 = 18 := by
    rw [← PQ]; simp [Geo.N]
  have hm : -1 ≤ m ∧ m ≤ 1 := by
    constructor <;> nlinarith only [form₁, sq_nonneg (2 * a + b), sq_nonneg b]
  have hn : -1 ≤ n ∧ n ≤ 1 := by
    constructor <;> nlinarith only [form₂, sq_nonneg (2 * c + d), sq_nonneg d]
  have goal₁ (e₁ : ((u + a + (u + c) - u : ℤ) : ZMod 3) = σ (l + m + (l + n) - l))
      (e₂ : ((v + b + (v + d) - v : ℤ) : ZMod 3) = σ (l + m + (l + n) - l)) :
      ((u + a, v + b, l + m) + (u + c, v + d, l + n) - (u, v, l) : Geo.Z3) ∈ Geo.Site σ :=
    ⟨e₁, e₂⟩
  push_cast at h₁ h₂ h₁' h₂'
  by_cases m₀ : m = 0
  · subst m₀
    rw [add_zero] at h₁ h₂
    refine goal₁ ?_ ?_
    · rw [show l + 0 + (l + n) - l = l + n by ring, ← h₁']
      push_cast
      linear_combination h₁ - g₁
    · rw [show l + 0 + (l + n) - l = l + n by ring, ← h₂']
      push_cast
      linear_combination h₂ - g₂
  by_cases n₀ : n = 0
  · subst n₀
    rw [add_zero] at h₁' h₂'
    refine goal₁ ?_ ?_
    · rw [show l + m + (l + 0) - l = l + m by ring, ← h₁]
      push_cast
      linear_combination h₁' - g₁
    · rw [show l + m + (l + 0) - l = l + m by ring, ← h₂]
      push_cast
      linear_combination h₂' - g₂
  exfalso
  by_cases mn : m = n
  · subst mn
    obtain ⟨x, hx⟩ : (3 : ℤ) ∣ a - c := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
      push_cast
      linear_combination h₁ - h₁'
    obtain ⟨y, hy⟩ : (3 : ℤ) ∣ b - d := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
      push_cast
      linear_combination h₂ - h₂'
    rw [hx, hy] at form₃
    have two : x ^ 2 + x * y + y ^ 2 = 2 := by linarith only [form₃]
    have hx' : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> nlinarith only [two, sq_nonneg (x + 2 * y)]
    have hy' : -1 ≤ y ∧ y ≤ 1 := by
      constructor <;> nlinarith only [two, sq_nonneg (2 * x + y)]
    obtain ⟨x₁, x₂⟩ := hx'
    obtain ⟨y₁, y₂⟩ := hy'
    interval_cases x <;> interval_cases y <;> omega
  · have far : (m - n) ^ 2 = 4 := by
      obtain ⟨m₁, m₂⟩ := hm
      obtain ⟨n₁, n₂⟩ := hn
      interval_cases m <;> interval_cases n <;> simp_all
    nlinarith only [form₃, far, sq_nonneg (2 * (a - c) + (b - d)), sq_nonneg (b - d)]

theorem pos_opposite (P Q R : Geo.Z3) :
    Geo.pos (P + Q - R) = Geo.pos P + Geo.pos Q - Geo.pos R := by
  ext k
  fin_cases k <;> simp [Geo.pos] <;> ring

theorem form_of_dist {P Q : Geo.Z3} {n : ℤ} (h : dist (Geo.pos P) (Geo.pos Q) ^ 2 = n / 9) :
    Geo.N (P - Q) = n := by
  rw [site_dist_sq] at h
  have : (Geo.N (P - Q) : ℝ) = n := by linarith only [h]
  exact_mod_cast this

/-- The opposite point of a common neighbour is a point of the layers. -/
theorem opposite_layer {σ : ℤ → ZMod 3} {a b v : Point} (ha : a ∈ Geo.Bar σ)
    (hb : b ∈ Geo.Bar σ) (hv : v ∈ Geo.Bar σ) (ab : dist a b ^ 2 = 2) (av : dist a v = 1)
    (bv : dist b v = 1) : a + b - v ∈ Geo.Bar σ := by
  obtain ⟨P, hP, rfl⟩ := ha
  obtain ⟨Q, hQ, rfl⟩ := hb
  obtain ⟨R, hR, rfl⟩ := hv
  refine ⟨P + Q - R, opposite_site hP hQ hR (form_of_dist ?_) (form_of_dist ?_)
    (form_of_dist ?_), pos_opposite P Q R⟩
  · rw [ab]; norm_num
  · rw [av]; norm_num
  · rw [bv]; norm_num

/-- The lengths in the octahedron completed from a quarter. -/
theorem octahedron_lengths {a b v w : Point} (ab : dist a b ^ 2 = 2) (av : dist a v = 1)
    (bv : dist b v = 1) (aw : dist a w = 1) (bw : dist b w = 1) (vw : dist v w = 1) :
    dist a (a + b - v) = 1 ∧ dist b (a + b - v) = 1 ∧ dist a (a + b - w) = 1 ∧
      dist b (a + b - w) = 1 ∧ dist v (a + b - w) = 1 ∧ dist (a + b - v) w = 1 ∧
        dist (a + b - v) (a + b - w) = 1 ∧ dist v (a + b - v) ^ 2 = 2 ∧
          dist w (a + b - w) ^ 2 = 2 := by
  have sq (x y : Point) : dist x y ^ 2 = ⟪x, x⟫ - 2 * ⟪x, y⟫ + ⟪y, y⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have one {x y : Point} (h : dist x y ^ 2 = 1) : dist x y = 1 :=
    (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h
  have av' : dist a v ^ 2 = 1 := by rw [av, one_pow]
  have bv' : dist b v ^ 2 = 1 := by rw [bv, one_pow]
  have aw' : dist a w ^ 2 = 1 := by rw [aw, one_pow]
  have bw' : dist b w ^ 2 = 1 := by rw [bw, one_pow]
  have vw' : dist v w ^ 2 = 1 := by rw [vw, one_pow]
  have s₁ : dist a (a + b - v) = dist b v := by
    rw [dist_comm b v, dist_eq_norm, dist_eq_norm]; congr 1; abel
  have s₂ : dist b (a + b - v) = dist a v := by
    rw [dist_comm a v, dist_eq_norm, dist_eq_norm]; congr 1; abel
  have s₃ : dist a (a + b - w) = dist b w := by
    rw [dist_comm b w, dist_eq_norm, dist_eq_norm]; congr 1; abel
  have s₄ : dist b (a + b - w) = dist a w := by
    rw [dist_comm a w, dist_eq_norm, dist_eq_norm]; congr 1; abel
  have s₅ : dist (a + b - v) (a + b - w) = dist v w := by
    rw [dist_comm v w, dist_eq_norm, dist_eq_norm]; congr 1; abel
  refine ⟨s₁.trans bv, s₂.trans av, s₃.trans bw, s₄.trans aw, one ?_, one ?_, s₅.trans vw,
    ?_, ?_⟩
  all_goals
    rw [sq] at ab av' bv' aw' bw' vw' ⊢
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_comm a b, real_inner_comm a v, real_inner_comm a w, real_inner_comm b v,
      real_inner_comm b w] at ab av' bv' aw' bw' vw' ⊢
    linarith only [ab, av', bv', aw', bw', vw']

/-! ### Quarters of an accurate patch -/

theorem sqrt_two_bounds : 141 / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

section Chart
variable {Λ : Set Point} {i : Point} {r ε : ℝ} {σ : ℤ → ZMod 3} {g : Geo.E3 ≃ₗᵢ[ℝ] Geo.E3}
  {A : Set Geo.E3} {f : Geo.E3 → Geo.E3}

theorem chart_layer (chart : Geo.IsChart Λ i r ε σ g A f) {x : Point} (hx : x ∈ A) :
    f x ∈ Geo.Bar σ := (chart.cod ⟨x, hx, rfl⟩).1

/-- Near points of a chart correspond to contacts. -/
theorem chart_contact (chart : Geo.IsChart Λ i r ε σ g A f) (hε : ε ≤ 1 / 200) {x y : Point}
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (near : dist x y ≤ 251 / 200) :
    dist (f x) (f y) = 1 := by
  have close := abs_le.mp (chart_dist chart hx hy)
  exact site_contact chart.adj (chart_layer chart hx) (chart_layer chart hy)
    (fun h => ne (chart.inj hx hy h)) (by linarith only [close.1, near, hε])

/-- The ends of the diagonal of a quarter correspond to sites with squared distance two. -/
theorem chart_diagonal (chart : Geo.IsChart Λ i r ε σ g A f) (hε : ε ≤ 1 / 200) {x y : Point}
    (hx : x ∈ A) (hy : y ∈ A) (low : 251 / 200 ≤ dist x y) (high : dist x y ≤ Real.sqrt 2) :
    dist (f x) (f y) ^ 2 = 2 := by
  have close := abs_le.mp (chart_dist chart hx hy)
  have root := sqrt_two_bounds.2
  have up : dist (f x) (f y) ≤ 143 / 100 := by linarith only [close.1, high, root, hε]
  have down : 6 / 5 ≤ dist (f x) (f y) := by linarith only [close.2, low, hε]
  have ne : f x ≠ f y := fun h => by
    rw [h, dist_self] at down
    norm_num at down
  obtain ⟨P, hP, eP⟩ := chart_layer chart hx
  obtain ⟨Q, hQ, eQ⟩ := chart_layer chart hy
  rw [← eP, ← eQ] at up down ne ⊢
  have value := site_dist_sq P Q
  have above : dist (Geo.pos P) (Geo.pos Q) ^ 2 ≤ (143 / 100) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg up 2
  have below : (6 / 5 : ℝ) ^ 2 ≤ dist (Geo.pos P) (Geo.pos Q) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) down 2
  have small : (Geo.N (P - Q) : ℝ) < 19 := by linarith only [value, above]
  have small' : Geo.N (P - Q) < 19 := by exact_mod_cast small
  rcases site_values chart.adj hP hQ (fun h => ne (by rw [h])) (by omega) with h | h
  · rw [value, h] at below
    norm_num at below
  · rw [value, h]
    norm_num

/-- Points of a chart that correspond to contacts have squared distance near one. -/
theorem contact_square (pack : Packing (double Λ)) (chart : Geo.IsChart Λ i r ε σ g A f)
    (hε : ε ≤ 1 / 200) {x y : Point} (hx : x ∈ A) (hy : y ∈ A) (hyi : dist y i ≤ r)
    (one : dist (f x) (f y) = 1) :
    |‖x - y‖ ^ 2 - 1| ≤ 5 / 2 * min (excess Λ i r) (2 * ε) ∧
      |dist x y - 1| ≤ min (excess Λ i r) (2 * ε) := by
  have ne : x ≠ y := fun h => by
    rw [h, dist_self] at one
    exact zero_ne_one one
  have mx := (chart.dom hx).1
  have my := (chart.dom hy).1
  have close := abs_le.mp (chart_dist chart hx hy)
  rw [one] at close
  have low := packing_half pack mx my ne
  have total := contact_le_excess pack my mx hyi ne (by linarith only [close.2, hε])
  have least : dist x y - 1 ≤ min (excess Λ i r) (2 * ε) :=
    le_min total (by linarith only [close.2])
  have most : min (excess Λ i r) (2 * ε) ≤ 1 / 100 :=
    (min_le_right _ _).trans (by linarith only [hε])
  rw [← dist_eq_norm]
  generalize min (excess Λ i r) (2 * ε) = δ at *
  constructor
  · rw [abs_le]
    constructor <;> nlinarith only [low, least, most]
  · rw [abs_le]
    constructor <;> linarith only [low, least]

end Chart

/-- In an accurate patch the diagonal of a quarter has nearly its ideal length. -/
theorem patch_quarter {Λ : Set Point} (pack : Packing (double Λ)) {i : Point} {r ε : ℝ}
    (hr : 3 ≤ r) (hε : ε ≤ 1 / 200) (acc : accurate Λ i r ε) {a b v w : Point} (ha : a ∈ Λ)
    (hb : b ∈ Λ) (hv : v ∈ Λ) (hw : w ∈ Λ) (ai : dist a i ≤ Real.sqrt 2)
    (bi : dist b i ≤ Real.sqrt 2) (vi : dist v i ≤ Real.sqrt 2) (wi : dist w i ≤ Real.sqrt 2)
    (low : 251 / 200 ≤ dist a b) (high : dist a b ≤ Real.sqrt 2) (av : dist a v ≤ 251 / 200)
    (bv : dist b v ≤ 251 / 200) (aw : dist a w ≤ 251 / 200) (bw : dist b w ≤ 251 / 200)
    (vw : dist v w ≤ 251 / 200) (av' : a ≠ v) (bv' : b ≠ v) (aw' : a ≠ w) (bw' : b ≠ w)
    (vw' : v ≠ w) :
    |dist a b - Real.sqrt 2| ≤ 25 * min (excess Λ i r) (2 * ε) ∧
      |dist a v - 1| ≤ min (excess Λ i r) (2 * ε) ∧
      |dist b v - 1| ≤ min (excess Λ i r) (2 * ε) ∧
      |dist a w - 1| ≤ min (excess Λ i r) (2 * ε) ∧
      |dist b w - 1| ≤ min (excess Λ i r) (2 * ε) ∧
      |dist v w - 1| ≤ min (excess Λ i r) (2 * ε) := by
  obtain ⟨σ, g, A, f, chart⟩ := acc
  have root := sqrt_two_bounds
  have inside {x : Point} (h : dist x i ≤ Real.sqrt 2) : dist x i ≤ r := by
    linarith only [h, hr, root.2]
  have mem {x : Point} (hx : x ∈ Λ) (h : dist x i ≤ Real.sqrt 2) : x ∈ A :=
    chart.full ⟨hx, inside h⟩
  have aA := mem ha ai
  have bA := mem hb bi
  have vA := mem hv vi
  have wA := mem hw wi
  have ab₀ := chart_diagonal chart hε aA bA low high
  have av₀ := chart_contact chart hε aA vA av' av
  have bv₀ := chart_contact chart hε bA vA bv' bv
  have aw₀ := chart_contact chart hε aA wA aw' aw
  have bw₀ := chart_contact chart hε bA wA bw' bw
  have vw₀ := chart_contact chart hε vA wA vw' vw
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉⟩ :=
    octahedron_lengths ab₀ av₀ bv₀ aw₀ bw₀ vw₀
  have start : dist (f a) 0 ≤ 3 / 2 := by
    have := (abs_le.mp (chart_dist chart aA chart.root.1)).1
    rw [chart.root.2] at this
    linarith only [this, ai, root.2, hε]
  have complete {z : Point} (hz : z ∈ Geo.Bar σ) (h : dist (f a) z = 1) :
      ∃ x ∈ A, f x = z ∧ dist x i ≤ r := by
    have near : dist z 0 ≤ r := by
      have := dist_triangle_left z 0 (f a)
      linarith only [this, h, start, hr]
    obtain ⟨x, hx, rfl⟩ := chart.onto ⟨hz, near⟩
    refine ⟨x, hx, rfl, ?_⟩
    have d := (abs_le.mp (chart_dist chart aA hx)).2
    have := dist_triangle_left x i a
    linarith only [this, d, h, ai, root.2, hr, hε]
  obtain ⟨v', v'A, ev, v'i⟩ := complete (opposite_layer (chart_layer chart aA)
    (chart_layer chart bA) (chart_layer chart vA) ab₀ av₀ bv₀) l₁
  obtain ⟨w', w'A, ew, w'i⟩ := complete (opposite_layer (chart_layer chart aA)
    (chart_layer chart bA) (chart_layer chart wA) ab₀ aw₀ bw₀) l₃
  rw [← ev] at l₁ l₂ l₆ l₇ l₈
  rw [← ew] at l₃ l₄ l₅ l₇ l₉
  have long {x y : Point} (hx : x ∈ A) (hy : y ∈ A) (h : dist (f x) (f y) ^ 2 = 2) :
      3 / 2 ≤ ‖x - y‖ ^ 2 := by
    have value : dist (f x) (f y) = Real.sqrt 2 := by
      rw [← h, Real.sqrt_sq dist_nonneg]
    have d := (abs_le.mp (chart_dist chart hx hy)).1
    rw [value] at d
    rw [← dist_eq_norm]
    nlinarith only [d, root.1, hε]
  have contact {x y : Point} (hx : x ∈ A) (hy : y ∈ A) (hyi : dist y i ≤ r)
      (one : dist (f x) (f y) = 1) := contact_square pack chart hε hx hy hyi one
  have c₁ := contact aA vA (inside vi) av₀
  have c₂ := contact bA vA (inside vi) bv₀
  have c₃ := contact aA wA (inside wi) aw₀
  have c₄ := contact bA wA (inside wi) bw₀
  have c₅ := contact vA wA (inside wi) vw₀
  have δ₀ : 0 ≤ min (excess Λ i r) (2 * ε) := (abs_nonneg _).trans c₁.2
  have δ₁ : min (excess Λ i r) (2 * ε) ≤ 1 / 100 :=
    (min_le_right _ _).trans (by linarith only [hε])
  have main := diagonal_near (by positivity) (by linarith only [δ₁]) (long aA bA ab₀)
    (long vA v'A l₈) (long wA w'A l₉) c₁.1 (contact aA v'A v'i l₁).1 c₂.1
    (contact bA v'A v'i l₂).1 c₃.1 (contact aA w'A w'i l₃).1 c₄.1 (contact bA w'A w'i l₄).1 c₅.1
    (contact vA w'A w'i l₅).1 (contact v'A wA (inside wi) l₆).1 (contact v'A w'A w'i l₇).1
  refine ⟨?_, c₁.2, c₂.2, c₃.2, c₄.2, c₅.2⟩
  rw [← dist_eq_norm] at main
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  generalize min (excess Λ i r) (2 * ε) = δ at *
  rw [abs_le]
  constructor
  · nlinarith only [main, sq, high, low, root.1, δ₀]
  · linarith only [high, δ₀]

end Crystal.Volume
