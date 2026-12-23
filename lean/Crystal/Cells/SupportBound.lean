-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.SiteDistances

/-! In every direction some contact of a close-packed site makes good progress. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos N Site Bar eps up dn Hex Cap Star)
open scoped InnerProductSpace

/-- Three numbers with sum zero and all below `m` have squares with sum below `6 m²`. -/
theorem sum_sq_lt_of_sum_zero {a b c m : ℝ} (h : a + b + c = 0) (ha : a < m) (hb : b < m)
    (hc : c < m) : a ^ 2 + b ^ 2 + c ^ 2 < 6 * m ^ 2 := by
  have h1 : 0 < (m - a) * (a + 2 * m) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (m - b) * (b + 2 * m) := mul_pos (by linarith) (by linarith)
  have h3 : 0 < (m - c) * (c + 2 * m) := mul_pos (by linarith) (by linarith)
  have h4 : m * (a + b + c) = 0 := by rw [h, mul_zero]
  nlinarith

/-- Three numbers in `(-m, m)`, one of them the difference of the others, have squares with sum
below `2 m²`. -/
theorem sum_sq_lt_of_sub {a b m : ℝ} (ha : |a| < m) (hb : |b| < m) (hc : |b - a| < m) :
    a ^ 2 + b ^ 2 + (b - a) ^ 2 < 2 * m ^ 2 := by
  rw [abs_lt] at ha hb hc
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨c1, c2⟩ := hc
  have hm : 0 < m := by linarith
  have ha2 : a ^ 2 < m ^ 2 := by nlinarith
  have hb2 : b ^ 2 < m ^ 2 := by nlinarith
  have hc2 : (b - a) ^ 2 < m ^ 2 := by nlinarith
  rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2
  · rcases le_total a b with h3 | h3
    · nlinarith [mul_nonneg h1 (sub_nonneg.mpr h3)]
    · nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3)]
  · nlinarith [mul_nonneg h1 (neg_nonneg.mpr h2)]
  · nlinarith [mul_nonneg h2 (neg_nonneg.mpr h1)]
  · rcases le_total a b with h3 | h3
    · nlinarith [mul_nonneg (neg_nonneg.mpr h2) (sub_nonneg.mpr h3)]
    · nlinarith [mul_nonneg (neg_nonneg.mpr h1) (sub_nonneg.mpr h3)]

/-- The bound by the hexagon and the bound by a triangle in a neighbouring layer cannot both
fail. -/
theorem support_steep {x t k M : ℝ} (hk : 0 ≤ k) (hkM : k < M)
    (hM : 2 * M ^ 2 = x ^ 2 + 3 * t ^ 2 + 3 / 2 * k ^ 2)
    (hflat : 3 / 2 * (x ^ 2 + 3 * t ^ 2) < 2 * M ^ 2)
    (hcap : x ^ 2 + 3 * t ^ 2 < 12 * (M - k) ^ 2) : False := by
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ 3 * u ^ 2 = x ^ 2 + 3 * t ^ 2 :=
    ⟨√((x ^ 2 + 3 * t ^ 2) / 3), Real.sqrt_nonneg _, by
      rw [Real.sq_sqrt (by positivity)]; ring⟩
  rw [← hu] at hM hflat hcap
  have h4 : u < 2 * (M - k) := by
    by_contra! h
    have h1 : (2 * (M - k)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    linarith
  have h5 : (k + u / 2) ^ 2 < M ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h6 : u ≤ k := by
    by_contra! h
    have h1 : k ^ 2 < u ^ 2 := pow_lt_pow_left₀ h hk two_ne_zero
    linarith
  linarith [mul_nonneg hu0 (sub_nonneg.mpr h6), mul_nonneg hk (sub_nonneg.mpr h6)]

/-- The support bound in reduced coordinates. -/
theorem support_real {s s' x t k M : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hM : 2 * M ^ 2 = x ^ 2 + 3 * t ^ 2 + 3 / 2 * k ^ 2)
    (h1 : |x| < M) (h2 : |(x + 3 * t) / 2| < M) (h3 : |(x + 3 * t) / 2 - x| < M)
    (u1 : s * ((x + t) / 2) + k < M) (u2 : s * (-t) + k < M) (u3 : s * ((t - x) / 2) + k < M)
    (l1 : s' * ((x + t) / 2) - k < M) (l2 : s' * (-t) - k < M) (l3 : s' * ((t - x) / 2) - k < M) :
    False := by
  have hM0 : 0 < M := (abs_nonneg _).trans_lt h1
  have hex := sum_sq_lt_of_sub h1 h2 h3
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2' : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
  have hup := sum_sq_lt_of_sum_zero (a := s * ((x + t) / 2)) (b := s * (-t))
    (c := s * ((t - x) / 2)) (m := M - k) (by ring) (by linarith) (by linarith) (by linarith)
  have hlo := sum_sq_lt_of_sum_zero (a := s' * ((x + t) / 2)) (b := s' * (-t))
    (c := s' * ((t - x) / 2)) (m := M + k) (by ring) (by linarith) (by linarith) (by linarith)
  have hup' : x ^ 2 + 3 * t ^ 2 < 12 * (M - k) ^ 2 := by
    simp only [mul_pow, hs2, one_mul] at hup
    linarith
  have hlo' : x ^ 2 + 3 * t ^ 2 < 12 * (M + k) ^ 2 := by
    simp only [mul_pow, hs2', one_mul] at hlo
    linarith
  have hflat : 3 / 2 * (x ^ 2 + 3 * t ^ 2) < 2 * M ^ 2 := by linarith
  rcases le_total 0 k with h | h
  · exact support_steep h (by linarith) hM hflat hup'
  · exact support_steep (k := -k) (by linarith) (by linarith) (by rw [hM]; ring) hflat
      (by rwa [sub_neg_eq_add])

/-- Inner products with site vectors in reduced coordinates. -/
theorem inner_pos (P : Z3) (n : E3) : ⟪pos P, n⟫_ℝ
    = (P.1 + P.2.1 / 2) / 3 * n 0 + P.2.1 / 2 * (n 1 / √3) + P.2.2 * (√(2 / 3) * n 2) := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := by positivity
  have h4 : n 1 = √3 * (n 1 / √3) := by field_simp
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [pos, dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial]
  change n 0 * ((P.1 + P.2.1 / 2 : ℝ) / 3) + n 1 * (√3 / 6 * P.2.1) + n 2 * (√(2 / 3) * P.2.2) = _
  nth_rewrite 1 [h4]
  linear_combination (n 1 / √3) * P.2.1 / 6 * h3

/-- Every direction makes an angle of at most 45 degrees with one of the twelve contact vectors
of a close-packed site. -/
theorem support_bound {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (n : E3) :
    ∃ v ∈ pos '' (Star s s' : Set Z3), ‖n‖ / √2 ≤ ⟪v, n⟫_ℝ := by
  by_contra! h
  have hlt : ∀ P ∈ Star s s', ⟪pos P, n⟫_ℝ < ‖n‖ / √2 := fun P hP => h _ ⟨P, hP, rfl⟩
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h23 : (√(2 / 3) : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hnorm : 2 * (‖n‖ / √2) ^ 2
      = n 0 ^ 2 + 3 * (n 1 / √3) ^ 2 + 3 / 2 * (√(2 / 3) * n 2) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, h2, h3, h23, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have m1 := hlt (3, 0, 0) (by simp [Crystal.Geo.Star, Hex])
  have m2 := hlt (-3, 0, 0) (by simp [Crystal.Geo.Star, Hex])
  have m3 := hlt (0, 3, 0) (by simp [Crystal.Geo.Star, Hex])
  have m4 := hlt (0, -3, 0) (by simp [Crystal.Geo.Star, Hex])
  have m5 := hlt (3, -3, 0) (by simp [Crystal.Geo.Star, Hex])
  have m6 := hlt (-3, 3, 0) (by simp [Crystal.Geo.Star, Hex])
  have u1 := hlt (s, s, 1) (by simp [Crystal.Geo.Star, Cap])
  have u2 := hlt (s, -2 * s, 1) (by simp [Crystal.Geo.Star, Cap])
  have u3 := hlt (-2 * s, s, 1) (by simp [Crystal.Geo.Star, Cap])
  have l1 := hlt (s', s', -1) (by simp [Crystal.Geo.Star, Cap])
  have l2 := hlt (s', -2 * s', -1) (by simp [Crystal.Geo.Star, Cap])
  have l3 := hlt (-2 * s', s', -1) (by simp [Crystal.Geo.Star, Cap])
  rw [inner_pos] at m1 m2 m3 m4 m5 m6 u1 u2 u3 l1 l2 l3
  push_cast at m1 m2 m3 m4 m5 m6 u1 u2 u3 l1 l2 l3
  refine support_real (s := (s : ℝ)) (s' := (s' : ℝ)) (x := n 0) (t := n 1 / √3)
    (k := √(2 / 3) * n 2) (M := ‖n‖ / √2) ?_ ?_ hnorm (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨?_, ?_⟩)
    (abs_lt.mpr ⟨?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hs with rfl | rfl <;> simp
  · rcases hs' with rfl | rfl <;> simp
  all_goals linarith

/-- From every site of a close-packed layer sequence, some contact makes progress at least
`|n| / √2` in the direction `n`. -/
theorem exists_contact_toward {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3}
    (hx : x ∈ Bar σ) (n : E3) :
    ∃ y ∈ Bar σ, dist y x = 1 ∧ ‖n‖ / √2 ≤ ⟪y - x, n⟫_ℝ := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨_, ⟨D, hD, rfl⟩, h⟩ := support_bound (up_cases σ P) (dn_cases σ P) n
  obtain ⟨h1, h2⟩ := (contact_iff_star hσ hP).mpr hD
  refine ⟨pos (P + D), ⟨_, h1, rfl⟩, ?_, ?_⟩
  · rw [dist_pos_eq_one_iff, add_sub_cancel_left, h2]
  · rwa [← pos_sub, add_sub_cancel_left]

end Crystal.Cells
