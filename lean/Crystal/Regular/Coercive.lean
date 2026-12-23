-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ReferenceConstants
public import Crystal.Branch.ConvexTools

/-! Quadratic lower bound for the energy of a stretched contact. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Crystal.Regular
open Crystal.Branch

theorem deriv_Wpow {b s u t : ℝ} (ht : 0 < t) :
    deriv (Wpow b s u) t = -(b * s) * t ^ (-(b * s) - 1) + u * s * t ^ (-s - 1) := by
  have h1 := Real.hasDerivAt_rpow_const (x := t) (p := -(b * s)) (Or.inl ht.ne')
  have h2 := (Real.hasDerivAt_rpow_const (x := t) (p := -s) (Or.inl ht.ne')).const_mul u
  have h3 : deriv (Wpow b s u) t = _ := (h1.sub h2).deriv
  rw [h3]; ring

theorem deriv_Wg (s t : ℝ) : deriv (Wg s) t = -2 * s * t * Wg s t := by
  have h1 : HasDerivAt (fun x : ℝ => -s * (x ^ 2 - 1)) (-s * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).sub_const 1).const_mul (-s)
    simpa using this
  have h2 : deriv (Wg s) t = _ := h1.exp.deriv
  rw [h2]; unfold Wg; ring

/-- The energy of a stretched contact of a power interaction, split into two convex terms. -/
theorem power_identity {b s u ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : 0 < 1 + x) :
    Wpow b s u (ℓ + ℓ * x) - Wpow b s u ℓ - deriv (Wpow b s u) ℓ * (ℓ * x)
      = ℓ ^ (-(b * s)) * ((((1 + x) ^ (-s)) ^ b - 1 - b * ((1 + x) ^ (-s) - 1))
        + (b - u * ℓ ^ ((b - 1) * s)) * ((1 + x) ^ (-s) - 1 + s * x)) := by
  have h1 : ((1 + x) ^ (-s)) ^ b = (1 + x) ^ (-(b * s)) := by
    rw [← rpow_mul hx.le]; congr 1; ring
  have h2 : ℓ ^ (-(b * s) - 1) * ℓ = ℓ ^ (-(b * s)) := by
    rw [← rpow_add_one hℓ.ne']; congr 1; ring
  have h3 : ℓ ^ (-s - 1) * ℓ = ℓ ^ (-s) := by
    rw [← rpow_add_one hℓ.ne']; congr 1; ring
  have h4 : ℓ ^ (-(b * s)) * ℓ ^ ((b - 1) * s) = ℓ ^ (-s) := by
    rw [← rpow_add hℓ]; congr 1; ring
  rw [deriv_Wpow hℓ, h1, show ℓ + ℓ * x = ℓ * (1 + x) by ring]
  unfold Wpow
  rw [mul_rpow hℓ.le hx.le, mul_rpow hℓ.le hx.le]
  linear_combination (b * s * x) * h2 - (u * s * x) * h3
    + u * ((1 + x) ^ (-s) - 1 + s * x) * h4

/-- The quadratic lower bound for a power interaction, with explicit conditions on `s`, on the
reference length and on the displacement. -/
theorem coercive_pow {b K s u P ℓ d δ : ℝ} (hb : 1 < b) (hK : 0 < K) (hs : 1 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : 4 * δ ≤ 1) (hδ2 : 320 * K * δ ≤ 1) (hδ3 : 80 * K * δ ≤ b - 1)
    (hs1 : 160 * K ≤ s) (hs2 : 80 * K ≤ (b - 1) * s) (h1 : 3/4 ≤ ℓ) (h2 : ℓ ≤ 5/4)
    (h3 : 1/2 ≤ ℓ ^ (-(b * s))) (h4 : (b - u)/2 ≤ b - u * ℓ ^ ((b - 1) * s))
    (hP0 : 0 ≤ P) (h5 : P ≤ 5 * s * (b - u)) (h6 : 0 ≤ b - u) (hd : |d| ≤ δ) :
    K * (1 + P) * d ^ 2 ≤ Wpow b s u (ℓ + d) - Wpow b s u ℓ - deriv (Wpow b s u) ℓ * d := by
  have hℓ : 0 < ℓ := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨x, rfl⟩ : ∃ x, d = ℓ * x := ⟨d / ℓ, by field_simp⟩
  have hx : |x| ≤ 2 * δ := by
    rw [abs_mul, abs_of_pos hℓ] at hd
    nlinarith [abs_nonneg x]
  have hx0 := abs_nonneg x
  have hxs : |x| ^ 2 = x ^ 2 := sq_abs x
  have hx1 : |x| ≤ 1 / 2 := by linarith
  have hx2 : 0 < 1 + x := by linarith [(abs_le.1 hx1).1]
  obtain ⟨g1, g2, -⟩ := shell_lower hb hs hx1
  rw [power_identity hℓ hx2]
  set y := (1 + x) ^ (-s)
  have k1 : 4 * K * x ^ 2 ≤ y ^ b - 1 - b * (y - 1) := by
    refine le_trans ?_ g1
    rcases le_total ((s * x) ^ 2) 1 with h | h
    · rw [min_eq_left h]
      have e1 : 80 * K ≤ (b - 1) * s ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg x)]
    · rw [min_eq_right h]
      have e1 : x ^ 2 ≤ δ := by nlinarith
      nlinarith
  have k2 : 40 * K * s * x ^ 2 ≤ y - 1 + s * x := by
    refine le_trans ?_ g2
    have e0 : 160 * K * s * x ^ 2 ≤ min ((s * x) ^ 2) |s * x| := by
      refine le_min ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_right hs1 (mul_nonneg hs0.le (sq_nonneg x))]
      · rw [abs_mul, abs_of_pos hs0, ← hxs]
        have e1 : 160 * K * |x| ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right e1 (mul_nonneg hs0.le hx0)]
    linarith
  have k3 : 4 * K * P * x ^ 2 ≤ (b - u * ℓ ^ ((b - 1) * s)) * (y - 1 + s * x) := by
    have e1 : 0 ≤ 40 * K * s * x ^ 2 := by positivity
    calc 4 * K * P * x ^ 2 = 4 * K * x ^ 2 * P := by ring
      _ ≤ 4 * K * x ^ 2 * (5 * s * (b - u)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (b - u) / 2 * (40 * K * s * x ^ 2) := by ring
      _ ≤ _ := mul_le_mul h4 k2 e1 (by linarith)
  have k4 : 0 ≤ 4 * K * (1 + P) * x ^ 2 := by positivity
  calc K * (1 + P) * (ℓ * x) ^ 2 = K * (1 + P) * x ^ 2 * ℓ ^ 2 := by ring
    _ ≤ K * (1 + P) * x ^ 2 * 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = 1 / 2 * (4 * K * (1 + P) * x ^ 2) := by ring
    _ ≤ ℓ ^ (-(b * s)) * (4 * K * (1 + P) * x ^ 2) := mul_le_mul_of_nonneg_right h3 k4
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The quadratic lower bound for a Gaussian interaction, with explicit conditions. -/
theorem coercive_gauss {K s ℓ d δ : ℝ} (hK : 0 < K) (hs : 1 ≤ s) (hδ1 : 4 * δ ≤ 1)
    (hδ2 : 4 * (1 + 26 * K) * δ ≤ 1) (hs1 : 4 * (1 + 26 * K) ≤ s) (h1 : 3/4 ≤ ℓ)
    (h3 : 1/2 ≤ Wg s ℓ) (hd : |d| ≤ δ) :
    K * (1 + Pg s) * d ^ 2 ≤ Wg s (ℓ + d) - Wg s ℓ - deriv (Wg s) ℓ * d := by
  have hs0 : 0 < s := by linarith
  have hd0 := abs_nonneg d
  have hds : |d| ^ 2 = d ^ 2 := sq_abs d
  obtain ⟨h, hh⟩ : ∃ h, h = s * (2 * ℓ * d + d ^ 2) := ⟨_, rfl⟩
  have e1 : Wg s (ℓ + d) - Wg s ℓ - deriv (Wg s) ℓ * d
      = Wg s ℓ * (exp (-h) - 1 + h - s * d ^ 2) := by
    have e2 : Wg s (ℓ + d) = Wg s ℓ * exp (-h) := by
      unfold Wg; rw [← exp_add]; congr 1; rw [hh]; ring
    rw [deriv_Wg, e2, hh]; ring
  have e3 : s * |d| ≤ |h| := by
    rw [hh, show s * (2 * ℓ * d + d ^ 2) = s * d * (2 * ℓ + d) by ring, abs_mul, abs_mul,
      abs_of_pos hs0]
    refine le_mul_of_one_le_right (by positivity) ?_
    refine le_trans ?_ (le_abs_self _)
    linarith [(abs_le.1 hd).1]
  have e4 : 4 * (1 + 26 * K) * (s * d ^ 2) ≤ min (h ^ 2) |h| := by
    refine le_min ?_ ?_
    · have e5 : (s * |d|) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs h]; exact pow_le_pow_left₀ (by positivity) e3 2
      rw [mul_pow, hds] at e5
      nlinarith [mul_le_mul_of_nonneg_right hs1 (mul_nonneg hs0.le (sq_nonneg d))]
    · refine le_trans ?_ e3
      rw [← hds]
      have e5 : 4 * (1 + 26 * K) * |d| ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e5 (mul_nonneg hs0.le hd0)]
  have e6 := psi_lower h
  have e7 : 1 + Pg s ≤ 13 * s := by
    have r1 : √2 ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have r2 : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have r3 : (0:ℝ) < √2 := by positivity
    unfold Pg
    calc 1 + 4 * √2 * s * (1 + exp (-s)) ≤ 1 + 4 * 1.5 * s * (1 + 1) := by gcongr
      _ ≤ 13 * s := by linarith
  rw [e1]
  have e8 : 26 * K * (s * d ^ 2) ≤ exp (-h) - 1 + h - s * d ^ 2 := by linarith
  have e9 : 0 ≤ 26 * K * (s * d ^ 2) := by positivity
  calc K * (1 + Pg s) * d ^ 2 ≤ K * (13 * s) * d ^ 2 := by gcongr
    _ = 1 / 2 * (26 * K * (s * d ^ 2)) := by ring
    _ ≤ _ := mul_le_mul h3 e8 e9 (by linarith)

/-- The energy of a contact grows at least quadratically around every reference length close to
`1`, with an arbitrarily large constant once the interaction is steep. -/
theorem coercive {b K : ℝ} (hb : 1 < b) (hK : 0 < K) : ∃ δ > 0, ∀ C ≥ 0, ∃ s₀ > 0, ∀ s ≥ s₀,
    ∀ W A P, Adm b s W A P → ∀ ℓ d : ℝ, |ℓ - 1| ≤ C * A T0 / s → |d| ≤ δ →
    K * (1 + P) * d ^ 2 ≤ W (ℓ + d) - W ℓ - deriv W ℓ * d := by
  have hb1 : 0 < b - 1 := by linarith
  have hD : 0 < 4 + 320 * K := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (b - 1) / (4 + 320 * K) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := lt_min one_pos hb1; positivity
  have hδD : δ * (4 + 320 * K) = min 1 (b - 1) := by rw [hδ]; field_simp
  have hδa : δ * (4 + 320 * K) ≤ 1 := hδD.trans_le (min_le_left _ _)
  have hδb : δ * (4 + 320 * K) ≤ b - 1 := hδD.trans_le (min_le_right _ _)
  have hKδ : 0 < K * δ := by positivity
  refine ⟨δ, hδ0, fun C hC => ?_⟩
  obtain ⟨s₁, hs₁, H₁⟩ := ref_const hb hC
  obtain ⟨s₂, hs₂, H₂⟩ := ref_const_gauss hC
  refine ⟨max (max s₁ s₂) (max (4 + 320 * K) (max (80 * K / (b - 1)) (2 / (b - 1)))),
    lt_of_lt_of_le hD ((le_max_left _ _).trans (le_max_right _ _)),
    fun s hs W A P h ℓ d hℓ hd => ?_⟩
  obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ : (s₁ ≤ s ∧ s₂ ≤ s) ∧ 4 + 320 * K ≤ s ∧ 80 * K / (b - 1) ≤ s
      ∧ 2 / (b - 1) ≤ s := by simpa only [ge_iff_le, max_le_iff] using hs
  rw [div_le_iff₀ hb1] at t4 t5
  have hs1 : 1 ≤ s := by linarith
  cases h with
  | pow u h0 h1 =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H₁ s t1 u ⟨h0, h1⟩ ℓ hℓ
    have g7 : 0 ≤ b - u := le_trans (by positivity) g6
    exact coercive_pow hb hK hs1 hδ0 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) g1 g2 g3 g4 (pressure_bounds hb (by linarith) h1).1 g5 g7 hd
  | gauss =>
    obtain ⟨g1, g2, g3⟩ := H₂ s t2 ℓ hℓ
    exact coercive_gauss hK hs1 (by linarith) (by linarith) (by linarith) g1 g3 hd

end Crystal.Regular
