-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.SplitBalance

/-! The difference of the two minimal enthalpies is the interaction at the one length that occurs in
HCP and not in FCC, up to exponentially smaller terms. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

variable {b c C₁ m s u : ℝ} {zF : ℝ → ℝ} {zH : ℝ → R2}

theorem TT_sq_half (σ : ℝ) : (8/3:ℝ)^(-σ/2) = TT^(-σ) := by rw [TT_rpow]

theorem sqrt3_half (σ : ℝ) : (3:ℝ)^(-σ/2) = √3^(-σ) := by rw [sqrt_rpow (by norm_num)]

/-- At the unit crystals the site sums differ by the extra HCP shell and the tails. -/
theorem S_diff_one {σ : ℝ} (hσ : 3 < σ) :
    SF σ 1 - SH σ 1 = -TT^(-σ) + tailF σ 1 - tailH σ 1 := by
  rw [SF_split hσ one_pos, SH_split hσ one_mem_Adm]
  simp only [Prod.fst_one, Prod.snd_one, one_pow, mul_one, Real.one_rpow]
  rw [show (4 - 4/3:ℝ) = 8/3 by norm_num, TT_sq_half, show (1+1:ℝ) = 2 by norm_num]
  ring

/-- The difference of the enthalpies of the two unit crystals. -/
theorem H_diff_one (hb : 1 < b) (hs : 3 < s) (u : ℝ) :
    HF b s u 1 - HH b s u 1 + (TT^(-(b*s)) - u*TT^(-s)) =
      (tailF (b*s) 1 - tailH (b*s) 1) - u*(tailF s 1 - tailH s 1) := by
  have h1 := S_diff_one (σ := b*s) (by nlinarith)
  have h2 := S_diff_one hs
  rw [HF, HH, volF_one, volH_one]
  linear_combination h1 - u*h2

/-- The value of a branch lies below the value of the unit crystal by at most `C₁ B²`. -/
theorem Good.saving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {one : E}
    {H : ℝ → E → ℝ} {zq : ℝ → E} (h : Good b c C₁ m s one H zq) (hc : 0 ≤ c/s)
    (hu : u ∈ Icc 0 (umax b s)) :
    0 ≤ H u one - H u (zq u) ∧ H u one - H u (zq u) ≤ C₁*BB b s u^2 :=
  ⟨sub_nonneg.2 (isMinOn_iff.1 (h.min u hu) one (mem_closedBall_self hc)), h.gain u hu⟩

/-- The gap of the two branches is minus the interaction at the length `TT`, up to the envelope at
`√3` and the square of the envelope at `TT`. -/
theorem gap (hb : 1 < b) (hc : 0 < c) (hin : IN2 b c) (C₁ m : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    ∀ u ∈ Icc 0 (umax b s),
    |HF b s u (zF u) - HH b s u (zH u) + (TT^(-(b*s)) - u*TT^(-s))|
      ≤ C*(√3^(-(b*s)) + u*√3^(-s) + BB b s u^2) := by
  obtain ⟨_, C₂, s₂, hT⟩ := hin
  refine ⟨2*|C₂| + |C₁| + 1, max s₂ 4, by positivity, fun s hs zF zH hF hH u hu => ?_⟩
  have hs2 : s₂ ≤ s := (le_max_left _ _).trans hs
  have hs4 : 4 ≤ s := (le_max_right _ _).trans hs
  have hcs : 0 ≤ c/s := div_nonneg hc.le (by linarith)
  have t : ∀ σ : ℝ, σ = s ∨ σ = b*s →
      |tailF σ 1| ≤ |C₂| *√3^(-σ) ∧ |tailH σ 1| ≤ |C₂| *√3^(-σ) := fun σ hσ => by
    have h1 := ((hT s hs2 σ hσ).1 1 (mem_closedBall_self hcs)).2.1
    have h2 := ((hT s hs2 σ hσ).2 1 (mem_closedBall_self hcs)).2.1
    have h3 : C₂*(3:ℝ)^(-σ/2) ≤ |C₂| *√3^(-σ) := by
      rw [sqrt3_half]; gcongr; exact le_abs_self _
    exact ⟨h1.trans h3, h2.trans h3⟩
  obtain ⟨a1, a2⟩ := t s (Or.inl rfl)
  obtain ⟨a3, a4⟩ := t (b*s) (Or.inr rfl)
  have h1 := H_diff_one hb (by linarith : 3 < s) u
  obtain ⟨f1, f2⟩ := hF.saving hcs hu
  obtain ⟨g1, g2⟩ := hH.saving hcs hu
  have hB : C₁*BB b s u^2 ≤ |C₁| *BB b s u^2 := by gcongr; exact le_abs_self _
  have p1 : 0 ≤ √3^(-(b*s)) := by positivity
  have p2 : 0 ≤ u*√3^(-s) := mul_nonneg hu.1 (by positivity)
  have p3 : 0 ≤ BB b s u^2 := sq_nonneg _
  have e1 : |tailF (b*s) 1 - tailH (b*s) 1 - u*(tailF s 1 - tailH s 1)| ≤
      2*|C₂| *(√3^(-(b*s)) + u*√3^(-s)) := by
    have k1 := (abs_sub (tailF (b*s) 1) (tailH (b*s) 1)).trans (add_le_add a3 a4)
    have k2 := (abs_sub (tailF s 1) (tailH s 1)).trans (add_le_add a1 a2)
    have k3 := mul_le_mul_of_nonneg_left k2 hu.1
    calc _ ≤ |tailF (b*s) 1 - tailH (b*s) 1| + |u*(tailF s 1 - tailH s 1)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hu.1]; linarith
  have e2 : |(HH b s u 1 - HH b s u (zH u)) - (HF b s u 1 - HF b s u (zF u))| ≤
      |C₁| *BB b s u^2 := by
    rw [abs_le]; constructor <;> linarith
  have e3 : HF b s u (zF u) - HH b s u (zH u) + (TT^(-(b*s)) - u*TT^(-s)) =
      (tailF (b*s) 1 - tailH (b*s) 1 - u*(tailF s 1 - tailH s 1)) +
        ((HH b s u 1 - HH b s u (zH u)) - (HF b s u 1 - HF b s u (zF u))) := by
    rw [← h1]; ring
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
  nlinarith [abs_nonneg C₁, abs_nonneg C₂, mul_nonneg (abs_nonneg C₁) (add_nonneg p1 p2),
    mul_nonneg (abs_nonneg C₂) p3]

theorem lam_mul (b s : ℝ) : TT^(-s)*lam b s = TT^(-(b*s)) := by
  rw [lam, ← Real.rpow_add TT_pos]; congr 1; ring

theorem lam_pos (b s : ℝ) : 0 < lam b s := Real.rpow_pos_of_pos TT_pos _

theorem BB_eq_lam (b s u : ℝ) : BB b s u = TT^(-s)*(u + lam b s) := by
  rw [BB, mul_add, lam_mul]; ring

/-- The gap of the two branches is `TT^(-s) (u - λ)`, with an exponentially small relative
error. -/
theorem gap_linear (hb : 1 < b) (hc : 0 < c) (hin : IN2 b c) (C₁ m : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    ∀ u ∈ Icc 0 (umax b s),
    |HF b s u (zF u) - HH b s u (zH u) - TT^(-s)*(u - lam b s)|
      ≤ C*th^s*TT^(-s)*(u + lam b s) := by
  obtain ⟨C, s₀, hC, h⟩ := gap hb hc hin C₁ m
  refine ⟨C*(2+b), max s₀ 1, by positivity, fun s hs zF zH hF hH u hu => ?_⟩
  have hs0 : s₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  have h1 := h s hs0 zF zH hF hH u hu
  have h2 := envelope_ratio (u := u) hb (by linarith : 0 ≤ s)
  have h3 := BB_sq_le hb (by linarith : 0 ≤ s) hu.1 (hu.2.trans (umax_lt hb (by linarith)).le)
  have e : TT^(-s)*(u - lam b s) = -(TT^(-(b*s)) - u*TT^(-s)) := by
    rw [mul_sub, lam_mul]; ring
  rw [e, sub_neg_eq_add]
  refine h1.trans ?_
  calc C*(√3^(-(b*s)) + u*√3^(-s) + BB b s u^2)
      ≤ C*(th^s*BB b s u + (1+b)*th^s*BB b s u) := by gcongr
    _ = C*(2+b)*th^s*BB b s u := by ring
    _ = _ := by rw [BB_eq_lam]; ring

end Crystal.Pure
