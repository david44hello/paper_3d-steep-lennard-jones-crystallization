-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.ResidualGap
public import Crystal.Regular.OffBand
public import Crystal.Branch.UnitCondition

/-! The loss per wall contact is paid by the interaction at `√6` inside the critical band and by the
gap of the two relaxed crystals outside of it. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

theorem pressure_nonneg {b s P : ℝ} {W A : ℝ → ℝ} (hs : 0 < s) (h : Adm b s W A P) : 0 ≤ P := by
  cases h with
  | pow u h0 h1 => exact (Ppow_nonneg_iff hs).2 h1
  | gauss => unfold Pg; positivity

theorem sig_nonneg (A : ℝ → ℝ) (s : ℝ) : 0 ≤ sig A s := by unfold sig; positivity

/-- Outside the band the loss is at most the gap of the two relaxed crystals. -/
theorem loss_outside {C J B w Δ σ δ : ℝ} (hC : 0 < C) (hδ : δ ≤ 1/24) (hJ : 0 ≤ J)
    (hw : |w| ≤ J) (h1 : J ≤ 1/(4*(24*C+7))*B) (h2 : σ ≤ 1/(4*(24*C+7))*B) (h3 : B/4 ≤ |Δ|) :
    24*(w/6 + (C*σ + δ*J) + J/12) ≤ |Δ| := by
  have e1 : δ*J ≤ 1/24*J := mul_le_mul_of_nonneg_right hδ hJ
  have e2 : C*σ ≤ C*(1/(4*(24*C+7))*B) := mul_le_mul_of_nonneg_left h2 hC.le
  have e3 : 7*(1/(4*(24*C+7))*B) + 24*(C*(1/(4*(24*C+7))*B)) = B/4 := by
    field_simp
    ring
  linarith [(abs_le.1 hw).2]

/-- Inside the band the interaction at `√6` is attractive and exceeds the loss. -/
theorem loss_inside {C J w σ δ : ℝ} (hC : 0 < C) (hδ : δ ≤ 1/24) (hJ : 0 ≤ J)
    (h1 : |w + J| ≤ 1/(24*(C+1))*J) (h2 : σ ≤ 1/(24*(C+1))*J) :
    w/6 + (C*σ + δ*J) ≤ -J/12 := by
  have e1 : δ*J ≤ 1/24*J := mul_le_mul_of_nonneg_right hδ hJ
  have e2 : C*σ ≤ C*(1/(24*(C+1))*J) := mul_le_mul_of_nonneg_left h2 hC.le
  have e3 : 1/(24*(C+1))*J + C*(1/(24*(C+1))*J) = J/24 := by
    field_simp
    ring
  have e4 : 0 ≤ 1/(24*(C+1))*J := by positivity
  linarith [(abs_le.1 h1).2]

/-- For steep interactions the loss `C σ + δ J` per wall contact is paid by `-W(√6)/6` or by the gap
of the two relaxed crystals, with `J/12` to spare. -/
theorem loss_paid {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) →
      Relx s W A P C₀ .H zH → ∀ δ ≤ 1/24,
        W √6/6 + (C*sig A s + δ*A √6) ≤ -A √6/12 ∨
          24*(W √6/6 + (C*sig A s + δ*A √6) + A √6/12)
            ≤ |H2 .F W P (zF,zF) - H2 .H W P zH| := by
  have m1 : ((1:ℝ)/16) ∈ Icc (0:ℝ) (1/16) := ⟨by norm_num, le_rfl⟩
  obtain ⟨C₁, -, s₁, p₁, H₁⟩ := relaxed_gap hb C₀
  obtain ⟨s₂, p₂, H₂⟩ := off_band_gap hb C₁
  obtain ⟨s₃, p₃, H₃⟩ := off_band_small hb 2 (show 0 < 1/(4*(24*C+7)) by positivity)
  obtain ⟨s₄, p₄, H₄⟩ := band_small hb 2 (show 0 < 1/(24*(C+1)) by positivity)
  refine ⟨max (max s₁ s₂) (max s₃ s₄), by positivity, fun s hs W A P h zF zH hF hH δ hδ => ?_⟩
  have k1 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have k2 : s₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have k3 : s₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have k4 : s₄ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have gap := H₁ s k1 W A P h zF zH hF hH
  have hJ : 0 < A √6 := Crystal.Branch.env_pos h (by positivity)
  have hw : |W √6| ≤ A √6 := Regular.abs_le_env h (by positivity)
  obtain ⟨o1, o2⟩ := H₃ s k3 (1/16) m1 W A P h
  have out : A T0/4 ≤ |H2 .F W P (zF,zF) - H2 .H W P zH| →
      24*(W √6/6 + (C*sig A s + δ*A √6) + A √6/12) ≤ |H2 .F W P (zF,zF) - H2 .H W P zH| :=
    fun h3 => loss_outside hC hδ hJ.le hw o1 (by unfold sig; exact o2) h3
  cases h with
  | gauss => exact Or.inr (out ((H₂ s k2).2 _ gap))
  | pow u h0 h1 =>
    by_cases hu : u ≤ T0 ^ (-((b - 1) * s)) / 2 ∨ 2 * T0 ^ (-((b - 1) * s)) ≤ u
    · exact Or.inr (out ((H₂ s k2).1 u _ h0 h1 hu gap))
    · push Not at hu
      obtain ⟨i1, i2⟩ := H₄ s k4 (1/16) m1 u hu.1.le hu.2.le
      exact Or.inl (loss_inside hC hδ hJ.le i1 (by unfold sig; exact i2))

end Crystal.Patch
