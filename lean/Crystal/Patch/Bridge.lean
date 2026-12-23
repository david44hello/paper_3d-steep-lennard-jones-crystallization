-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.BridgeCounts
public import Crystal.Patch.BridgeRelax
public import Crystal.Proofs.Reduction
import Mathlib.Tactic

/-!
# The regular part of a cut

The lower bound for the residuals and the passage from residuals to energies give Proposition 4.1
for the regular part of a cut.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Filter Topology Crystal.Branch Crystal.Regular Crystal.Tail Crystal.Defect

/-- Proposition 4.1 for the ordinary Voronoi volumes, before the wall term is compared with the
bulk gap. The second alternative is the case away from the transition. The box and the tolerance
can be taken as small as prescribed. -/
theorem regular_patch {b box₀ ε₀ : ℝ} (hb : 1 < b) (hbox₀ : 0 < box₀) (hε₀ : 0 < ε₀) :
    ∃ L collar ε box δ₁ B : ℝ, L = 4 ∧ 10 ≤ collar ∧ 4 ≤ L ∧ L + 5 ≤ collar ∧ 0 < ε ∧
      ε ≤ 1 / 100 ∧ 0 < box ∧ box < 1 ∧ ε ≤ ε₀ ∧ box ≤ box₀ ∧ 0 < δ₁ ∧ 0 < B ∧
      ∀ C : Charts, C.valid → C.L = L → C.collar = collar → C.ε = ε →
        C.box = box → C.δ ≤ δ₁ → ∀ c : ℝ, 0 < c →
          ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed → A.relaxed C.box →
            ∃ loss : ℝ, 0 ≤ loss ∧
              (A.W (Real.sqrt 6) / 6 + loss ≤ -A.J / 12 ∨
                24 * (A.W (Real.sqrt 6) / 6 + loss + A.J / 12) ≤ |A.gF - A.gH|) ∧
              ∀ (X : Periodic) (K : Cut), K.valid C X → Collared K C →
                K.regular.card * A.best + K.gaps A + (1 + A.P) * K.Q C A -
                    (A.W (Real.sqrt 6) / 6 + loss) * K.M - A.P * B * K.boundary C - c * K.bad ≤
                  K.regularEnergy A + A.P * K.regularVolume := by
  obtain ⟨c₁, hc₁, hc₁', C₀, -, relax⟩ := relaxed_crystals hb
  obtain ⟨r₁, hr₁, ε₁, hε₁, C₁, hC₁, residual⟩ :=
    residual_bound hb C₀ (L₀ := 4) (by norm_num)
  obtain ⟨r₂, hr₂, ε₂, hε₂, C₂, hC₂, identity⟩ := energy_identity hb
  refine ⟨4, max (max r₁ r₂) 10, min (min ε₁ ε₂) (min ε₀ (1/100)), min box₀ c₁, 1, C₁ + C₂, rfl,
    le_max_right _ _, le_rfl,
    le_trans (by norm_num) (le_max_right _ _), lt_min (lt_min hε₁ hε₂) (lt_min hε₀ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), lt_min hbox₀ hc₁,
    (min_le_right _ _).trans_lt (hc₁'.trans_lt (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _), min_le_left _ _, one_pos, add_pos hC₁ hC₂, ?_⟩
  intro C tol eL ecollar eε ebox _ c hc
  obtain ⟨s₀, -, relax⟩ := relax (min box₀ c₁) (lt_min hbox₀ hc₁) (min_le_right _ _)
  obtain ⟨s₁, -, residual⟩ := residual (c/2) (half_pos hc)
  obtain ⟨s₂, -, identity⟩ := identity (c/2) (half_pos hc)
  filter_upwards [eventually_ge_atTop s₀, eventually_ge_atTop s₁, eventually_ge_atTop s₂] with
    s hs₀ hs₁ hs₂ A eb es ha hr
  rw [ebox] at hr
  have adm : Adm b s A.W (modelEnvelope A) A.P := by
    have := adm_of_allowed ha
    rwa [eb, es] at this
  obtain ⟨relF, relH, eF, eH⟩ := relax s hs₀ A eb es ha hr
  obtain ⟨loss, nonneg, wall, bound⟩ :=
    residual s hs₁ A.W (modelEnvelope A) A.P adm A.zF (A.z₁, A.z₂) relF relH
  rw [envelope_six, eF, eH] at wall
  refine ⟨loss, nonneg, wall, fun X K valid collared => ?_⟩
  have m : Matched C X K :=
    ⟨tol, valid, collared, eL, by rw [ecollar]; exact le_max_right _ _⟩
  have h1 := bound _ _ _ _ (m.cfg (r := r₁) (ε := ε₁) (by linarith)
    (by rw [ecollar]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [eε]; exact (min_le_left _ _).trans (min_le_left _ _)))
  have h2 := identity s hs₂ A.W (modelEnvelope A) A.P adm _ _ _ _ (m.cfg (r := r₂) (ε := ε₂)
    (by linarith) (by rw [ecollar]; exact (le_max_right _ _).trans (le_max_left _ _))
    (by rw [eε]; exact (min_le_left _ _).trans (min_le_right _ _)))
  rw [Finset.sum_sub_distrib, m.gType_sum A eF eH, m.strain_eq, m.wall_eq] at h1
  rw [Finset.sum_add_distrib, m.boundary_eq, Matched.energy_sum] at h2
  have hP : 0 ≤ A.P := Reduction.monotonePressure ha
  have h3 : C₁*A.P*Qext K.Z.sites K.G K.Z.reps ≤ C₁*A.P*K.boundary C :=
    mul_le_mul_of_nonneg_left m.mixed_le (mul_nonneg hC₁.le hP)
  have h4 : ((K.Z.reps.filter (· ∉ K.G)).card : ℝ) = K.bad := rfl
  rw [h4] at h1 h2
  linarith

end Crystal.Patch
