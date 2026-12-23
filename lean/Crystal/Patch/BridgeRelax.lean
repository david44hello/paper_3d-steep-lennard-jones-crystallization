-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.BoxMinimizers
public import Crystal.Tail.Defs
import Mathlib.Tactic

/-!
# The relaxed crystals of a model

The spacings of a relaxed model minimize the two crystal enthalpies in a small box, so they are the
stationary points close to the unit crystal.
-/

@[expose] public section
noncomputable section
open Real Metric Set
namespace Crystal.Patch
open Crystal.Branch Crystal.Tail

/-- The envelope at the shell at `√6`. -/
theorem envelope_six (A : Model) : modelEnvelope A √6 = A.J := by
  unfold modelEnvelope Model.J
  cases A.gaussian <;> rfl

theorem dist_diag (x : ℝ) : ‖((x,x) : ℝ × ℝ) - (1,1)‖ = ‖x-1‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_mk, max_self]

/-- For a small box and large `s`, the spacings of a relaxed model are the two relaxed crystals. The
constant depends on `b` only. -/
theorem relaxed_crystals {b : ℝ} (hb : 1 < b) : ∃ c₁ > 0, c₁ ≤ 1/2 ∧ ∃ C₀ > 0, ∀ c, 0 < c → c ≤ c₁ →
    ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ A : Model, A.b = b → A.s = s → A.allowed → A.relaxed c →
      Relx s A.W (modelEnvelope A) A.P C₀ .F (A.zF,A.zF) ∧
      Relx s A.W (modelEnvelope A) A.P C₀ .H (A.z₁,A.z₂) ∧
      H2 .F A.W A.P (A.zF,A.zF) = A.gF ∧ H2 .H A.W A.P (A.z₁,A.z₂) = A.gH := by
  obtain ⟨c₁, hc₁, C, hC, hmain⟩ := box_minimizer hb
  have hcb : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb
    positivity
  refine ⟨min c₁ (min (cb b/2) (1/2)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), C, hC, fun c hc hc' => ?_⟩
  have hc1 : c ≤ cb b/2 := hc'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc2 : c ≤ 1/2 := hc'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s₀, h5, hs₀⟩ := hmain c hc (hc'.trans (min_le_left _ _))
  refine ⟨s₀, h5, fun s hs A eb es ha hr => ?_⟩
  have adm : Adm b s A.W (modelEnvelope A) A.P := by
    have := adm_of_allowed ha
    rwa [eb, es] at this
  obtain ⟨⟨z, hz, g1, g2⟩, zF, hzF, g3⟩ := hs₀ s hs A.W _ A.P adm
  have hs5 : 5 ≤ s := h5.trans hs
  have hs0 : 0 < s := by linarith
  have hk : 0 < kap b*s^2 := by
    have := kap_pos hb
    positivity
  have hcs : 0 ≤ c/s := by positivity
  have hr' : c/s ≤ 1/10 := by
    rw [div_le_iff₀ hs0]
    linarith
  have evF (x : ℝ) (hx : |x-1| ≤ c/s) : A.HF x = H2 .F A.W A.P (x,x) := by
    have := (abs_le.1 (hx.trans hr')).1
    exact (H2_eq_HF A (by linarith)).symm
  have evH (x y : ℝ) (hx : |x-1| ≤ c/s) (hy : |y-1| ≤ c/s) :
      A.HH x y = H2 .H A.W A.P (x,y) := by
    have h1 := abs_le.1 (hx.trans hr')
    have h2 := abs_le.1 (hy.trans hr')
    refine (H2_eq_HH A (z := (x,y)) (by simp only; linarith [h1.1]) ?_).symm
    simp only
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have memF (x : ℝ) : x ∈ closedBall (1:ℝ) (c/s) ↔ |x-1| ≤ c/s := by
    rw [mem_closedBall, dist_eq_norm, norm_eq_abs]
  have memH (x y : ℝ) :
      ((x,y) : ℝ × ℝ) ∈ closedBall ((1,1) : ℝ × ℝ) (c/s) ↔ |x-1| ≤ c/s ∧ |y-1| ≤ c/s := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, norm_eq_abs,
      norm_eq_abs]
  have aF : |zF-1| ≤ c/s := (memF zF).1 (ball_subset_closedBall hzF.1)
  have aH : |z.1-1| ≤ c/s ∧ |z.2-1| ≤ c/s := (memH z.1 z.2).1 (ball_subset_closedBall hz.1)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr
  rw [es] at r1 r2 r3 r4 r5
  have uF : A.zF = zF := by
    refine hzF.unique hk ((memF _).2 r1) ?_
    have := r4 zF aF
    rwa [Model.gF, evF _ r1, evF _ aF] at this
  have uH : (A.z₁, A.z₂) = z := by
    refine hz.unique hk ((memH _ _).2 ⟨r2, r3⟩) ?_
    have := r5 z.1 z.2 aH.1 aH.2
    rwa [Model.gH, evH _ _ r2 r3, evH _ _ aH.1 aH.2] at this
  have hsub := closedBall_subset_box hb hs0 hc1
  refine ⟨?_, ?_, (evF _ r1).symm, (evH _ _ r2 r3).symm⟩
  · rw [uF]
    refine ⟨?_, fun _ => rfl, ?_, fun h => (by cases h), fun _ => ?_⟩
    · rw [dist_diag]
      exact hzF.2.1
    · have h1 := hzF.le_center hcs hk.le
      have h2 := hzF.2.2.1
      rw [abs_le]
      constructor <;> linarith
    · have h1 := (diag_deriv hb hs5 adm .F (hsub (diag_mem (ball_subset_closedBall hzF.1)))).1
      rwa [g3] at h1
  · rw [uH]
    refine ⟨hz.2.1, fun h => (by cases h), ?_, fun _ => ?_, fun h => (by cases h)⟩
    · have h1 := hz.le_center hcs hk.le
      have h2 := hz.2.2.1
      rw [abs_le]
      constructor <;> linarith
    · have h1 := (H2_C2 hb hs5 adm (hsub (ball_subset_closedBall hz.1)) .H).1
      have h2 : lin (0:ℝ) 0 = 0 := by
        ext <;> simp [lin]
      rwa [g1, g2, h2] at h1

end Crystal.Patch
