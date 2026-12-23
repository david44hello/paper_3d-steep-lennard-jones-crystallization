-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.GapDerivative

/-! The two branches cross exactly once. FCC is lower for small `u`, that is at high pressure, and
HCP is lower for large `u`, that is at low pressure. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

variable {b c C₁ m : ℝ}

/-- There is exactly one crossing of the two branches. It lies at `λ` up to an exponentially small
relative error, and FCC is the lower branch exactly before it. -/
theorem crossing (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (hin : IN2 b c)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀,
    ∀ zF zH, Good b c C₁ m s 1 (HF b s) zF → Good b c C₁ m s 1 (HH b s) zH →
    ∃ us ∈ Ioo 0 (umax b s), |us/lam b s - 1| ≤ C*th^s ∧
      ∀ u ∈ Icc 0 (umax b s), (HF b s u (zF u) < HH b s u (zH u) ↔ u < us) ∧
        (HF b s u (zF u) = HH b s u (zH u) ↔ u = us) := by
  obtain ⟨C, s₁, hC, h1⟩ := gap_linear hb hc hin C₁ m
  obtain ⟨C', s₂, _, h2⟩ := gap_derivative hb hc hc' hm hin C₁
  have hlog : 0 < (b-1)*Real.log TT := mul_pos (by linarith) (Real.log_pos one_lt_TT)
  refine ⟨3*C, max (max s₁ s₂) (max (max 1 (68*C)) (Real.log 3/((b-1)*Real.log TT))),
    by positivity, fun s hs zF zH hF hH => ?_⟩
  obtain ⟨⟨hs1, hs2⟩, ⟨hs3, hsC⟩, hsl⟩ := by simpa only [ge_iff_le, max_le_iff] using hs
  have hs0 : 0 < s := by linarith
  have g1 := h1 s hs1 zF zH hF hH
  obtain ⟨_, g2, g3⟩ := h2 s hs2 zF zH hF hH
  set f : ℝ → ℝ := fun v => HF b s v (zF v) - HH b s v (zH v) with hf
  have hl := lam_pos b s
  have hl2 : 2*lam b s ≤ umax b s := two_lam_le hb hs0.le (by
    rw [div_le_iff₀ hlog] at hsl; linarith)
  have pT : 0 < TT^(-s) := Real.rpow_pos_of_pos TT_pos _
  have hε : C*th^s ≤ 1/4 := th_small hC.le hs0 (by linarith)
  have hε0 : 0 < C*th^s := mul_pos hC (Real.rpow_pos_of_pos th_pos _)
  set ε := C*th^s with hεd
  have hm0 : (0:ℝ) ∈ Icc 0 (umax b s) := ⟨le_rfl, by linarith⟩
  have hm1 : umax b s ∈ Icc 0 (umax b s) := ⟨by linarith, le_rfl⟩
  have hcont : ContinuousOn f (Icc 0 (umax b s)) := fun v hv => (g2 v hv).1.continuousWithinAt
  have hmono : StrictMonoOn f (Icc 0 (umax b s)) := fun v hv w hw hvw => by
    have h3 := g3 v hv w hw hvw.le
    have h4 : 0 < 1/2*TT^(-s)*(w-v) := mul_pos (by linarith) (sub_pos.2 hvw)
    simp only [hf]; linarith
  have f0 : f 0 < 0 := by
    have h3 := (abs_le.1 (g1 0 hm0)).2
    have h4 : 0 < TT^(-s)*lam b s := mul_pos pT hl
    simp only [hf]; nlinarith
  have f1 : 0 < f (umax b s) := by
    have h3 := (abs_le.1 (g1 _ hm1)).1
    have h4 : 0 < TT^(-s)*(umax b s - lam b s - 1/4*(umax b s + lam b s)) :=
      mul_pos pT (by linarith)
    have h5 : ε*TT^(-s)*(umax b s + lam b s) ≤ 1/4*TT^(-s)*(umax b s + lam b s) := by
      have := hm1.1; gcongr
    simp only [hf]; nlinarith
  obtain ⟨us, hus, hz⟩ := intermediate_value_Icc hm1.1 hcont ⟨f0.le, f1.le⟩
  have hus0 : 0 < us := lt_of_le_of_ne hus.1 fun h => by rw [← h] at hz; linarith
  have hus1 : us < umax b s := lt_of_le_of_ne hus.2 fun h => by rw [h] at hz; linarith
  refine ⟨us, ⟨hus0, hus1⟩, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · have h3 := g1 us hus
    have hz' : HF b s us (zF us) - HH b s us (zH us) = 0 := hz
    rw [hz', zero_sub, abs_neg, abs_mul, abs_of_pos pT] at h3
    have h4 : |us - lam b s| ≤ ε*(us + lam b s) := by
      refine le_of_mul_le_mul_left ?_ pT
      linarith
    have h5 := abs_le.1 h4
    have h6 : us ≤ 2*lam b s := by nlinarith
    rw [div_sub_one hl.ne', abs_div, abs_of_pos hl, div_le_iff₀ hl]
    refine h4.trans ?_
    calc ε*(us + lam b s) ≤ ε*(3*lam b s) := by gcongr; linarith
      _ = _ := by rw [hεd]; ring
  · rw [← hmono.lt_iff_lt hu hus, hz]; exact sub_neg.symm
  · rw [← hmono.injOn.eq_iff hu hus, hz]; exact sub_eq_zero.symm

end Crystal.Pure
