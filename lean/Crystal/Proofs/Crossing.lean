-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Pressure
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace PathData

theorem factors {b s p : ℝ} {T : PathData} (hu : 0 < T.unitLength p) :
    T.scale b s p * T.dilation b s p * (T.unitLength p)^3 = 1 := by
  unfold scale dilation
  rw [← Real.rpow_add hu, ← Real.rpow_natCast, ← Real.rpow_add hu]
  norm_num
  rw [show b*s + (-(b*s)-3) + 3 = 0 by ring, Real.rpow_zero]

end PathData

namespace BranchEstimates

variable {b s : ℝ} {D : Branches} {T : PathData}

theorem gap_deriv (a : BranchEstimates b s D T) {p : ℝ} (hp : 0 < p) :
    HasDerivAt T.gap (T.slopeU p * (-1 / (T.dilation b s p * T.denom b s p))) p := by
  obtain ⟨G,hG⟩ := a.profile
  have du := (a.inverseScale p hp).2
  have h := (hG p hp).2.1.comp p du
  apply h.congr_of_eventuallyEq
  exact (lt_mem_nhds hp).mono fun q hq => (hG q hq).1

theorem decreasing (a : BranchEstimates b s D T)
    (positive : ∀ p, 0 ≤ p → 0 < T.unitLength p) :
    StrictAntiOn T.gap (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) a.continuous
  intro p hp
  rw [interior_Ici, Set.mem_Ioi] at hp
  obtain ⟨_,h⟩ := a.profile
  have h₁ := (h p hp).2.2
  have h₂ := (a.inverseScale p hp).1
  have h₃ : 0 < T.dilation b s p := Real.rpow_pos_of_pos (positive p hp.le) _
  rw [(a.gap_deriv hp).deriv]
  exact mul_neg_of_pos_of_neg h₁ (div_neg_of_neg_of_pos (by norm_num) (mul_pos h₃ h₂))

/-- Continuity gives a root. Strict monotonicity identifies that root with
the infimum of the upper pressure region, including its endpoint. -/
theorem crossing (a : BranchEstimates b s D T)
    (mono : StrictAntiOn T.gap (Set.Ici 0)) :
    0 < D.pStar ∧ T.gap D.pStar = 0 := by
  obtain ⟨q,hq,finish⟩ := a.finish
  have hc : ContinuousOn T.gap (Set.Icc 0 q) := a.continuous.mono Set.Icc_subset_Ici_self
  obtain ⟨z,hz,hroot⟩ := intermediate_value_Icc' hq.le hc
    (show (0 : ℝ) ∈ Set.Icc (T.gap q) (T.gap 0) from ⟨finish.le,a.start.le⟩)
  have hzpos := hz.1.lt_of_ne fun he => a.start.ne (he.symm ▸ hroot).symm
  have least : IsLeast {p : ℝ | 0 ≤ p ∧ T.gap p ≤ 0} z := by
    refine ⟨⟨hz.1,hroot.le⟩,?_⟩
    intro p hp
    by_contra! lt
    have step := mono (show p ∈ Set.Ici 0 from hp.1) hz.1 lt
    exact hp.2.not_gt (hroot ▸ step)
  rw [a.first, least.csInf_eq]
  exact ⟨hzpos,hroot⟩

theorem axis (a : BranchEstimates b s D T) (hstar : 0 < D.pStar)
    (root : T.gap D.pStar = 0) :
    StrictMonoOn D.axis (Set.Ici 0) ∧ D.pAx ∈ Set.Ioo 0 D.pStar ∧
      ∀ p : ℝ, 0 ≤ p → (D.axis p = ideal ↔ p = D.pAx) := by
  have mono := strictMonoOn_of_deriv_pos (convex_Ici _) a.axial a.shape
  have hc : ContinuousOn D.axis (Set.Icc 0 D.pStar) := a.axial.mono Set.Icc_subset_Ici_self
  have high := a.high D.pStar hstar root
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hstar.le hc
    (show ideal ∈ Set.Icc (D.axis 0) (D.axis D.pStar) from ⟨a.low.le,high.le⟩)
  have hz0 : 0 < z := lt_of_le_of_ne hz.1 (fun eq => a.low.ne (eq.symm ▸ he))
  have hz1 : z < D.pStar := lt_of_le_of_ne hz.2 (fun eq => high.ne' (eq ▸ he))
  have least : IsLeast {p : ℝ | 0 ≤ p ∧ ideal ≤ D.axis p} z := by
    refine ⟨⟨hz.1,he.ge⟩,?_⟩
    intro p hp
    by_contra! lt
    exact hp.2.not_gt (lt_of_lt_of_eq (mono hp.1 hz.1 lt) he)
  rw [a.second, least.csInf_eq]
  refine ⟨mono, ⟨hz0,hz1⟩,fun p hp => ⟨fun h => ?_,fun h => h.symm ▸ he⟩⟩
  exact mono.injOn hp hz.1 (h.trans he.symm)

/-- The physical derivative and the normalized chain rule agree. At the
crossing the derivative of the conversion factor drops out. -/
theorem jump (a : BranchEstimates b s D T) {p : ℝ} (hp : 0 < p)
    (root : T.gap p = 0) (hu : 0 < T.unitLength p) :
    D.vH p - D.vF p = (T.unitLength p)^3 * T.slopeU p / T.denom b s p := by
  have hscale : 0 < T.scale b s p := Real.rpow_pos_of_pos hu _
  have hdil : 0 < T.dilation b s p := Real.rpow_pos_of_pos hu _
  have hden := (a.inverseScale p hp).1
  have h := (a.envelope p hp).unique
    ((a.gap_deriv hp).fun_div (a.smooth p hp).hasDerivAt hscale.ne')
  rw [root,zero_mul,sub_zero] at h
  have factor : (T.unitLength p)^3 = 1 / (T.scale b s p * T.dilation b s p) := by
    apply (eq_div_iff (mul_pos hscale hdil).ne').mpr
    rw [mul_comm]
    exact PathData.factors hu
  rw [← neg_sub (D.vF p) (D.vH p), h, factor]
  field_simp

end BranchEstimates

end Crystal
