-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Tiling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Repulsive

/-- Estimates for a normalized pure repulsion path. The ideal-shell comparison
and the maximum HCP relaxation saving are both measured against W(T).
The estimates apply before any density restriction. -/
structure Shells (gaussian : Bool) (C : Charts) (s : ℝ) (A : Model) : Prop where
  ratio : A.b = 2
  exponent : A.s = s
  type_eq : A.gaussian = gaussian
  endpoint : A.u = 0
  relaxed : A.relaxed C.box
  idealShell : A.HF 1 - A.HH 1 1 ≤ -(3/4)*A.W ideal
  saving : A.HH 1 1 - A.gH ≤ A.W ideal / 4
  rigid : cubicRigidity C A

/-- Fix the box and collars before letting the exponent grow. The same
estimates and relaxation radius are used in the comparison and at the
chosen pure branches. -/
def family (gaussian : Bool) : Prop :=
  ∃ (C : Charts) (c d B p₀ s₀ : ℝ) (M : ℝ → Model),
    C.valid ∧ Scales c d B p₀ ∧ 4 < s₀ ∧
    (gaussian = true → ContinuousOn (fun s => (M s).zF) (Set.Ici s₀)) ∧
    ∀ s, s₀ ≤ s → Shells gaussian C s (M s) ∧ Estimates C c d B p₀ (M s)

variable {s w α : ℝ} {C : Charts} {A : Model} {g : Bool}

theorem repulsivePositive (a : Shells g C s A) {r : ℝ} (hr : 0 < r) : 0 < A.W r := by
  unfold Model.W
  rw [a.endpoint,zero_mul,sub_zero]
  split
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos hr _

theorem pressurePositive (a : Shells g C s A) (hs : 4 < s) : 0 < A.P := by
  have hv : 0 < vCell := by unfold vCell; positivity
  have hs' : 0 < s := by linarith
  unfold Model.P
  rw [a.ratio,a.exponent,a.endpoint,zero_mul,sub_zero]
  split <;> positivity

theorem gap (a : Shells g C s A) (hc : C.valid) (hs : 4 < s) : A.gF < A.gH := by
  have hr : |(1:ℝ)-1| ≤ C.box / A.s := by
    have hbox := hc.2.2.2.2.2.2.2.2.1
    have hs' : 0 < s := by linarith
    rw [sub_self,abs_zero,a.exponent]
    exact (div_pos hbox hs').le
  have free := a.relaxed.2.2.2.1 1 hr
  have hT : 0 < ideal := by unfold ideal; positivity
  linarith only [free,repulsivePositive a hT,a.saving,a.idealShell]

theorem spacingBound (a : Shells g C s A) (hc : C.valid) (hs : 4 < s) :
    1/2 < A.zF := by
  have small := hc.2.2.2.2.2.2.2.2.2.1
  have hs' : 0 < s := by linarith
  have radius : C.box / A.s < 1/2 := by
    rw [a.exponent,div_lt_iff₀ hs']
    linarith only [hs,small]
  linarith only [(abs_le.mp a.relaxed.1).1,radius]

theorem fromAssembly {c d B p₀ : ℝ} (a : Shells g C s A) (hc : C.valid)
    (hs : 4 < s) (sc : Scales c d B p₀) (e : Estimates C c d B p₀ A) : Input C A :=
  ⟨pressurePositive a hs, e.tail, gap a hc hs, a.rigid, Tiling.invariant _,
    c,sc.cpos,Assembly.assemble sc e⟩

/-- One fixed exponent ratio suffices for all large real powers. -/
theorem powerReduction (f : family false)
    (bd : ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → BoundaryEstimates (power k) w) :
    powerData := by
  obtain ⟨C,c,d,B,p₀,s₀,M,hc,sc,h₀,_,hx⟩ := f
  filter_upwards [bd,eventually_ge_atTop (2*s₀)] with k hk hk₀
  intro w hw
  have upper : s₀ ≤ k/2 := by linarith only [hk₀]
  obtain ⟨a,e⟩ := hx _ upper
  have hfour := h₀.trans_le upper
  let t := (M (k/2)).zF / spacing w
  have ht : 0 < t := div_pos (by linarith only [spacingBound a hc hfour]) (spacing_pos hw)
  have hz : t * spacing w = (M (k/2)).zF := div_mul_cancel₀ _ (spacing_pos hw).ne'
  refine inputs (fromAssembly a hc hfour sc e) hw ht (Real.rpow_pos_of_pos ht (-k)) ?_ hz
    (hk w hw)
  intro r hr
  simp only [Model.W,a.type_eq,Bool.false_eq_true,ite_false,a.ratio,a.exponent,a.endpoint,
    zero_mul,sub_zero,power,show (2:ℝ)*(k/2) = k by ring,Real.mul_rpow ht.le hr.le]

/-- The image of the Gaussian parameter contains a full ray. Monotonicity
of the relaxed spacing as a function of s is unnecessary. -/
theorem parameterRange {s₀ : ℝ} {M : ℝ → Model}
    (hc : C.valid) (h₀ : 4 < s₀)
    (cont : ContinuousOn (fun s => (M s).zF) (Set.Ici s₀))
    (hx : ∀ s, s₀ ≤ s → Shells true C s (M s)) :
    ∀ y : ℝ, s₀ * (M s₀).zF^2 ≤ y → ∃ s, s₀ ≤ s ∧ s * (M s).zF^2 = y := by
  intro y hy
  let q := max s₀ (4*y)
  have hq : s₀ ≤ q := le_max_left _ _
  have hlarge : 4*y ≤ q := le_max_right _ _
  have z := spacingBound (hx q hq) hc (h₀.trans_le hq)
  have hz : 1/4 ≤ (M q).zF^2 := by nlinarith only [z]
  have htop : y ≤ q * (M q).zF^2 := by
    linarith only [hlarge,mul_le_mul_of_nonneg_left hz (by linarith only [hq,h₀] : 0 ≤ q)]
  have hc' : ContinuousOn (fun s => s * (M s).zF^2) (Set.Icc s₀ q) :=
    continuousOn_id.mul ((cont.mono Set.Icc_subset_Ici_self).pow 2)
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hq hc' (show y ∈ _ from ⟨hy,htop⟩)
  exact ⟨s,hs.1,eq⟩

theorem gaussianUnits (a : Shells true C s A) (hw : 0 < w)
    (he : s * A.zF^2 = α * spacing w ^ 2) :
    Dilate.relates (gauss α) A.W (A.zF / spacing w) (Real.exp s) := by
  intro r _
  have h := spacing_pos hw
  simp only [Model.W,a.type_eq,ite_true,a.exponent,gauss,← Real.exp_add]
  congr 1
  field_simp
  linarith only [congrArg (· * r^2) he]

theorem gaussianReduction (f : family true) (hα : 0 < α)
    (bd : ∀ᶠ w : ℝ in atTop, BoundaryEstimates (gauss α) w) :
    gaussianData α := by
  obtain ⟨C,c,d,B,p₀,s₀,M,hc,sc,h₀,cont,hx⟩ := f
  have hsp : Tendsto spacing atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < Real.sqrt 2))
  have htop : Tendsto (fun w => α * spacing w ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hsp).const_mul_atTop hα
  filter_upwards [bd,eventually_gt_atTop (0:ℝ),
    htop.eventually (eventually_ge_atTop (s₀*(M s₀).zF^2))] with w hw hw' hy
  obtain ⟨s,hs,he⟩ := parameterRange hc h₀ (cont rfl) (fun s h => (hx s h).1) _ hy
  obtain ⟨a,e⟩ := hx s hs
  have hs' := h₀.trans_le hs
  have hz : 0 < (M s).zF := by linarith only [spacingBound a hc hs']
  exact inputs (fromAssembly a hc hs' sc e) hw' (div_pos hz (spacing_pos hw'))
    (Real.exp_pos _) (gaussianUnits a hw' he) (div_mul_cancel₀ _ (spacing_pos hw').ne') hw

end Repulsive

end Crystal
