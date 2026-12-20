-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Inverse
public import Crystal.Proofs.LocalBridge
public import Crystal.Proofs.GaussianMinimum

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-! Sufficient inputs for the comparison statements. These are hypotheses
about local geometry, short-range and tail estimates, and pure branches.
No family of witnesses to these hypotheses is postulated globally. -/

namespace Deductions
open Differentiation ScaleTerms

structure PhysicalPoint (b s p : ℝ) (D : Branches) (T : PathData) (C : Charts)
    (c d B p₀ : ℝ) : Prop where
  ratio : (T.model p).b = b
  exponent : (T.model p).s = s
  family : (T.model p).gaussian = false
  unit_pos : 0 < T.unitLength p
  weight : (T.model p).u = b * (T.unitLength p) ^ ((b-1)*s)
  pressure : p = (T.model p).P * T.dilation b s p
  spacings : D.f p = T.unitLength p * (T.model p).zF ∧
    D.a p = T.unitLength p * (T.model p).z₁ ∧
    D.d p = T.unitLength p * Model.layer (T.model p).z₁ (T.model p).z₂
  fit : Patches.finiteFit C (T.model p)
  bounds : Reduction.Inputs C c d B p₀ (T.model p)

/-- Data from pure-branch analysis. The comparison pressures are defined
as infima. The support inequalities use only nearby trial pressures. -/
structure Analysis (b s : ℝ) (D : Branches) (T : PathData) : Prop where
  first : D.pStar = sInf {p : ℝ | 0 ≤ p ∧ T.gap p ≤ 0}
  second : D.pAx = sInf {p : ℝ | 0 ≤ p ∧ ideal ≤ D.axis p}
  continuous : ContinuousOn T.gap (Set.Ici 0)
  axial : ContinuousOn D.axis (Set.Ici 0)
  profile : ∃ G : ℝ → ℝ, ∀ p, 0 < p →
    T.gap p = G (T.model p).u ∧ HasDerivAt G (T.slopeU p) (T.model p).u
  motion : ∀ p, 0 < p → ∃ u v : ℝ, u < 0 ∧ 0 < v ∧
    HasDerivAt (fun q => (T.model q).z₁) u p ∧ HasDerivAt (fun q => (T.model q).z₂) v p
  regular : ∀ p, 0 < p → DifferentiableAt ℝ T.unitLength p ∧
    DifferentiableAt ℝ (F b s T) p ∧ DifferentiableAt ℝ (H b s T) p
  trialF : ∀ p, 0 < p → ∀ᶠ q in 𝓝 p, F b s T q ≤ F b s T p + (q-p)*D.vF p
  trialH : ∀ p, 0 < p → ∀ᶠ q in 𝓝 p, H b s T q ≤ H b s T p + (q-p)*D.vH p

variable {b s ε c d B p₀ : ℝ} {C : Charts}

/-- The uniform shell errors are required at all nonnegative pressures. -/
def path (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData) (C : Charts) : Prop :=
  ∃ (c d B p₀ : ℝ) (err : ℝ → ℝ), C.valid ∧ Scales c d B p₀ ∧
    Tendsto err atTop (𝓝 0) ∧ ∀ᶠ s : ℝ in atTop, Analysis b s (D s) (T s) ∧
      Errors b s (err s) (T s) ∧ ∀ p, 0 ≤ p → PhysicalPoint b s p (D s) (T s) C c d B p₀

theorem atPoint {p : ℝ} {D : Branches} {T : PathData} (hc : C.valid)
    (a : PhysicalPoint b s p D T C c d B p₀) : AtPressure b s p D T C := by
  have ha := a.bounds.allowed
  have hr := a.bounds.relaxed
  have u : Physical.Units b s p D T C := ⟨a.ratio,a.exponent,a.family,ha,hr,a.unit_pos,
    a.weight,a.pressure,a.spacings,(Patches.both hc ha hr a.fit).1⟩
  exact u.atPressure hc

theorem atExponent {D : Branches} {T : PathData} (hb : 1 < b) (hs : 4 < s)
    (hc : C.valid) (all : ∀ p, 0 ≤ p → AtPressure b s p D T C)
    (a : Analysis b s D T) (e : Errors b s ε T)
    (tiny : ε < 1/10) (rel : ε < (b-1)/10) (short : critical b s < 1/4) :
    BranchEstimates b s D T := by
  obtain ⟨start,finish,lo,hi,slope⟩ := Signs.bracket hb hs hc all e tiny rel short
  obtain ⟨G,h⟩ := a.profile
  refine ⟨start,finish,a.continuous,⟨G,fun p hp =>
    ⟨(h p hp).1,(h p hp).2,slope p hp⟩⟩,
    fun p hp => inverse hb hs hp all (a.regular p hp).1,
    a.first,a.axial,?_,lo,hi,a.second,
    fun p hp => smooth (all p hp.le) (a.regular p hp).1,?_⟩
  · intro p hp
    rw [interior_Ici,Set.mem_Ioi] at hp
    exact axis hc hp all (a.motion p hp)
  · intro p hp
    obtain ⟨_,df,dh⟩ := a.regular p hp
    exact envelopeGap df dh (a.trialF p hp) (a.trialH p hp)

variable {D : ℝ → Branches} {T : ℝ → PathData}

theorem pressure (hb : 1 < b) (a : path b D T C) : phaseData b D T ∧ ScaleLimits b D T := by
  obtain ⟨c,d,B,p₀,err,hc,sc,small,h⟩ := a
  have ht : Tendsto (critical b) atTop (𝓝 0) := vanishes gt_one (sub_pos.mpr hb)
  have phase : phaseData b D T := by
    refine ⟨C,c,d,B,p₀,hc,sc,?_⟩
    filter_upwards [h,eventually_gt_atTop (4:ℝ),
      small.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
      small.eventually_lt_const (div_pos (sub_pos.mpr hb) (by norm_num : (0:ℝ) < 10)),
      ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with s u hs tiny rel short
    have atp := fun p hp => atPoint hc (u.2.2 p hp)
    exact ⟨atExponent hb hs hc atp u.1 u.2.1 tiny rel short,
      fun p hp => ⟨atp p hp,Reduction.estimates hc sc (u.2.2 p hp).bounds⟩⟩
  exact ⟨phase,fromShells hb phase small (h.mono fun _ h => h.2.1)⟩

theorem charts (hb : 1 < b) (a : path b D T C)
    (fit : ∀ᶠ s : ℝ in atTop, ∀ p, 0 ≤ p →
      Defects.fixedFit (winning (D s) p) ((T s).unitLength p) C ((T s).model p)) :
    Defects.charts b D T := by
  obtain ⟨_,_,_,_,_,_,_,phase⟩ := (pressure hb a).1
  obtain ⟨c,d,B,p₀,_,hc,sc,_,h⟩ := a
  refine ⟨C,c,d,B,p₀,hc,sc,?_⟩
  filter_upwards [phase,h,fit] with s f u g
  exact ⟨f.1,fun p hp => ⟨atPoint hc (u.2.2 p hp),Reduction.estimates hc sc
    (u.2.2 p hp).bounds,g p hp⟩⟩

/-- The normalized repulsive branch is supplied before setting the density.
Only estimates at this branch are needed. -/
def pure (gaussian : Bool) : Prop :=
  ∃ (C : Charts) (c d B p₀ s₀ : ℝ) (M : ℝ → Model),
    C.valid ∧ Scales c d B p₀ ∧ 4 < s₀ ∧
    (gaussian = true → ContinuousOn (fun s => (M s).zF) (Set.Ici s₀)) ∧
    ∀ s, s₀ ≤ s → (M s).b = 2 ∧ (M s).s = s ∧ (M s).gaussian = gaussian ∧
      (M s).u = 0 ∧ (M s).HF 1 - (M s).HH 1 1 ≤ -(3/4)*(M s).W ideal ∧
      (M s).HH 1 1 - (M s).gH ≤ (M s).W ideal / 4 ∧
      Patches.finiteFit C (M s) ∧ Reduction.Inputs C c d B p₀ (M s)

theorem family {g : Bool} (h : pure g) : Repulsive.family g := by
  obtain ⟨C,c,d,B,p₀,s₀,M,hc,sc,large,cont,uniform⟩ := h
  refine ⟨C,c,d,B,p₀,s₀,M,hc,sc,large,cont,fun s hs => ?_⟩
  obtain ⟨ratio,exp,fam,weight,gap,save,fit,inps⟩ := uniform s hs
  exact ⟨⟨ratio,exp,fam,weight,inps.relaxed,gap,save,
    (Patches.both hc inps.allowed inps.relaxed fit).2⟩,Reduction.estimates hc sc inps⟩

end Deductions

end Crystal
