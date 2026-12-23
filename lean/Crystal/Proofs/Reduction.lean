-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Exceptional
public import Crystal.Proofs.ShellLimit

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Reduction
open Layers Exceptional

def shell (A : Model) := if A.gaussian then A.W ideal else ScaleTerms.mass A.b A.s A.u

/-- The branch estimates used in choosing the sign of the wall term. -/
def regimes (A : Model) (loss : ℝ) : Prop :=
  (A.W (Real.sqrt 6) ≤ -(3/4)*A.J ∧ loss ≤ A.J/24) ∨
  (shell A / 3 ≤ |A.W ideal| ∧ |A.gF - A.gH + A.W ideal| ≤ shell A / 12 ∧
    A.J + loss ≤ shell A / 96)

/-- The residual after removing the local pure branch and the ideal layer
counts. The mixed-cell volume correction belongs to the boundary error. -/
def residual (A : Model) (K : Cut) (g : Point → ℝ) (D : ℝ) :=
  K.regularEnergy A + A.P * K.regularVolume -
    ∑ x ∈ K.regular, ((if K.cubic x then A.gF else A.gH) +
      idealDifference K g D (A.W (Real.sqrt 6)) x)

/-- Geometric, shell and pruning estimates for one cut, from which the assembly follows.
Here D is the second-layer difference and loss bounds the per-interface
error after subtracting the fixed-range ideal contribution. -/
structure Local (C : Charts) (c d B loss D : ℝ) (A : Model) (K : Cut) (X : Periodic) : Prop where
  valid : K.valid C X
  pruning : K.m * (A.ref + 3*c*(1+A.P)) ≤ K.Y.total A.W - K.Z.total A.W
  volume : K.regularVolume + vCell*K.bad + d*K.bad + B*K.boundary C ≤ K.Y.cellVolume
  tail : remainder K A c
  patch : ∃ g, profile K g ∧
    (1+A.P)*K.Q C A - loss*K.M - A.P*B*K.boundary C - c/2*K.bad ≤ residual A K g D

structure Inputs (C : Charts) (c d B p₀ : ℝ) (A : Model) : Prop where
  allowed : A.allowed
  relaxed : A.relaxed C.box
  second : 3*A.W (Real.sqrt 2) ≤ c
  idealBound : A.HF 1 - A.ref ≤ c
  threshold : 6*A.b + 2*c ≤ d*p₀/2
  well : gain C c p₀ + c/6 ≤ A.b - 1
  low : A.P ≤ p₀ → A.gaussian = false ∧ A.b - A.u ≤ c/6
  all : ∃ loss D : ℝ, 0 ≤ loss ∧ regimes A loss ∧
    2*|D| + 8*|A.W (Real.sqrt 6)| ≤ c/2 ∧
    ∀ X : Periodic, ∃ K : Cut, Local C c d B loss D A K X

variable {A : Model} {C : Charts} {c d B p₀ loss D : ℝ} {K : Cut} {X : Periodic}

theorem monotonePressure (ha : A.allowed) : 0 ≤ A.P := by
  have hs : 0 < A.s := by linarith only [ha.2.1]
  have hv := ScaleTerms.vpos
  unfold Model.P
  split
  · positivity
  next h =>
    have eq : A.gaussian = false := Bool.eq_false_iff.mpr h
    exact div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr
      ((le_div_iff₀ (by positivity)).mp (ha.2.2 eq).2))) hv.le

theorem amplitude (ha : A.allowed) : 0 < A.J ∧ A.W (Real.sqrt 6) ≤ A.J := by
  unfold Model.J Model.W
  cases h : A.gaussian
  · have hu := (ha.2.2 h).1
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨by positivity,(sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))⟩
  · simp only [ite_true]
    exact ⟨Real.exp_pos _,le_rfl⟩

theorem split (ha : A.allowed) (h : regimes A loss) :
    A.W (Real.sqrt 6)/6 + loss ≤ -A.J/12 ∨
     24*(A.W (Real.sqrt 6)/6 + loss + A.J/12) ≤ |A.gF - A.gH| := by
  rcases h with ⟨wall,small⟩ | ⟨size,err,tiny⟩
  · left
    linarith only [wall,small]
  · right
    have lower : |A.W ideal| ≤ |A.gF-A.gH + A.W ideal| + |A.gF-A.gH| := by
      simpa only [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] using abs_sub_le (A.gF-A.gH + A.W ideal) 0 (A.gF-A.gH)
    linarith only [lower,size,err,tiny,(amplitude ha).1,(amplitude ha).2]

theorem regular (u : Local C c d B loss D A K X)
    (err : 2*|D| + 8*|A.W (Real.sqrt 6)| ≤ c/2) :
    K.regular.card * A.best + K.gaps A + (1+A.P)*K.Q C A -
        (A.W (Real.sqrt 6)/6 + loss)*K.M - A.P*B*K.boundary C - c*K.bad ≤
      K.regularEnergy A + A.P*K.regularVolume := by
  obtain ⟨g,hg,patch⟩ := u.patch
  have bound := (abs_le.mp (identity u.valid D (A.W (Real.sqrt 6)) hg)).1
  have edge := mul_le_mul_of_nonneg_right err K.bad_nonneg
  rw [residual, Finset.sum_add_distrib] at patch
  rw [Cut.gaps,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith only [patch,bound,edge]

theorem estimates (hc : C.valid) (sc : Scales c d B p₀) (u : Inputs C c d B p₀ A) :
    Estimates C c d B p₀ A := by
  have ha := u.allowed
  have h₀ : |(1:ℝ)-1| ≤ C.box/A.s := by
    rw [sub_self,abs_zero]
    exact div_nonneg hc.2.2.2.2.2.2.2.2.1.le (by linarith only [ha.2.1])
  have least : A.best ≤ A.HF 1 :=
    (min_le_left _ _).trans (u.relaxed.2.2.2.1 1 h₀)
  refine ⟨monotonePressure ha,(amplitude ha).1,
    (sub_le_sub least le_rfl).trans u.idealBound,?_⟩
  obtain ⟨loss,D,nn,reg,err,all⟩ := u.all
  refine ⟨loss,nn,split ha reg,fun X => ?_⟩
  obtain ⟨K,t⟩ := all X
  exact ⟨K,t.valid,t.pruning,t.volume,regular t err,Edge.charge t.valid A,
    fun hp => lowPressure t.valid sc ha (u.low hp).1 (u.low hp).2 u.well u.second t.tail hp,
    largePressure ha sc u.second u.threshold t.valid t.tail⟩

theorem uniform {b : ℝ}
    (h : ∃ (C : Charts) (c d B p₀ : ℝ), C.valid ∧ Scales c d B p₀ ∧
      ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
        A.relaxed C.box → Inputs C c d B p₀ A) : uniformEstimates b := by
  obtain ⟨C,c,d,B,p₀,hc,sc,h⟩ := h
  exact ⟨C,c,d,B,p₀,hc,sc,h.mono fun _ hs A hb he ha hr => estimates hc sc (hs A hb he ha hr)⟩

end Reduction

end Crystal
