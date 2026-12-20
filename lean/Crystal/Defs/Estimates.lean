-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Contacts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology MeasureTheory
open scoped Classical

namespace Cut

def regularVolume (K : Cut) : ℝ :=
  ∑ x ∈ K.regular, (volume {z : Point | ∀ y ∈ K.Z.sites, dist z x ≤ dist z y}).toReal

def regularEnergy (K : Cut) (A : Model) : ℝ :=
  ∑ x ∈ K.regular, pointedEnergy A.W K.Z.sites x

def exceptionalEnergy (K : Cut) (A : Model) : ℝ :=
  ∑ x ∈ K.exceptional, pointedEnergy A.W K.Z.sites x

def closeTo (C : Charts) (S : Set Point) (x y : Point) : Prop :=
  ∃ z ∈ S, min (dist x z) (dist y z) ≤ C.L

def boundary (K : Cut) (C : Charts) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if closeTo C K.G x y ∧
    closeTo C (K.Z.sites \ K.G) x y then |dist x y - 1| else 0) / 2

end Cut

/-- Inputs to the final assembly. The regular comparison uses ordinary
Voronoi volumes, with the mixed-cell correction in the boundary term.
The wall term here can have the wrong sign off the transition band. -/
structure Pieces (C : Charts) (c d B p₀ loss : ℝ) (A : Model) (X : Periodic) (K : Cut) : Prop where
  geometry : K.valid C X
  pruning : K.m * (A.ref + 3*c*(1+A.P)) ≤ K.Y.total A.W - K.Z.total A.W
  localized : K.regularVolume + vCell*K.bad + d*K.bad + B*K.boundary C ≤ K.Y.cellVolume
  nearFar :
    K.regular.card * A.best + K.gaps A + (1+A.P)*K.Q C A -
        (A.W (Real.sqrt 6)/6 + loss)*K.M - A.P*B*K.boundary C - c*K.bad ≤
      K.regularEnergy A + A.P*K.regularVolume
  charge : |A.gF - A.gH| * K.M ≤ 12 * K.gaps A
  missing : A.P ≤ p₀ →
    K.bad * (A.ref + 4*c*(1+A.P)) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad
  deep : p₀ < A.P →
    K.bad * (A.ref - d*A.P/2) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad

structure Scales (c d B p₀ : ℝ) : Prop where
  cpos : 0 < c
  small : c ≤ 1/12
  transition : 1 ≤ p₀
  reserve : 12*c ≤ d
  boundary : 0 < B

/-- Pointwise shell estimates and the geometric cut with separated costs. -/
structure Estimates (C : Charts) (c d B p₀ : ℝ) (A : Model) : Prop where
  pressure : 0 ≤ A.P
  tail : 0 < A.J
  saving : A.best - A.ref ≤ c
  pieces : ∃ loss : ℝ, 0 ≤ loss ∧
    (A.W (Real.sqrt 6)/6 + loss ≤ -A.J/12 ∨
     24*(A.W (Real.sqrt 6)/6 + loss + A.J/12) ≤ |A.gF - A.gH|) ∧
    ∀ X : Periodic, ∃ K : Cut, Pieces C c d B p₀ loss A X K

def uniformEstimates (b : ℝ) : Prop :=
  ∃ (C : Charts) (c d B p₀ : ℝ), C.valid ∧ Scales c d B p₀ ∧
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
      A.relaxed C.box → Estimates C c d B p₀ A

def periodicBound (b : ℝ) : Prop :=
  ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
      A.relaxed C.box → ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧ K.bound C A c

end Crystal
