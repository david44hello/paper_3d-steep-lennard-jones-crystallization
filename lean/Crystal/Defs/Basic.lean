-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section
noncomputable section
namespace Crystal

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Potential := ℝ → ℝ

def lj (b s r : ℝ) := r ^ (-(b*s)) - b * r ^ (-s)
def gauss (α r : ℝ) := Real.exp (-α * r^2)
def power (k r : ℝ) := r ^ (-k)

/-- A finite basis in a half-open cell, without restricting its size or the period. -/
structure Periodic where
  origin : Point
  frame : Point ≃ₗ[ℝ] Point
  reps : Finset Point
  inhabitedCell : reps.Nonempty
  inCell : ∀ x ∈ reps, ∀ i, (frame.symm (x - origin)) i ∈ Set.Ico (0 : ℝ) 1

def Periodic.shift (X : Periodic) (j : Fin 3 → ℤ) : Point :=
  X.frame (WithLp.toLp 2 fun i => (j i : ℝ))
def Periodic.sites (X : Periodic) : Set Point :=
  {x | ∃ y ∈ X.reps, ∃ j, x = y + X.shift j}
def Periodic.n (X : Periodic) := X.reps.card
def Periodic.cellVolume (X : Periodic) : ℝ := |LinearMap.det X.frame.toLinearMap|
def Periodic.volume (X : Periodic) : ℝ := X.cellVolume / X.n

def pointedEnergy (W : Potential) (S : Set Point) (x : Point) : ℝ :=
  (∑' y : {y // y ∈ S ∧ y ≠ x}, W (dist x y.val)) / 2

def siteEnergy (W : Potential) (S : Set Point) : ℝ := pointedEnergy W S 0
def Periodic.total (X : Periodic) (W : Potential) : ℝ :=
  ∑ x ∈ X.reps, pointedEnergy W X.sites x
def Periodic.energy (X : Periodic) (W : Potential) : ℝ := X.total W / X.n
def enthalpy (W : Potential) (p : ℝ) (X : Periodic) := X.energy W + p * X.volume
def bulk (W : Potential) (p : ℝ) := ⨅ X : Periodic, enthalpy W p X
def congruent (A B : Set Point) : Prop := ∃ f : Point ≃ᵢ Point, f '' A = B

/-- FCC in Cartesian coordinates, with nearest neighbours at distance z. -/
def fcc (z : ℝ) : Set Point :=
  {x | ∃ j : Fin 3 → ℤ, Even (j 0 + j 1 + j 2) ∧
    ∀ i, x i = z * (j i : ℝ) / Real.sqrt 2}

/-- The two triangular layers have offset one third of the sum of the planar generators. -/
def hcp (a d : ℝ) : Set Point :=
  {x | ∃ i j k : ℤ, ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
    x 0 = a * ((i : ℝ) + (j : ℝ)/2 + t/2) ∧
    x 1 = a * (Real.sqrt 3 / 2) * ((j : ℝ) + t/3) ∧
    x 2 = d * (2 * (k : ℝ) + t)}

structure Branches where
  pStar : ℝ
  pAx : ℝ
  f : ℝ → ℝ
  a : ℝ → ℝ
  d : ℝ → ℝ

def Branches.F (D : Branches) (p : ℝ) := fcc (D.f p)
def Branches.H (D : Branches) (p : ℝ) := hcp (D.a p) (D.d p)
def Branches.vF (D : Branches) (p : ℝ) : ℝ := (D.f p)^3 / Real.sqrt 2
def Branches.vH (D : Branches) (p : ℝ) : ℝ := Real.sqrt 3 / 2 * (D.a p)^2 * D.d p
def Branches.axis (D : Branches) (p : ℝ) : ℝ := 2 * D.d p / D.a p

end Crystal
