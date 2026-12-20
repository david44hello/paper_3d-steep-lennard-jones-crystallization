-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Basic

@[expose] public section
noncomputable section
namespace Crystal
open scoped Classical

def ideal := Real.sqrt (8/3 : ℝ)
def vCell := 1 / Real.sqrt 2

/-- Normalized interaction. The power case includes u = 0. -/
structure Model where
  b : ℝ
  s : ℝ
  u : ℝ
  gaussian : Bool
  zF : ℝ
  z₁ : ℝ
  z₂ : ℝ

namespace Model

def W (A : Model) (r : ℝ) : ℝ :=
  if A.gaussian then Real.exp (-A.s * (r^2 - 1))
  else r ^ (-(A.b*A.s)) - A.u * r ^ (-A.s)

def P (A : Model) : ℝ :=
  if A.gaussian then 4 * A.s * (1 + Real.exp (-A.s)) / vCell
  else A.s * (A.b * (2 + (Real.sqrt 2) ^ (-(A.b*A.s))) -
    A.u * (2 + (Real.sqrt 2) ^ (-A.s))) / vCell

def J (A : Model) : ℝ :=
  if A.gaussian then Real.exp (-A.s * ((Real.sqrt 6)^2 - 1))
  else (Real.sqrt 6) ^ (-(A.b*A.s)) + A.u * (Real.sqrt 6) ^ (-A.s)

def layer (a z : ℝ) := Real.sqrt (z^2 - a^2/3)
def HF (A : Model) (z : ℝ) := siteEnergy A.W (fcc z) + A.P * (z^3 / Real.sqrt 2)
def HH (A : Model) (a z : ℝ) := siteEnergy A.W (hcp a (layer a z)) +
  A.P * (Real.sqrt 3 / 2 * a^2 * layer a z)
def gF (A : Model) := A.HF A.zF
def gH (A : Model) := A.HH A.z₁ A.z₂
def best (A : Model) := min A.gF A.gH
def ref (A : Model) := 6*A.W 1 + 3*A.W (Real.sqrt 2) + A.P * vCell

def allowed (A : Model) : Prop :=
  1 < A.b ∧ 4 < A.s ∧
  (A.gaussian = false → 0 ≤ A.u ∧ A.u ≤
    A.b * (2 + (Real.sqrt 2) ^ (-(A.b*A.s))) / (2 + (Real.sqrt 2) ^ (-A.s)))

def relaxed (A : Model) (r : ℝ) : Prop :=
  |A.zF - 1| ≤ r / A.s ∧ |A.z₁ - 1| ≤ r / A.s ∧ |A.z₂ - 1| ≤ r / A.s ∧
  (∀ z : ℝ, |z-1| ≤ r / A.s → A.gF ≤ A.HF z) ∧
  ∀ a z : ℝ, |a-1| ≤ r / A.s → |z-1| ≤ r / A.s → A.gH ≤ A.HH a z
end Model

structure Charts where
  δ : ℝ
  η : ℝ
  L : ℝ
  collar : ℝ
  ε : ℝ
  box : ℝ
  count : ℝ

def Charts.valid (C : Charts) : Prop :=
  0 < C.δ ∧ C.δ < 1/100 ∧ 0 < C.η ∧ C.η < C.δ/4 ∧
  4 ≤ C.L ∧ C.L + 5 ≤ C.collar ∧ 0 < C.ε ∧ C.ε ≤ 1/100 ∧
  0 < C.box ∧ C.box < 1 ∧ 0 < C.count

/-- A Barlow word, with its origin in layer zero. -/
def barlow (σ : ℤ → Fin 3) : Set Point :=
  {x | ∃ i j k : ℤ, x 0 = (i : ℝ) + (j : ℝ)/2 + (σ k).val / (2 : ℝ) ∧
    x 1 = Real.sqrt 3 / 2 * ((j : ℝ) + (σ k).val / (3 : ℝ)) ∧
    x 2 = (k : ℝ) * Real.sqrt (2/3)}

def chartAt (C : Charts) (S : Set Point) (x : Point) (cubic : Bool) : Prop :=
  ∃ (σ : ℤ → Fin 3) (f : Point ≃ᵢ Point) (U : Set Point) (φ : Point → Point),
    σ 0 = 0 ∧ (∀ k, σ k ≠ σ (k+1)) ∧ (cubic = true ↔ σ (-1) ≠ σ 1) ∧
    f x = 0 ∧ φ x = 0 ∧ U ⊆ S ∧ S ∩ Metric.closedBall x C.collar ⊆ U ∧
    Set.InjOn φ U ∧ φ '' U ⊆ barlow σ ∧
    barlow σ ∩ Metric.closedBall 0 C.collar ⊆ φ '' U ∧
    ∀ y ∈ U, dist (f y) (φ y) ≤ C.ε

/-- X is represented in the enlarged cell by Y. Z retains a subset of its representatives. -/
structure Cut where
  Y : Periodic
  Z : Periodic
  G : Set Point
  cubic : Point → Bool
  nbr : Point → Finset Point

namespace Cut
def regular (K : Cut) := K.Z.reps.filter (· ∈ K.G)
def exceptional (K : Cut) := K.Z.reps.filter (· ∉ K.G)
def deficient (K : Cut) := K.Z.reps.filter fun x => (K.nbr x).card < 12
def m (K : Cut) : ℝ := K.Y.n - (K.Z.n : ℝ)
def bad (K : Cut) : ℝ := K.exceptional.card
def unlike (K : Cut) (x y : Point) : Prop := x ∈ K.G ∧ y ∈ K.G ∧ K.cubic x ≠ K.cubic y
def border (K : Cut) (x : Point) : Prop :=
  x ∈ K.Z.sites ∧ (x ∉ K.G ∨ ∃ y ∈ K.nbr x, K.unlike x y)
def near (K : Cut) (C : Charts) (x : Point) : Prop :=
  ∃ y, K.border y ∧ dist x y ≤ C.L

/-- The basal spokes in H are exactly the ones with a nearly antipodal spoke. -/
def basal (K : Cut) (x y : Point) : Prop := ∃ z ∈ K.nbr x, dist y z > 1.95

def reference (K : Cut) (C : Charts) (A : Model) (x y : Point) : ℝ :=
  if K.near C x ∨ K.near C y then 1 else
  if K.cubic x then A.zF else if K.basal x y then A.z₁ else A.z₂

def M (K : Cut) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if K.unlike x y then (1 : ℝ) else 0) / 2

def Q (K : Cut) (C : Charts) (A : Model) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if x ∈ K.G ∨ y ∈ K.G then
    (dist x y - K.reference C A x y)^2 else 0) / 2

def gaps (K : Cut) (A : Model) : ℝ :=
  ∑ x ∈ K.regular, ((if K.cubic x then A.gF else A.gH) - A.best)

def excess (K : Cut) (A : Model) : ℝ :=
  K.Y.total A.W + A.P * K.Y.cellVolume - K.Y.n * A.best

def valid (K : Cut) (C : Charts) (X : Periodic) : Prop :=
  K.Y.sites = X.sites ∧ (∀ j, ∃ i, K.Y.shift j = X.shift i) ∧
  K.Y.frame = K.Z.frame ∧ K.Y.origin = K.Z.origin ∧ K.Z.reps ⊆ K.Y.reps ∧
  (∀ x ∈ K.Z.sites, ∀ y ∈ K.Z.sites, x ≠ y → 1 / (1 + C.η) ≤ dist x y) ∧
  K.G ⊆ K.Z.sites ∧
  (∀ x j, (x + K.Z.shift j ∈ K.G ↔ x ∈ K.G) ∧ K.cubic (x + K.Z.shift j) = K.cubic x) ∧
  (∀ x ∈ K.Z.sites, ∀ y, y ∈ K.nbr x ↔ y ∈ K.Z.sites ∧ x ≠ y ∧
    (1 + C.η) * dist x y ≤ 1 + C.δ) ∧
  (∀ x ∈ K.Z.sites, (K.nbr x).card ≤ 12) ∧
  (∀ x ∈ K.G, (K.nbr x).card = 12 ∧ chartAt C K.Z.sites x (K.cubic x)) ∧
  K.bad ≤ C.count * K.deficient.card

def bound (K : Cut) (C : Charts) (A : Model) (c : ℝ) : Prop :=
  c * (1 + A.P) * (K.m + K.bad + K.Q C A) + c * A.J * K.M + K.gaps A / 2 ≤ K.excess A
end Cut

end Crystal
