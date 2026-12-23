-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All

/-! Close-packed layers in integer coordinates, stars, cells and charts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
noncomputable section
namespace Crystal.Geo
def N (P : Z3) : ℤ := P.1^2 + P.1*P.2.1 + P.2.1^2 + 6*P.2.2^2          -- 9·‖pos P‖²
def B (P Q : Z3) : ℤ := 2*P.1*Q.1 + P.1*Q.2.1 + P.2.1*Q.1 + 2*P.2.1*Q.2.1 + 12*P.2.2*Q.2.2
def Adj (σ : ℤ → ZMod 3) : Prop := ∀ i, σ i ≠ σ (i+1)
def Site (σ : ℤ → ZMod 3) : Set Z3 := {P | (P.1 : ZMod 3) = σ P.2.2 ∧ (P.2.1 : ZMod 3) = σ P.2.2}
def Bar (σ : ℤ → ZMod 3) : Set E3 := pos '' Site σ
def eps (σ : ℤ → ZMod 3) (i : ℤ) : ℤ := if σ (i+1) = σ i + 1 then 1 else -1
def up (σ : ℤ → ZMod 3) (P : Z3) : ℤ := eps σ P.2.2                                 -- σ(i+1) = σ i + up
def dn (σ : ℤ → ZMod 3) (P : Z3) : ℤ := - eps σ (P.2.2 - 1)                         -- σ(i-1) = σ i + dn
def Far (ε ε' : ℤ) : Finset Z3 := {(-2*ε,-2*ε,1),(4*ε,-2*ε,1),(-2*ε,4*ε,1),
  (-2*ε',-2*ε',-1),(4*ε',-2*ε',-1),(-2*ε',4*ε',-1)}
def IsTet {α} (nr : α → α → Prop) (S : Set α) : Prop :=
  ∃ v : Fin 4 → α, Function.Injective v ∧ S = range v ∧ ∀ i j, i ≠ j → nr (v i) (v j)
def IsOct {α} (nr fr : α → α → Prop) (S : Set α) : Prop :=
  ∃ v : Fin 3 × Bool → α, Function.Injective v ∧ S = range v ∧
    (∀ i, fr (v (i,true)) (v (i,false))) ∧ ∀ i j s t, i ≠ j → nr (v (i,s)) (v (j,t))
def nz (P Q : Z3) : Prop := N (P-Q) = 9                                -- contact, distance 1
def fz (P Q : Z3) : Prop := N (P-Q) = 18                               -- distance √2
def e' (ε : ℤ) : Z3 := (3*ε,0,0)
def d' (ε : ℤ) : Z3 := (0,3*ε,0)
def g' (ε : ℤ) : Z3 := (ε,ε,1)
def cell0 (ε : ℤ) : Fin 3 → Finset Z3
  | 0 => {0, e' ε, d' ε, g' ε}                                         -- tetrahedron, apex above
  | 1 => {e' ε, d' ε, g' ε, e' ε+d' ε, e' ε+g' ε, d' ε+g' ε}           -- octahedron
  | 2 => {e' ε+d' ε, e' ε+g' ε, d' ε+g' ε, e' ε+d' ε+g' ε}             -- tetrahedron, apex below
def cellAt (σ : ℤ → ZMod 3) (x : Z3) (k : Fin 3) : Finset Z3 := (cell0 (eps σ x.2.2) k).image (x + ·)
def hullAt (σ : ℤ → ZMod 3) (x : Z3) (k : Fin 3) : Set E3 := convexHull ℝ (pos '' (cellAt σ x k : Set Z3))
def near (a b : E3) : Prop := a ≠ b ∧ dist a b < 11/10                 -- physical contact
def far (a b : E3) : Prop := 11/10 ≤ dist a b ∧ dist a b < 3/2         -- physical √2-pair
def wF : ℤ → ZMod 3 := fun i => (i : ZMod 3)
def wH : ℤ → ZMod 3 := fun i => if Even i then 0 else 1
structure IsChart (X : Set E3) (x : E3) (r ε : ℝ) (σ : ℤ → ZMod 3) (g : E3 ≃ₗᵢ[ℝ] E3)
    (A : Set E3) (f : E3 → E3) : Prop where
  adj : Adj σ
  dom : A ⊆ X ∩ closedBall x (r+1)
  full : X ∩ closedBall x r ⊆ A
  cod : f '' A ⊆ Bar σ ∩ closedBall 0 (r+1)
  onto : Bar σ ∩ closedBall 0 r ⊆ f '' A
  inj : InjOn f A
  disp : ∀ a ∈ A, dist (g (a - x)) (f a) ≤ ε
  root : x ∈ A ∧ f x = 0

end Crystal.Geo
