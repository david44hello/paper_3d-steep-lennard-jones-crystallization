-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Regular cells, charts from the ideal packing and Voronoi cells. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3 Bar)
open scoped InnerProductSpace
def Skew (S : E3 →L[ℝ] E3) : Prop := ∀ x, ⟪S x, x⟫_ℝ = 0
def InfRigid {ι} (A : Set (ι × ι)) (q : ι → E3) : Prop := ∀ u : ι → E3,
  (∀ e ∈ A, ⟪q e.1 - q e.2, u e.1 - u e.2⟫_ℝ = 0) → ∃ S, Skew S ∧ ∃ t, ∀ i, u i = S (q i) + t
def IsTet (C : Finset E3) : Prop := C.card = 4 ∧ (C : Set E3).Pairwise (dist · · = 1)
def IsOctAt (c : E3) (C : Finset E3) : Prop := C.card = 6 ∧ ∀ x ∈ C, dist x c = 1/√2 ∧
  (2:ℝ)•c - x ∈ C ∧ ∀ y ∈ C, y ≠ x → y ≠ (2:ℝ)•c - x → dist x y = 1
def cells (B : Set E3) : Set (Finset E3) := {C | ↑C ⊆ B ∧ (IsTet C ∨ ∃ c, IsOctAt c C)}
def act (φ : E3 → E3) (C : Finset E3) : Set E3 := convexHull ℝ (φ '' C)      -- actual cell
def Vor (X : Set E3) (x : E3) : Set E3 := {z | ∀ y ∈ X, dist z x ≤ dist z y}
structure AChart (X : Set E3) (o : E3) (r ε : ℝ) (σ : ℤ → ZMod 3) (φ : E3 → E3) (D : Set E3) : Prop where
  adj : ∀ i, σ i ≠ σ (i+1)
  ctr : o ∈ Bar σ
  sub : D ⊆ Bar σ ∩ closedBall o (r+1)
  all : Bar σ ∩ closedBall o r ⊆ D
  near : ∀ y ∈ D, φ y ∈ X ∧ dist (φ y) y ≤ ε
  onto : X ∩ closedBall o r ⊆ φ '' D
def IsACell (X : Set E3) (C : Finset E3) : Prop := ↑C ⊆ X ∧   -- actual cell, no chart mentioned
  ((C.card = 4 ∧ (C : Set E3).Pairwise (dist · · < 1.1)) ∨ (C.card = 6 ∧ ∃ bar : E3 → E3, ∀ x ∈ C,
    bar x ∈ C ∧ bar (bar x) = x ∧ 1.3 < dist x (bar x) ∧ dist x (bar x) < 1.5 ∧
    ∀ y ∈ C, y ≠ x → y ≠ bar x → dist x y < 1.1))
def tetQ (i : Fin 4) : E3 := (1/(2*√2)) •
  (![!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1]] i : E3)
def octQ (i : Fin 3 × Bool) : E3 := (if i.2 then 1/√2 else -(1/√2)) • EuclideanSpace.single i.1 1

end Crystal.Cells
