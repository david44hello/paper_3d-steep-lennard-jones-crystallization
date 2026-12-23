-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! Contacts, residuals and reference lengths on the regular part. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set MeasureTheory
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

/-- A stacking word with integer letters: consecutive letters differ modulo `3`. -/
def IsWord (a : ℤ → ℤ) : Prop := ∀ j, ¬ (3:ℤ) ∣ a (j+1) - a j
/-- Three times the squared planar distance for letter difference `c`. -/
def p3 (c m n : ℤ) : ℤ := 3*(m^2+m*n+n^2) + 3*c*(m+n) + c^2
/-- Three times the squared distance of two sites of the ideal stacking. -/
def q3 (a : ℤ → ℤ) (i k : Ix) : ℤ :=
  p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1) + 2*(k.2.2-i.2.2)^2
/-- The stacking of the word `a` with bond lengths `z.1` inside and `z.2` between the layers. -/
def bar (a : ℤ → ℤ) (z : ℝ × ℝ) (i : Ix) : E3 :=
  !₂[z.1*(i.1+i.2.1/2+a i.2.2/2), z.1*(√3/2*i.2.1+√3/6*a i.2.2), i.2.2*hcpH z]
/-- The type of a layer: `0` for a hexagonal and `1` for a cubic environment. -/
def fw (a : ℤ → ℤ) (j : ℤ) : ℝ := if (3:ℤ) ∣ a (j+1) - a (j-1) then 0 else 1
/-- The contact Laplacian of a function that depends on the layer only. -/
def Lw (g : ℤ → ℝ) (j : ℤ) : ℝ := 3*(g (j+1) + g (j-1) - 2*g j)
/-- Half the number of cubic neighbours of a cubic layer. -/
def hw (a : ℤ → ℤ) (j : ℤ) : ℝ := fw a j + fw a j * Lw (fw a) j / 6

/-- Two sites are in contact. -/
def Ct (Z : Set E3) (x y : E3) : Prop := x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ dist x y < 1.1
/-- The distance of two points is near `√(8/3)`. -/
def Cap (w w' : E3) : Prop := 1.5 < dist w w' ∧ dist w w' < 1.68
/-- The site has two contacts at distance near `√(8/3)`: a hexagonal environment. -/
def isH (Z : Set E3) (x : E3) : Prop := ∃ w w', Ct Z x w ∧ Ct Z x w' ∧ Cap w w'
/-- Two sites have two common contacts at distance near `√(8/3)`. -/
def isBasal (Z : Set E3) (x y : E3) : Prop :=
  ∃ w w', Ct Z x w ∧ Ct Z x w' ∧ Ct Z y w ∧ Ct Z y w' ∧ Cap w w'
/-- Four sites in mutual contact. -/
def isTet (Z : Set E3) (S : Finset E3) : Prop := S.card = 4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Ct Z x y
/-- Six sites, each in contact with all others but one. -/
def isOct (Z : Set E3) (S : Finset E3) : Prop :=
  S.card = 6 ∧ (S : Set E3) ⊆ Z ∧ ∀ x ∈ S, ∃! y, y ∈ S ∧ y ≠ x ∧ ¬ Ct Z x y
/-- Two sites are opposite vertices of an octahedron. -/
def Opp (Z : Set E3) (x y : E3) : Prop := ∃ S, isOct Z S ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ Ct Z x y
/-- The type of a site: `0` for a hexagonal environment and `1` otherwise. -/
def ff (Z : Set E3) (x : E3) : ℝ := if isH Z x then 0 else 1
/-- The Laplacian of the contact graph. -/
def Lap (Z : Set E3) (g : E3 → ℝ) (x : E3) : ℝ := ∑ᶠ y ∈ {y | Ct Z x y}, (g y - g x)
/-- The second-order type of a site. -/
def hh (Z : Set E3) (x : E3) : ℝ := ff Z x + ff Z x * Lap Z (ff Z) x / 6

/-- The first-order Taylor remainder of `W` at `1`. -/
def FF (W : ℝ → ℝ) (l : ℝ) : ℝ := W l - W 1 - deriv W 1*(l-1)
/-- The sum of `g` over the contact lengths of a cell. -/
def eSum (Z : Set E3) (g : ℝ → ℝ) (S : Finset E3) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, if Ct Z x y then g (dist x y) else 0)/2
/-- The sum of `g` over the remaining distances of a cell. -/
def oSum (Z : Set E3) (g : ℝ → ℝ) (S : Finset E3) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ ¬ Ct Z x y then g (dist x y) else 0)/2
/-- The volume of the convex hull of a cell. -/
def vol (S : Finset E3) : ℝ := volume.real (convexHull ℝ (S : Set E3))
/-- The part of the residual that belongs to one cell. -/
def DC (W : ℝ → ℝ) (P : ℝ) (Z : Set E3) (S : Finset E3) : ℝ :=
  if S.card = 4 then P*(vol S - √2/12 - √2/24*eSum Z (· - 1) S)
  else P*(vol S - √2/3 - √2/12*eSum Z (· - 1) S) + oSum Z (fun l => W l - W √2) S
       - √2*deriv W √2/4*eSum Z (· - 1) S
/-- The residual of a site: contacts, cells and all remaining pairs. -/
def Res (W : ℝ → ℝ) (P : ℝ) (Z : Set E3) (x : E3) : ℝ :=
  1/2*∑ᶠ y ∈ {y | Ct Z x y}, FF W (dist x y)
  + ∑ᶠ S ∈ {S | (isTet Z S ∨ isOct Z S) ∧ x ∈ S}, DC W P Z S / S.card
  + 1/2*∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W (dist x y)

/-- A chart: the sites near `x` are matched with a patch of an ideal stacking. -/
structure Chart (Z : Set E3) (x : E3) (r ε : ℝ) (a : ℤ → ℤ) (φ : Ix → E3) : Prop where
  word : IsWord a
  base : φ 0 = x
  mem  : ∀ i, (q3 a 0 i : ℝ) ≤ 3*r^2 → φ i ∈ Z
  inj  : InjOn φ {i | (q3 a 0 i : ℝ) ≤ 3*r^2}
  surj : ∀ y ∈ Z, dist y x ≤ r-1 → ∃ i, (q3 a 0 i : ℝ) ≤ 3*r^2 ∧ φ i = y
  near : ∃ g : E3 ≃ᵢ E3, ∀ i, (q3 a 0 i : ℝ) ≤ 3*r^2 → dist (g (φ i)) (bar a (1,1) i) ≤ ε
/-- A finite set of representatives of the sites modulo a group of translations. -/
structure Reps (Λ : AddSubgroup E3) (Z : Set E3) (D : Finset E3) : Prop where
  sub : (D : Set E3) ⊆ Z
  inv : ∀ l ∈ Λ, ∀ y ∈ Z, l + y ∈ Z
  rep : ∀ y ∈ Z, ∃! d, d ∈ D ∧ y - d ∈ Λ
/-- The exceptional sites, and the regular sites in contact with a regular site of the other
type. -/
def Bad (Z G : Set E3) : Set E3 := (Z \ G) ∪ {x | x ∈ G ∧ ∃ y ∈ G, Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)}
/-- The reference length of a contact: `1` near the exceptional sites, and the bond length of the
relaxed crystal of its type elsewhere. -/
def refLen (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (x y : E3) : ℝ :=
  if ∃ w ∈ Bad Z G, dist x w ≤ L₀ ∨ dist y w ≤ L₀ then 1
  else if isH Z x then (if isBasal Z x y then zH.1 else zH.2) else zF

end Crystal.Regular
