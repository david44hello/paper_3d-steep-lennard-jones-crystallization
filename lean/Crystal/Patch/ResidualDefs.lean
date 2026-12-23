-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs

/-! Coefficients of the first variation in a pure crystal, and the coefficients that they assign to
the contacts of a configuration. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

/-- The change of the length of the contact `(k, l)` when the spacings change by `ζ`. -/
def lengthChange (ζ : ℝ × ℝ) (k l : Ix) : ℝ := if k.2.2 = l.2.2 then ζ.1 else ζ.2

/-- Coefficients of the first variation of the site function `F` of a pure crystal at the spacings
`z`: they are supported in the graph ball of radius `m`, invariant and bounded by `K`, and they give
the derivative of `F` along every homogeneous change of the spacings. -/
structure Variation (q : Cr) (z : ℝ × ℝ) (m : ℕ) (K : ℝ) (F : ℝ × ℝ → ℝ) (a : Ix → Ix → Ix → ℝ) :
    Prop where
  coef : Coef q m K a
  hom : ∀ ζ : ℝ × ℝ, (q = .F → ζ.1 = ζ.2) → HasDerivAt (fun t : ℝ => F (z + t • ζ))
    (∑ e ∈ EP q 0 m, a 0 e.1 e.2 * lengthChange ζ e.1 e.2) 0

/-- The coefficient that the total coefficients of the two pure crystals assign to a contact of a
configuration. The labels `(1,0,0)` and `(0,0,1)` represent the contacts inside a layer and between
two layers. -/
def assigned (Z G : Set E3) (L₀ : ℝ) (m : ℕ) (a : Cr → Ix → Ix → Ix → ℝ) (y y' : E3) : ℝ :=
  abar Z G L₀ (alph .F m (a .F) 0 (1,0,0)) (alph .H m (a .H) 0 (1,0,0))
    (alph .H m (a .H) 0 (0,0,1)) y y'

/-- The value that a function of the crystal type and the spacings takes at the relaxed crystal of
the type of a site. -/
def atType (Z : Set E3) (zF : ℝ) (zH : ℝ × ℝ) (g : Cr → ℝ × ℝ → ℝ) (x : E3) : ℝ :=
  if isH Z x then g .H zH else g .F (zF,zF)

end Crystal.Patch
