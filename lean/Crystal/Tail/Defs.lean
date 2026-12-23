-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Defs
public import Crystal.Regular.Defs

/-! Cutoffs, dyadic pieces, coefficients of the tail and configurations with a regular part. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set MeasureTheory
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-- The width of the cutoff between the shells at `√6` and `√(19/3)`. -/
def eta0 : ℝ := 1/50
/-- The cutoff: `1` up to `√6 + 2 η₀` and `0` from `√6 + 3 η₀` on. -/
def chi (t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - √6 - 2*eta0)/eta0)
/-- The part of the interaction up to the shell at `√6`. -/
def W0 (W : ℝ → ℝ) (t : ℝ) : ℝ := chi t * W t
/-- The part of the interaction beyond the shell at `√6`. -/
def Winf (W : ℝ → ℝ) (t : ℝ) : ℝ := (1 - chi t) * W t
/-- The dyadic cutoff: `1` up to `1` and `0` from `2` on. -/
def psi (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)
/-- The dyadic scales `2, 4, 8, …`. -/
def dy (n : ℕ) : ℝ := 2^(n+1)
/-- The dyadic piece of the tail at the scale `dy n`. -/
def WD (W : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := Winf W t * (psi (t/dy n) - psi (2*t/dy n))
/-- The size of the dyadic piece in terms of the envelope. -/
def mD (A : ℝ → ℝ) (s : ℝ) (n : ℕ) : ℝ := s^2*(1+dy n)^4*A (max (√6+eta0) (dy n/2))
/-- The square of the envelope slightly below `√(8/3)`, with the factor `s²`. -/
def sig (A : ℝ → ℝ) (s : ℝ) : ℝ := s^2*A (T0-1/16)^2
/-- The distance of two labels in the pure crystal. -/
def dz (q : Cr) (z : ℝ × ℝ) (i k : Ix) : ℝ := dist (pt q z i) (pt q z k)
/-- Half the sum of `V` over the distances from `x` to the other sites. -/
def RV (V : ℝ → ℝ) (Z : Set E3) (x : E3) : ℝ := 1/2*∑' y : {y // y ∈ Z ∧ y ≠ x}, V (dist x y)
/-- The residual of a site with the interaction cut off beyond the shell at `√6` in the sum over
the remaining pairs. -/
def Res0 (W : ℝ → ℝ) (P : ℝ) (Z : Set E3) (x : E3) : ℝ :=
  1/2*∑ᶠ y ∈ {y | Ct Z x y}, FF W (dist x y)
  + ∑ᶠ S ∈ {S | (isTet Z S ∨ isOct Z S) ∧ x ∈ S}, DC W P Z S / S.card
  + 1/2*∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W0 W (dist x y)
/-- The value of `Res0` in a pure crystal. -/
def r0 (W : ℝ → ℝ) (P : ℝ) (q : Cr) (z : ℝ × ℝ) : ℝ := Res0 W P (range (pt q z)) (pt q z 0)
/-- The value of a dyadic piece of the tail in a pure crystal. -/
def rD (W : ℝ → ℝ) (q : Cr) (z : ℝ × ℝ) (n : ℕ) : ℝ := RV (WD W n) (range (pt q z)) (pt q z 0)

/-- Coefficients `a x k l` for a root `x` and an ordered contact `(k, l)`: supported in the graph
ball of radius `m`, symmetric, invariant under the space group, and bounded by `K` at each root. -/
structure Coef (q : Cr) (m : ℕ) (K : ℝ) (a : Ix → Ix → Ix → ℝ) : Prop where
  supp : ∀ x k l, (k,l) ∉ EP q x m → a x k l = 0
  symm : ∀ x k l, a x k l = a x l k
  equi : ∀ g ∈ Sym q, ∀ x k l, a (g x) (g k) (g l) = a x k l
  l1 : ∀ x, ∑ e ∈ EP q x m, |a x e.1 e.2| ≤ K
/-- The total coefficient of an ordered contact over all roots. -/
def alph (q : Cr) (m : ℕ) (a : Ix → Ix → Ix → ℝ) (k l : Ix) : ℝ := ∑ x ∈ B q k m, a x k l

/-- A separated set `Z` of sites with finitely many representatives `D`, and an invariant regular
part `G` with a chart at each site. -/
structure Cfg (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3) (r ε : ℝ) : Prop where
  sep : Z.Pairwise fun x y => 0.99 ≤ dist x y
  rep : Reps Λ Z D
  sub : G ⊆ Z
  inv : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G
  cha : ∀ x ∈ G, ∃ a φ, Chart Z x r ε a φ
/-- The deviation of a contact from its reference length. -/
def dd (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (y y' : E3) : ℝ :=
  dist y y' - refLen Z G L₀ zF zH y y'
/-- A contact with a regular end point. -/
def tG (Z G : Set E3) (y y' : E3) : Prop := Ct Z y y' ∧ (y ∈ G ∨ y' ∈ G)
/-- The coefficient assigned to a contact: `0` near the exceptional sites, and the total
coefficient of the pure crystal of its type elsewhere. -/
def abar (Z G : Set E3) (L₀ αF αb αs : ℝ) (y y' : E3) : ℝ :=
  if ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀ then 0
  else if isH Z y then (if isBasal Z y y' then αb else αs) else αF

/-- The relaxed crystal: a stationary point of the enthalpy close to the unit crystal. -/
structure Relx (s : ℝ) (W A : ℝ → ℝ) (P C : ℝ) (q : Cr) (z : ℝ × ℝ) : Prop where
  near : ‖z-(1,1)‖ ≤ C*A T0/s
  diag : q = .F → z.1 = z.2
  gain : |H2 q W P z - H2 q W P (1,1)| ≤ C*A T0^2
  statH : q = .H → HasFDerivAt (H2 .H W P) (0 : ℝ × ℝ →L[ℝ] ℝ) z
  statF : q = .F → HasDerivAt (fun x => H2 .F W P (x,x)) 0 z.1

end Crystal.Tail
