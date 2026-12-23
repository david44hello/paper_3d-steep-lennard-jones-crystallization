-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! The two-parameter pure crystals and the normalized interactions. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
noncomputable section
namespace Crystal.Branch
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def hcpH (z : ℝ × ℝ) : ℝ := √(z.2^2 - z.1^2/3)
def hcpVol (z : ℝ × ℝ) : ℝ := √3/2 * z.1^2 * hcpH z
abbrev Ix := ℤ × ℤ × ℤ                                   -- (m, n, j), j = layer
inductive Cr | F | H
def off : Cr → ℤ → ℤ | .F, j => j | .H, j => if Even j then 0 else 1
def T0 : ℝ := √(8/3)
def cb (b : ℝ) : ℝ := 1/(8*b)
def box (b s : ℝ) : Set (ℝ × ℝ) := ball (1,1) (cb b / s)  -- sup norm, as in the paper
def Wpow (b s u t : ℝ) : ℝ := t^(-(b*s)) - u*t^(-s)
def Wg (s t : ℝ) : ℝ := exp (-s*(t^2-1))
def Apow (b s u r : ℝ) : ℝ := r^(-(b*s)) + u*r^(-s)
def umax (b s : ℝ) : ℝ := b*(2+√2^(-(b*s)))/(2+√2^(-s))
def Ppow (b s u : ℝ) : ℝ := √2*s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s)))
def Pg (s : ℝ) : ℝ := 4*√2*s*(1+exp (-s))
inductive Adm (b s : ℝ) : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop    -- W, envelope A, P
  | pow (u) (h0 : 0 ≤ u) (h1 : u ≤ umax b s) : Adm b s (Wpow b s u) (Apow b s u) (Ppow b s u)
  | gauss : Adm b s (Wg s) (Wg s) (Pg s)
def sqp (W : ℝ → ℝ) (ρ : ℝ) : ℝ := W (√ρ)                 -- potential of the SQUARED distance
def sqp1 (W : ℝ → ℝ) := deriv (sqp W)
def sqp2 (W : ℝ → ℝ) := deriv (sqp1 W)
def pt (q : Cr) (z : ℝ × ℝ) (i : Ix) : E3 :=
  !₂[z.1*(i.1 + i.2.1/2 + off q i.2.2/2), z.1*(√3/2*i.2.1 + √3/6*off q i.2.2), i.2.2*hcpH z]
def nn (q : Cr) (i : Ix) : ℝ := (i.1+off q i.2.2/3)^2 + (i.1+off q i.2.2/3)*(i.2.1+off q i.2.2/3)
  + (i.2.1+off q i.2.2/3)^2 + 2/3*(i.2.2:ℝ)^2             -- squared norm in the unit crystal
def sqd (q : Cr) (i : Ix) (z : ℝ × ℝ) : ℝ := (nn q i - (i.2.2:ℝ)^2)*z.1^2 + (i.2.2:ℝ)^2*z.2^2
def S4 (q : Cr) : ℝ := ∑' i : Ix, (nn q i)⁻¹^2
def H2 (q : Cr) (W : ℝ → ℝ) (P : ℝ) (z : ℝ × ℝ) : ℝ :=
  P*hcpVol z + 1/2*∑' i : {i : Ix // i ≠ 0}, W ‖pt q z i‖

end Crystal.Branch
