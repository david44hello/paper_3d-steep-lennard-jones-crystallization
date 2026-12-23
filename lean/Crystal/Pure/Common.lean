-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! Shell notation for the two pure crystals, their normalized enthalpies, and the standing inputs.
Squared lengths are used throughout; they are linear in the squares of the two spacings. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

/-- Nonzero integer coordinates of a site; the last coordinate is the layer. -/
abbrev Ix := {i : ℤ × ℤ × ℤ // i ≠ 0}

/-- The two spacings, with the sup norm, so that the relaxation box is a closed ball. -/
abbrev R2 := ℝ × ℝ

/-- Squared length of a site of the unit FCC crystal. -/
def qF (i : Ix) : ℝ :=
  ((i.1.1^2 + i.1.2.1^2 + i.1.2.2^2 + i.1.1*i.1.2.1 + i.1.1*i.1.2.2 + i.1.2.1*i.1.2.2 : ℤ) : ℝ)

/-- Coefficient of the squared second spacing in the squared length of an HCP site. -/
def bH (i : Ix) : ℝ := (i.1.2.2 : ℝ)^2

/-- Coefficient of the squared first spacing in the squared length of an HCP site. -/
def aH (i : Ix) : ℝ :=
  if Even i.1.2.2 then (i.1.1:ℝ)^2 + i.1.1*i.1.2.1 + (i.1.2.1:ℝ)^2 - (i.1.2.2:ℝ)^2/3
  else (i.1.1:ℝ)^2 + i.1.1*i.1.2.1 + (i.1.2.1:ℝ)^2 + i.1.1 + i.1.2.1 + (1-(i.1.2.2:ℝ)^2)/3

/-- A squared length as a function of the two spacings. -/
def ell (α β : ℝ) (y : R2) : ℝ := α*y.1^2 + β*y.2^2

/-- Spacings for which the layers have positive height. -/
def Adm : Set R2 := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1^2 < 3*z.2^2}

/-- Volume per site of the FCC crystal with spacing `z`. -/
def volF (z : ℝ) : ℝ := z^3/√2

/-- Volume per site of the HCP crystal with spacings `z`. -/
def volH (z : R2) : ℝ := √3/2*z.1^2*√(z.2^2 - z.1^2/3)

/-- Half the site sum of the power `σ` over the FCC crystal. -/
def SF (σ z : ℝ) : ℝ := (∑' i : Ix, (qF i*z^2)^(-σ/2))/2

/-- Half the site sum of the power `σ` over the HCP crystal. -/
def SH (σ : ℝ) (z : R2) : ℝ := (∑' i : Ix, (ell (aH i) (bH i) z)^(-σ/2))/2

/-- The part of the FCC site sum beyond the second shell. -/
def tailF (σ z : ℝ) : ℝ := (∑' i : Ix, if 3 ≤ qF i then (qF i*z^2)^(-σ/2) else 0)/2

/-- The part of the HCP site sum at squared length at least three in the unit crystal. -/
def tailH (σ : ℝ) (z : R2) : ℝ :=
  (∑' i : Ix, if 3 ≤ aH i + bH i then (ell (aH i) (bH i) z)^(-σ/2) else 0)/2

/-- Length of the shell that occurs in HCP and not in FCC. -/
def TT : ℝ := √(8/3)

/-- The ratio of that length to the next one, `√3`. -/
def th : ℝ := √(8/9)

/-- The pressure that balances both unit crystals. -/
def Pn (b s u : ℝ) : ℝ := √2*s*(b*(2+√2^(-(b*s))) - u*(2+√2^(-s)))

/-- The derivative of the balancing pressure in `u`. -/
def dP (s : ℝ) : ℝ := -(√2*s*(2+√2^(-s)))

/-- The value of `u` at which the balancing pressure vanishes. -/
def umax (b s : ℝ) : ℝ := b*(2+√2^(-(b*s)))/(2+√2^(-s))

/-- The leading value of `u` at the crossing of the two branches. -/
def lam (b s : ℝ) : ℝ := TT^(-((b-1)*s))

/-- The absolute envelope of the interaction at length `TT`. -/
def BB (b s u : ℝ) : ℝ := TT^(-(b*s)) + u*TT^(-s)

/-- Normalized FCC enthalpy. -/
def HF (b s u z : ℝ) : ℝ := Pn b s u*volF z + SF (b*s) z - u*SF s z

/-- Normalized HCP enthalpy. -/
def HH (b s u : ℝ) (z : R2) : ℝ := Pn b s u*volH z + SH (b*s) z - u*SH s z

/-- The derivative of the FCC enthalpy in `u`. -/
def KF (s z : ℝ) : ℝ := dP s*volF z - SF s z

/-- The derivative of the HCP enthalpy in `u`. -/
def KH (s : ℝ) (z : R2) : ℝ := dP s*volH z - SH s z

/-- The physical contact length that belongs to `u`. -/
def aa (b s u : ℝ) : ℝ := (u/b)^(1/((b-1)*s))

/-- The physical pressure that belongs to `u`. -/
def pp (b s u : ℝ) : ℝ := Pn b s u*(aa b s u)^(-(b*s)-3)

/-- A branch of box minimizers with its distance, saving and curvature bounds. -/
structure Good (b c C m s : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (one : E)
    (H : ℝ → E → ℝ) (zq : ℝ → E) : Prop where
  mem  : ∀ u ∈ Icc 0 (umax b s), zq u ∈ ball one (c/s)
  min  : ∀ u ∈ Icc 0 (umax b s), IsMinOn (H u) (closedBall one (c/s)) (zq u)
  near : ∀ u ∈ Icc 0 (umax b s), ‖zq u - one‖ ≤ C*BB b s u/s
  gain : ∀ u ∈ Icc 0 (umax b s), H u one - H u (zq u) ≤ C*BB b s u^2
  low  : ∀ u ∈ Icc 0 (umax b s), ∀ y ∈ closedBall one (c/s), ∀ e,
           m*s^2*‖e‖^2 ≤ fderiv ℝ (fderiv ℝ (H u)) y e e
  up   : ∀ u ∈ Icc 0 (umax b s), ∀ y ∈ closedBall one (c/s),
           ‖fderiv ℝ (fderiv ℝ (H u)) y‖ ≤ C*s^2

/-- First input: the physical pressure is a strictly decreasing map of `(0, umax]` onto `[0, ∞)`. -/
def IN1 (b : ℝ) : Prop := ∃ s₀ : ℝ, ∀ s ≥ s₀,
  StrictAntiOn (pp b s) (Ioc 0 (umax b s)) ∧ pp b s '' Ioc 0 (umax b s) = Ici 0

/-- Bounds of order zero, one and two for a tail `f` of the power `σ` at a point. -/
def TailBound (C s σ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (y : E) : Prop :=
  ContDiffAt ℝ 2 f y ∧ ‖f y‖ ≤ C*3^(-σ/2) ∧ ‖fderiv ℝ f y‖ ≤ C*s*3^(-σ/2) ∧
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C*s^2*3^(-σ/2)

/-- Second input: both site sums converge, and both tails are small to second order in the box. -/
def IN2 (b c : ℝ) : Prop :=
  (∀ σ : ℝ, 3 < σ → (∀ z : ℝ, 0 < z → Summable fun i : Ix => (qF i*z^2)^(-σ/2)) ∧
    ∀ z ∈ Adm, Summable fun i : Ix => (ell (aH i) (bH i) z)^(-σ/2)) ∧
  ∃ C s₀ : ℝ, ∀ s ≥ s₀, ∀ σ : ℝ, σ = s ∨ σ = b*s →
    (∀ y ∈ closedBall (1:ℝ) (c/s), TailBound C s σ (tailF σ) y) ∧
    ∀ y ∈ closedBall (1:R2) (c/s), TailBound C s σ (tailH σ) y

/-- Third input: both crystals have a branch of box minimizers with uniform bounds. -/
def IN3 (b : ℝ) : Prop := ∃ c C m s₀ : ℝ, 0 < c ∧ c ≤ 1/100 ∧ 0 < C ∧ 0 < m ∧ 3 < s₀ ∧
  ∀ s ≥ s₀, ∃ zF zH, Good b c C m s (1:ℝ) (HF b s) zF ∧ Good b c C m s (1:R2) (HH b s) zH

end Crystal.Pure
