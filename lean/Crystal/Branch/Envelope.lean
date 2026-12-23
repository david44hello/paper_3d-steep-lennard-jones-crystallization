-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! The derivative of an optimized value with respect to a parameter that enters affinely. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Crystal.Branch

/-- If the increments of `g` at `u₀` lie between `(u - u₀) k(u)` and `(u - u₀) k(u₀)`, and `k` is
continuous within `I` at `u₀`, then `g` has derivative `k(u₀)` within `I` at `u₀`. -/
theorem envelope {g k : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ} (hk : ContinuousWithinAt k I u₀)
    (h : ∀ᶠ u in 𝓝[I] u₀, (u - u₀) * k u ≤ g u - g u₀ ∧ g u - g u₀ ≤ (u - u₀) * k u₀) :
    HasDerivWithinAt g (k u₀) I u₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h, Metric.tendsto_nhds.mp hk ε hε] with u h1 h2
  rw [Real.dist_eq] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h3 : |g u - g u₀ - (u - u₀) * k u₀| ≤ |u - u₀| * |k u - k u₀| := by
    rw [← abs_mul, abs_le]
    constructor
    · linarith [neg_abs_le ((u - u₀) * (k u - k u₀)), mul_sub (u - u₀) (k u) (k u₀)]
    · linarith [abs_nonneg ((u - u₀) * (k u - k u₀))]
  calc _ ≤ |u - u₀| * |k u - k u₀| := h3
    _ ≤ |u - u₀| * ε := mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
    _ = ε * |u - u₀| := mul_comm _ _

/-- If `z(u)` minimizes `H₀ + u K` on a fixed set, then the increment of the minimal value between
two parameters lies between the two values of `K` at the minimizers, times the parameter step. -/
theorem sandwich {α : Type*} {H₀ K : α → ℝ} {Q : Set α} {z : ℝ → α} {I : Set ℝ}
    (hmin : ∀ u ∈ I, z u ∈ Q ∧ IsMinOn (fun y => H₀ y + u * K y) Q (z u)) :
    ∀ u ∈ I, ∀ u' ∈ I,
      (u' - u) * K (z u') ≤ (H₀ (z u') + u' * K (z u')) - (H₀ (z u) + u * K (z u)) ∧
      (H₀ (z u') + u' * K (z u')) - (H₀ (z u) + u * K (z u)) ≤ (u' - u) * K (z u) := by
  intro u hu u' hu'
  have h1 := isMinOn_iff.mp (hmin u hu).2 (z u') (hmin u' hu').1
  have h2 := isMinOn_iff.mp (hmin u' hu').2 (z u) (hmin u hu).1
  constructor <;> linarith

/-- The minimal value of `H₀ + u K` on a fixed set has derivative `K(z(u₀))` in the parameter,
if `K` is continuous along the minimizers `z(u)`. -/
theorem envelope_min {α : Type*} {H₀ K : α → ℝ} {Q : Set α} {z : ℝ → α} {I : Set ℝ} {u₀ : ℝ}
    (hu : u₀ ∈ I) (hmin : ∀ u ∈ I, z u ∈ Q ∧ IsMinOn (fun y => H₀ y + u * K y) Q (z u))
    (hK : ContinuousWithinAt (fun u => K (z u)) I u₀) :
    HasDerivWithinAt (fun u => H₀ (z u) + u * K (z u)) (K (z u₀)) I u₀ :=
  envelope (g := fun u => H₀ (z u) + u * K (z u)) (k := fun u => K (z u)) hK
    (eventually_mem_nhdsWithin.mono fun u h => sandwich hmin u₀ hu u h)

/-- For two families of minimal values, the increment of their difference is bounded below by the
difference of the two functions `K` at opposite ends of the parameter interval. -/
theorem envelope_gap {α β : Type*} {H₀ K : α → ℝ} {Q : Set α} {z : ℝ → α}
    {H₀' K' : β → ℝ} {Q' : Set β} {z' : ℝ → β} {I : Set ℝ}
    (hmin : ∀ u ∈ I, z u ∈ Q ∧ IsMinOn (fun y => H₀ y + u * K y) Q (z u))
    (hmin' : ∀ u ∈ I, z' u ∈ Q' ∧ IsMinOn (fun y => H₀' y + u * K' y) Q' (z' u))
    {u₁ u₂ : ℝ} (h1 : u₁ ∈ I) (h2 : u₂ ∈ I) :
    (u₂ - u₁) * (K (z u₂) - K' (z' u₁)) ≤
      ((H₀ (z u₂) + u₂ * K (z u₂)) - (H₀' (z' u₂) + u₂ * K' (z' u₂)))
      - ((H₀ (z u₁) + u₁ * K (z u₁)) - (H₀' (z' u₁) + u₁ * K' (z' u₁))) := by
  have h3 := (sandwich hmin u₁ h1 u₂ h2).1
  have h4 := (sandwich hmin' u₁ h1 u₂ h2).2
  rw [mul_sub]
  linarith

end Crystal.Branch
