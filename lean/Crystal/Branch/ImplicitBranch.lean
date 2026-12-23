-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! Smooth dependence of a continuous branch of zeros on one real parameter. -/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Crystal.Branch

/-- A continuous branch `z(u)` of zeros of a `C^n` map with invertible partial derivative agrees
near `u₀` with a `C^n` function, and its derivative is the one of the implicit function theorem. -/
theorem implicit_branch {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ∞ω} {G : ℝ × E → F}
    {z : ℝ → E} {I : Set ℝ} {u₀ : ℝ} (hu : u₀ ∈ I) (hn : n ≠ 0)
    (hG : ContDiffAt ℝ n G (u₀, z u₀)) (L : E ≃L[ℝ] F)
    (hL : (L : E →L[ℝ] F) = fderiv ℝ G (u₀, z u₀) ∘L .inr ℝ ℝ E)
    (hz : ContinuousWithinAt z I u₀) (h0 : ∀ u ∈ I, G (u, z u) = 0) :
    (∃ ζ : ℝ → E, ContDiffAt ℝ n ζ u₀ ∧ ∀ᶠ u in 𝓝[I] u₀, z u = ζ u) ∧
      HasDerivWithinAt z (-(L.symm (fderiv ℝ G (u₀, z u₀) (1, 0)))) I u₀ := by
  have hinv : (fderiv ℝ G (u₀, z u₀) ∘L .inr ℝ ℝ E).IsInvertible := ⟨L, hL⟩
  have hev : ∀ᶠ u in 𝓝[I] u₀, z u = hG.implicitFunction hn hinv u := by
    have ht : Tendsto (fun u => (u, z u)) (𝓝[I] u₀) (𝓝 (u₀, z u₀)) :=
      continuousWithinAt_id.prodMk hz
    filter_upwards [ht.eventually (hG.eventually_apply_eq_iff_implicitFunction hn hinv),
      self_mem_nhdsWithin] with u h huI
    exact (h.mp (by rw [h0 u huI, h0 u₀ hu])).symm
  have hd : HasDerivAt (hG.implicitFunction hn hinv)
      (-(L.symm (fderiv ℝ G (u₀, z u₀) (1, 0)))) u₀ := by
    have h := (hG.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.hasDerivAt
    rw [← hL, ContinuousLinearMap.inverse_equiv] at h
    simpa using h
  exact ⟨⟨_, hG.contDiffAt_implicitFunction hn hinv, hev⟩,
    hd.hasDerivWithinAt.congr_of_eventuallyEq hev
      (hG.implicitFunction_apply_self hn hinv).symm⟩

/-- In finite dimension, a bilinear form that is bounded below by a positive multiple of the
squared norm gives an isomorphism onto the dual space. -/
theorem coercive_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) {m : ℝ} (hm : 0 < m)
    (hB : ∀ e, m * ‖e‖ ^ 2 ≤ B e e) :
    ∃ L : E ≃L[ℝ] (E →L[ℝ] ℝ), (L : E →L[ℝ] E →L[ℝ] ℝ) = B := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : B e = 0 := he
    have h2 := hB e
    rw [h1, zero_apply] at h2
    have h3 : ‖e‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] E →L[ℝ] ℝ) hinj
    hdim).toContinuousLinearEquiv, ?_⟩
  ext e v
  rfl

end Crystal.Branch
