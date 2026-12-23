-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Vector families with equal inner products differ by a linear isometry. -/

@[expose] public section
noncomputable section
open Module Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-- If two families have the same inner products and the first one spans, then a linear isometry
carries the first family to the second. -/
theorem gram_linearIsometry {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) (hs : Submodule.span ℝ (range v) = ⊤) :
    ∃ ρ : E →ₗᵢ[ℝ] F, ∀ i, ρ (v i) = w i := by
  let T : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ v
  let T' : (ι →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ w
  have hnorm : ∀ c, ‖T c‖ = ‖T' c‖ := by
    intro c
    have h1 : ⟪T c, T c⟫_ℝ = ⟪T' c, T' c⟫_ℝ := by
      simp only [T, T', Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hrange : LinearMap.range T = ⊤ := by
    rw [← hs]; exact Finsupp.range_linearCombination ℝ
  obtain ⟨s, hs'⟩ := T.exists_rightInverse_of_surjective hrange
  have hTs : ∀ x, T (s x) = x := fun x => LinearMap.congr_fun hs' x
  have hT' : ∀ c, T' (s (T c)) = T' c := by
    intro c
    have h1 : ‖T' (s (T c) - c)‖ = 0 := by
      rw [← hnorm, map_sub, hTs, sub_self, norm_zero]
    rw [norm_eq_zero, map_sub, sub_eq_zero] at h1
    exact h1
  refine ⟨⟨T' ∘ₗ s, fun x => ?_⟩, fun i => ?_⟩
  · rw [LinearMap.comp_apply, ← hnorm, hTs]
  · have h1 : T (Finsupp.single i 1) = v i := by
      simp only [T, Finsupp.linearCombination_single, one_smul]
    have h2 : T' (Finsupp.single i 1) = w i := by
      simp only [T', Finsupp.linearCombination_single, one_smul]
    change T' (s (v i)) = w i
    rw [← h1, hT', h2]

/-- Two families in space with the same inner products, the first one spanning, differ by a linear
isometry of space onto itself. -/
theorem gram_isometry {ι : Type*} (v w : ι → E3)
    (h : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) (hs : Submodule.span ℝ (range v) = ⊤) :
    ∃ ρ : E3 ≃ₗᵢ[ℝ] E3, ∀ i, ρ (v i) = w i := by
  obtain ⟨ρ, hρ⟩ := gram_linearIsometry v w h hs
  exact ⟨ρ.toLinearIsometryEquiv rfl, fun i => by
    rw [LinearIsometry.coe_toLinearIsometryEquiv, hρ]⟩

end Crystal.Cells
