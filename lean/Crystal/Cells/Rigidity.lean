-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.LinearRigidity

/-! The nonlinear rigidity estimate: nearly equal edge lengths give nearly congruent frameworks. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-- The difference of two squared lengths as an inner product of sum and difference. -/
theorem inner_add_sub_eq (a b : E3) : ⟪a + b, a - b⟫_ℝ = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm a b]
  ring

/-- Adding a multiple of the image under a skew operator lengthens a vector by Pythagoras. -/
theorem Skew.norm_add_smul_sq {S : E3 →L[ℝ] E3} (hS : Skew S) (c : ℝ) (x : E3) :
    ‖x + c • S x‖ ^ 2 = ‖x‖ ^ 2 + c ^ 2 * ‖S x‖ ^ 2 := by
  have h1 : ⟪x, S x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hS x
  rw [norm_add_sq_real, real_inner_smul_right, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The Cayley transform of a skew operator `S`: an isometry `Q` with
`(1 - S/2) Q = 1 + S/2`, where `1 - S/2` is invertible and does not shorten vectors. -/
theorem exists_cayley {S : E3 →L[ℝ] E3} (hS : Skew S) :
    ∃ (J : E3 ≃ₗ[ℝ] E3) (Q : E3 ≃ₗᵢ[ℝ] E3), (∀ x, J x = x - (1 / 2 : ℝ) • S x) ∧
      (∀ x, J (Q x) = x + (1 / 2 : ℝ) • S x) ∧ ∀ x, ‖x‖ ≤ ‖J x‖ := by
  let f : E3 →ₗ[ℝ] E3 := LinearMap.id - (1 / 2 : ℝ) • (S : E3 →ₗ[ℝ] E3)
  let g : E3 →ₗ[ℝ] E3 := LinearMap.id + (1 / 2 : ℝ) • (S : E3 →ₗ[ℝ] E3)
  have hf : ∀ x, f x = x - (1 / 2 : ℝ) • S x := fun x => rfl
  have hg : ∀ x, g x = x + (1 / 2 : ℝ) • S x := fun x => rfl
  have hf2 : ∀ x, ‖f x‖ ^ 2 = ‖x‖ ^ 2 + 1 / 4 * ‖S x‖ ^ 2 := by
    intro x
    have h1 : f x = x + (-(1 / 2) : ℝ) • S x := by rw [hf, neg_smul, sub_eq_add_neg]
    rw [h1, hS.norm_add_smul_sq]; norm_num
  have hg2 : ∀ x, ‖g x‖ ^ 2 = ‖x‖ ^ 2 + 1 / 4 * ‖S x‖ ^ 2 := by
    intro x
    rw [hg, hS.norm_add_smul_sq]; norm_num
  have hle : ∀ x, ‖x‖ ≤ ‖f x‖ := by
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hf2]
    nlinarith [sq_nonneg ‖S x‖]
  have hfg : ∀ x, ‖g x‖ = ‖f x‖ := fun x =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hf2, hg2])
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    have h1 := hle x
    rw [hx, norm_zero] at h1
    exact norm_le_zero_iff.mp h1
  let J : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofInjectiveEndo f hinj
  have hJ : ∀ x, J x = f x := fun x => rfl
  have hJs : ∀ x, f (J.symm x) = x := fun x => J.apply_symm_apply x
  let Q₀ : E3 →ₗᵢ[ℝ] E3 := ⟨g ∘ₗ (J.symm : E3 →ₗ[ℝ] E3), fun x => by
    change ‖g (J.symm x)‖ = ‖x‖
    rw [hfg, hJs]⟩
  have hQ₀ : ∀ x, Q₀ x = g (J.symm x) := fun x => rfl
  refine ⟨J, Q₀.toLinearIsometryEquiv rfl, hf, fun x => ?_, hle⟩
  rw [LinearIsometry.coe_toLinearIsometryEquiv, hQ₀, hJ]
  have h1 : f (g (J.symm x)) = g (f (J.symm x)) := by
    simp only [hf, hg, map_add, map_sub, map_smul]
    module
  rw [h1, hJs, hg]

variable {ι : Type*} [Fintype ι]

/-- Rigidity. Two frameworks near an infinitesimally rigid one whose edge lengths differ by at
most `E` are congruent up to a vertex error `C * E`. -/
theorem rigidity {A : Set (ι × ι)} {q₀ : ι → E3} (hr : InfRigid A q₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ p q : ι → E3, (∀ i, dist (p i) (q₀ i) ≤ ε₀) →
      (∀ i, dist (q i) (q₀ i) ≤ ε₀) → ∀ E ≥ 0,
      (∀ e ∈ A, |dist (p e.1) (p e.2) - dist (q e.1) (q e.2)| ≤ E) →
      ∃ g : E3 ≃ᵢ E3, ∀ i, dist (p i) (g (q i)) ≤ C * E := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, hlin⟩ := linear_rigidity hr
  have hMpos : 0 < 2 * ‖q₀‖ + 2 * ε₀ := by positivity
  refine ⟨ε₀, hε₀, C₁ * (2 * ‖q₀‖ + 2 * ε₀), by positivity, ?_⟩
  intro p q hp hq E hE hlen
  -- edges of nearby frameworks are bounded
  have hdiam : ∀ x : ι → E3, (∀ i, dist (x i) (q₀ i) ≤ ε₀) → ∀ i j,
      dist (x i) (x j) ≤ 2 * ‖q₀‖ + 2 * ε₀ := by
    intro x hx i j
    have h1 := dist_triangle4 (x i) (q₀ i) (q₀ j) (x j)
    have h2 := hx i
    have h3 := hx j
    rw [dist_comm] at h3
    have h4 : dist (q₀ i) (q₀ j) ≤ ‖q₀‖ + ‖q₀‖ := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm q₀ i) (norm_le_pi_norm q₀ j))
    linarith
  -- the midpoint framework
  have hm : ∀ i, dist ((1 / 2 : ℝ) • (p i + q i)) (q₀ i) ≤ ε₀ := by
    intro i
    have h1 : (1 / 2 : ℝ) • (p i + q i) - q₀ i
        = (1 / 2 : ℝ) • ((p i - q₀ i) + (q i - q₀ i)) := by module
    have h2 := norm_add_le (p i - q₀ i) (q i - q₀ i)
    have h3 := hp i
    have h4 := hq i
    rw [dist_eq_norm] at h3 h4
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hrate : ∀ e ∈ A, |⟪(1 / 2 : ℝ) • (p e.1 + q e.1) - (1 / 2 : ℝ) • (p e.2 + q e.2),
      (p e.1 - q e.1) - (p e.2 - q e.2)⟫_ℝ| ≤ (2 * ‖q₀‖ + 2 * ε₀) * E := by
    intro e he
    have h1 : (1 / 2 : ℝ) • (p e.1 + q e.1) - (1 / 2 : ℝ) • (p e.2 + q e.2)
        = (1 / 2 : ℝ) • ((p e.1 - p e.2) + (q e.1 - q e.2)) := by module
    have h2 : (p e.1 - q e.1) - (p e.2 - q e.2) = (p e.1 - p e.2) - (q e.1 - q e.2) := by abel
    have h3 : ⟪(p e.1 - p e.2) + (q e.1 - q e.2), (p e.1 - p e.2) - (q e.1 - q e.2)⟫_ℝ
        = (dist (p e.1) (p e.2) - dist (q e.1) (q e.2))
          * (dist (p e.1) (p e.2) + dist (q e.1) (q e.2)) := by
      rw [dist_eq_norm, dist_eq_norm, inner_add_sub_eq]
    have h4 := hdiam p hp e.1 e.2
    have h5 := hdiam q hq e.1 e.2
    have h6 := hlen e he
    have h7 : 0 ≤ dist (p e.1) (p e.2) + dist (q e.1) (q e.2) := by positivity
    rw [h1, h2, real_inner_smul_left, h3, abs_mul, abs_mul, abs_of_nonneg h7,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h8 := mul_le_mul h6 (add_le_add h4 h5) h7 hE
    linarith
  obtain ⟨S, hS, t, ht⟩ := hlin (fun i => (1 / 2 : ℝ) • (p i + q i)) hm (fun i => p i - q i)
    ((2 * ‖q₀‖ + 2 * ε₀) * E) (by positivity) hrate
  obtain ⟨J, Q, hJ, hJQ, hJn⟩ := exists_cayley hS
  refine ⟨Q.toIsometryEquiv.trans (IsometryEquiv.addRight (J.symm t)), fun i => ?_⟩
  change dist (p i) (Q (q i) + J.symm t) ≤ _
  rw [dist_eq_norm]
  refine (hJn _).trans ?_
  have h1 : J (p i - (Q (q i) + J.symm t))
      = p i - q i - S ((1 / 2 : ℝ) • (p i + q i)) - t := by
    rw [map_sub, map_add, hJQ, J.apply_symm_apply, hJ, map_smul, map_add]
    module
  rw [h1, mul_assoc]
  exact ht i

end Crystal.Cells
