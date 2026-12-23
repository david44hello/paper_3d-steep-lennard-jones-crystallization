-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Representation
public import Crystal.Paths.FirstOrder
public import Crystal.Paths.Cover

/-! Long pairs: the labelling of a large graph ball, the size of its displacements, and the length
of a long pair to first order in the contact lengths. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ κ CS CI E Λ D : ℝ} {X : Set E3} {g₀ : E3 ≃ᵢ E3} {n m : ℕ}
  {i₀ k y : Ix} {φ₀ Ψ : Ix → E3}

/-- The estimates for all pairs at distance at most `Λ D`. The coefficients `β` depend on the
crystal and on `D` only. They are symmetric in the two labels of a contact, invariant under the
space group, supported on the contacts of a graph ball, and have absolute sum at most `C D²`.
Whenever a point set has charts of strain at most `E ≤ c / D³` around all its points in the ball of
radius `C₁ D` about the centre of a chart, one labelling of the graph ball of radius `⌈C₂ D⌉` covers
both metric balls of radius `Λ D`, its displacements are at most `C D² E`, and every long pair at
the root satisfies the first-order formula up to `C D⁶ E²`. -/
def LongPairs (q : Cr) (z : ℝ × ℝ) (τ CS Λ C₁ C₂ c C : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ β : Ix → Ix → Ix → Ix → ℝ,
    (∀ x y k l, β x y k l = β x y l k) ∧
    (∀ π ∈ Sym q, ∀ x y k l, β (π x) (π y) (π k) (π l) = β x y k l) ∧
    (∀ x y, y ≠ x → dist (pt q z x) (pt q z y) ≤ Λ * D →
      Feas q z ⌈C₂ * D⌉₊ (C * D ^ 2) x y (β x y)) ∧
    ∀ (X : Set E3) (E : ℝ) (i₀ : Ix) (φ₀ : Ix → E3), 0 ≤ E → E ≤ c / D ^ 3 →
      IsChart q z X τ E i₀ φ₀ → (∀ y ∈ X, dist y (φ₀ i₀) ≤ C₁ * D → GoodAt q z X τ E y) →
      ∃ (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3), Labelled q z X τ E CS i₀ ⌈C₂ * D⌉₊ φ₀ Ψ g₀ ∧
        (∀ k, dist (pt q z i₀) (pt q z k) ≤ Λ * D → k ∈ B q i₀ ⌈C₂ * D⌉₊) ∧
        (∀ y ∈ X, dist y (φ₀ i₀) ≤ Λ * D → ∃ k ∈ B q i₀ ⌈C₂ * D⌉₊, Ψ k = y) ∧
        (∀ j ∈ B q i₀ ⌈C₂ * D⌉₊, dist (Ψ j) (g₀ (pt q z j)) ≤ C * D ^ 2 * E) ∧
        ∀ y, y ≠ i₀ → dist (pt q z i₀) (pt q z y) ≤ Λ * D →
          |dist (Ψ y) (Ψ i₀) - dist (pt q z y) (pt q z i₀) - ∑ e ∈ EP q i₀ ⌈C₂ * D⌉₊,
              β i₀ y e.1 e.2 * (dist (Ψ e.1) (Ψ e.2) - dist (pt q z e.1) (pt q z e.2))|
            ≤ C * D ^ 6 * E ^ 2

/-- The numbers of steps `⌈10 t⌉` and `⌈14 t⌉` for `t ≥ 1`. -/
theorem step_numbers {t : ℝ} (ht : 1 ≤ t) :
    t < 1 + (⌈10 * t⌉₊ : ℝ) / 10 ∧ ⌈10 * t⌉₊ + 1 + 2 ≤ ⌈14 * t⌉₊ ∧
      ((⌈10 * t⌉₊ + 1 : ℕ) : ℝ) ≤ 12 * t ∧ (⌈14 * t⌉₊ : ℝ) ≤ 15 * t := by
  have h1 := Nat.le_ceil (10 * t)
  have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 10 * t)
  have h3 := Nat.le_ceil (14 * t)
  have h4 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 14 * t)
  refine ⟨by linarith, ?_, by push_cast; linarith, by linarith⟩
  have h5 : ((⌈10 * t⌉₊ + 1 + 2 : ℕ) : ℝ) ≤ (⌈14 * t⌉₊ : ℝ) := by push_cast; linarith
  exact_mod_cast h5

/-- The bound for the strain makes the displacements in the labelled ball small. -/
theorem small_of_strain (hCS : 1 ≤ CS) (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hEc : E ≤ 1 / (1040400 * CS * Λ ^ 2) / D ^ 3) (hm : (m : ℝ) ≤ 15 * (Λ * D)) :
    72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50 := by
  have hD3 : 0 < D ^ 3 := by positivity
  have hP : 0 < 1040400 * CS * Λ ^ 2 := by positivity
  have h1 : E * D ^ 3 ≤ 1 / (1040400 * CS * Λ ^ 2) := (le_div_iff₀ hD3).mp hEc
  have h2 : E * D ^ 2 ≤ E * D ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by norm_num)) hE
  have h3 : E * D ^ 2 * (1040400 * CS * Λ ^ 2) ≤ 1 := (le_div_iff₀ hP).mp (h2.trans h1)
  have h4 : 1 ≤ Λ * D := by nlinarith
  have h5 : ((m : ℝ) + 2) ^ 2 ≤ (17 * (Λ * D)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h6 : 72 * CS * (m + 2) ^ 2 * E ≤ 72 * CS * (17 * (Λ * D)) ^ 2 * E := by gcongr
  nlinarith

/-- For every `Λ ≥ 1` there are constants that depend only on `Λ` and on the two rigidity constants
and make the long-pair estimates hold in every crystal with these rigidity constants. -/
theorem exists_longPairs (hCS : 1 ≤ CS) (hCI : 1 ≤ CI) (hΛ : 1 ≤ Λ) :
    ∃ C₁ C₂ c C : ℝ, 1 < C₂ ∧ C₂ < C₁ ∧ 0 < c ∧ 0 < C ∧ ∀ (q : Cr) (z : ℝ × ℝ) (τ : ℝ),
      Ctx q z τ CS → RigInf q z CI → Step q z → LongPairs q z τ CS Λ C₁ C₂ c C := by
  have hCS0 : 0 < CS := by linarith
  have hCI0 : 0 < CI := by linarith
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨17 * Λ, 14 * Λ, 1 / (1040400 * CS * Λ ^ 2),
    16200 * CS * Λ ^ 2 + 3888 * CI * Λ ^ 2 + 2200000000000 * CS ^ 2 * CI * Λ ^ 6,
    by linarith, by linarith, by positivity, by positivity, fun q z τ hc hI hs D hD => ?_⟩
  have hD0 : 0 < D := by linarith
  have ht : 1 ≤ Λ * D := by nlinarith
  obtain ⟨hcov, hNm, hN, hm⟩ := step_numbers ht
  rw [mul_assoc 14 Λ D]
  set n := ⌈10 * (Λ * D)⌉₊
  set m := ⌈14 * (Λ * D)⌉₊
  have hnm : n + 1 ≤ m := by omega
  have hK : 27 * CI * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 3888 * CI * Λ ^ 2 * D ^ 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (12 * (Λ * D)) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
    calc 27 * CI * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 27 * CI * (12 * (Λ * D)) ^ 2 := by gcongr
      _ = 3888 * CI * Λ ^ 2 * D ^ 2 := by ring
  have hlab : ∀ x k, dist (pt q z x) (pt q z k) ≤ Λ * D → k ∈ B q x (n + 1) := fun x k hk =>
    cover_ref hc.adm hs (hk.trans_lt hcov)
  obtain ⟨β, hβ, -, hβs, hβi⟩ := coefficients (N := n + 1) hc.adm fun x y hne hy =>
    exists_feas hc.adm hI hCI0.le hy hne
  have hfeas : ∀ x y, y ≠ x → dist (pt q z x) (pt q z y) ≤ Λ * D →
      Feas q z m (3888 * CI * Λ ^ 2 * D ^ 2) x y (β x y) := fun x y hne hd =>
    (hβ x y hne (hlab x y hd)).mono hNm hK
  have hT1 : 0 ≤ 16200 * CS * Λ ^ 2 := by positivity
  have hT2 : 0 ≤ 3888 * CI * Λ ^ 2 := by positivity
  have hT3 : 0 ≤ 2200000000000 * CS ^ 2 * CI * Λ ^ 6 := by positivity
  refine ⟨β, hβs, hβi, fun x y hne hd => (hfeas x y hne hd).mono le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    fun X E i₀ φ₀ hE hEc h0 hR => ?_⟩
  have hH := small_of_strain hCS hΛ hD hE hEc hm
  obtain ⟨Ψ, g₀, hL⟩ := labelling hc hE hH h0 fun y hy hd =>
    hR y hy (hd.trans (by linarith))
  have hdisp : ∀ j ∈ B q i₀ m, dist (Ψ j) (g₀ (pt q z j)) ≤ 16200 * CS * Λ ^ 2 * D ^ 2 * E :=
    fun j hj => by
      refine (hL.close m (by omega) j hj).trans ?_
      have h1 : (m : ℝ) ^ 2 ≤ (15 * (Λ * D)) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
      calc 72 * CS * (m : ℝ) ^ 2 * E ≤ 72 * CS * (15 * (Λ * D)) ^ 2 * E := by gcongr
        _ = 16200 * CS * Λ ^ 2 * D ^ 2 * E := by ring
  refine ⟨Ψ, g₀, hL, fun k hk => B_mono q i₀ hnm (hlab i₀ k hk), fun y hy hd => ?_,
    fun j hj => (hdisp j hj).trans ?_, fun y hne hd => ?_⟩
  · obtain ⟨k, hk, he⟩ := cover_act hCS0.le hE hH hL hs (by omega : n ≤ m) hy (hd.trans_lt hcov)
    exact ⟨k, B_mono q i₀ hnm hk, he⟩
  · rw [mul_assoc _ (D ^ 2) E, mul_assoc _ (D ^ 2) E]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (first_order hc.adm hdisp (hfeas i₀ y hne hd) le_rfl
      (B_mono q i₀ hnm (hlab i₀ y hd)) hne).trans ?_
    have h1 : 1 ≤ CI * Λ ^ 2 * D ^ 2 := by
      have a1 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
      have a2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCI a1) a2
    calc 2.1 * (16200 * CS * Λ ^ 2 * D ^ 2 * E) ^ 2 * (1 + 3888 * CI * Λ ^ 2 * D ^ 2)
        ≤ 2.1 * (16200 * CS * Λ ^ 2 * D ^ 2 * E) ^ 2 * (3889 * (CI * Λ ^ 2 * D ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2143321236000 * (CS ^ 2 * CI * Λ ^ 6 * (D ^ 6 * E ^ 2)) := by ring
      _ ≤ 2200000000000 * (CS ^ 2 * CI * Λ ^ 6 * (D ^ 6 * E ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2200000000000 * CS ^ 2 * CI * Λ ^ 6 * (D ^ 6 * E ^ 2) := by ring
      _ ≤ _ := by
          rw [mul_assoc _ (D ^ 6) (E ^ 2)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Long pairs in the pure crystals: if the rigidity, the greedy step and the extension of star
congruences hold for all spacings within `κ` of `1`, then for every `Λ ≥ 1` the long-pair estimates
hold for all these spacings with the same constants. -/
theorem long_pairs (hτ : 0 ≤ τ ∧ τ ≤ 1 / 200) (hκ : κ ≤ 1 / 1000) (hCS : 1 ≤ CS) (hCI : 1 ≤ CI)
    (hS : ∀ q z, Adz q κ z → Rig q z τ CS ∧ RigInf q z CI ∧ Step q z) (hX : ∀ q, StarExt q)
    (hΛ : 1 ≤ Λ) :
    ∃ C₁ C₂ c C : ℝ, 1 < C₂ ∧ C₂ < C₁ ∧ 0 < c ∧ 0 < C ∧ ∀ q z, Adz q κ z →
      LongPairs q z τ CS Λ C₁ C₂ c C := by
  obtain ⟨C₁, C₂, c, C, h1, h2, h3, h4, h⟩ := exists_longPairs hCS hCI hΛ
  refine ⟨C₁, C₂, c, C, h1, h2, h3, h4, fun q z hz => ?_⟩
  obtain ⟨hR, hI, hs⟩ := hS q z hz
  exact h q z τ ⟨⟨hz.1.trans hκ, hz.2.1.trans hκ, hz.2.2⟩, hτ.1, hτ.2, hCS, hR, hX q⟩ hI hs

end Crystal.Paths
