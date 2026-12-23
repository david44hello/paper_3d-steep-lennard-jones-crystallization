-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.FluxShares
import Mathlib

/-!
# Uniform bounds for the weights and the transfers

Cells lie in balls of fixed radius, the number of simplices at a vertex is bounded, and every
share is bounded. No published fact about the score is used.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The number of simplices at a vertex is bounded. -/
theorem simplices_card : ∃ N : ℕ, ∀ Λ, Saturated (double Λ) → ∀ i, ∀ F : Finset (Finset Point),
    ↑F ⊆ simplices Λ i → F.card ≤ N := by
  obtain ⟨N, hN⟩ := occupancy (Real.sqrt 8)
  refine ⟨2 ^ N, fun Λ sat i F hF => ?_⟩
  have fin := sat.1.finite ((2:ℝ) • i) (Real.sqrt 8)
  have few : fin.toFinset.card ≤ N := by
    have inj : Function.Injective fun x : Point => x - (2:ℝ) • i := sub_left_injective
    rw [← Finset.card_image_of_injective _ inj]
    refine hN _ ?_ ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [← dist_eq_norm]
      exact (fin.mem_toFinset.mp hy).2
    · intro x hx y hy near
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      rw [dist_sub_right] at near
      rw [sat.1 x' (fin.mem_toFinset.mp hx').1 y' (fin.mem_toFinset.mp hy').1 near]
  have sub : F ⊆ fin.toFinset.powerset := by
    intro S hS
    have mem := hF hS
    have b := QSystem.basic mem.1
    rw [Finset.mem_powerset]
    exact fun v hv => fin.mem_toFinset.mpr ⟨b.1 hv, b.2.2 v hv _ mem.2⟩
  calc F.card ≤ fin.toFinset.powerset.card := Finset.card_le_card sub
    _ = 2 ^ fin.toFinset.card := Finset.card_powerset _
    _ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos few

/-- A sum over simplices at a vertex is bounded by the bound for one term. -/
theorem sum_simplices_bound {N : ℕ} (count : ∀ Λ, Saturated (double Λ) → ∀ i,
      ∀ F : Finset (Finset Point), ↑F ⊆ simplices Λ i → F.card ≤ N) {Λ : Set Point}
    (sat : Saturated (double Λ)) {i : Point} {A : Set (Finset Point)} (sub : A ⊆ simplices Λ i)
    {f : Finset Point → ℝ} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ S ∈ A, |f S| ≤ B) :
    |∑ᶠ S ∈ A, f S| ≤ N * B := by
  have fin := (simplices_finite sat i).subset sub
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul fin.toFinset (fun S => |f S|) B
    fun S hS => bound S (fin.mem_toFinset.mp hS)
  rw [nsmul_eq_mul] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hB)
  exact_mod_cast count Λ sat i fin.toFinset (by rwa [Set.Finite.coe_toFinset])

/-- The weights and transfers are bounded uniformly. -/
theorem bounded : ∃ W : ℝ, ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
    weight Λ i ≤ W ∧ ∀ h ∈ Λ, |flux Λ i h| ≤ W := by
  obtain ⟨B, hB, transfer⟩ := transfer_bounded
  obtain ⟨N, count⟩ := simplices_card
  let V : ℝ := volume.real (Metric.closedBall (0 : Point) (Real.sqrt 3))
  have hV : 0 ≤ V := measureReal_nonneg
  have hN : 0 ≤ (N:ℝ) * B := by positivity
  refine ⟨2 * V + N * B, fun Λ sat i _ => ?_⟩
  have cell (j : Point) : volume.real (modified Λ j) ≤ V := by
    refine le_of_le_of_eq ?_ (ball_volume j (Real.sqrt 3))
    exact measureReal_mono (modified_bounded Λ j) measure_closedBall_lt_top.ne
  have part (j k : Point) : 0 ≤ reassigned Λ j k ∧ reassigned Λ j k ≤ V := by
    refine ⟨measureReal_nonneg, (measureReal_mono Set.inter_subset_right ?_).trans (cell k)⟩
    exact measure_ne_top_of_subset (modified_bounded Λ k) measure_closedBall_lt_top.ne
  have one {j : Point} {S : Finset Point} (hS : S ∈ simplices Λ j) : |share Λ S j| ≤ B / 8 := by
    unfold share
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    exact div_le_div_of_nonneg_right (transfer _ sat.1 S hS.1 _ hS.2) (by norm_num)
  constructor
  · have sum : |∑ᶠ S ∈ simplices Λ i, share Λ S i| ≤ N * (B / 8) :=
      sum_simplices_bound count sat subset_rfl (by positivity) fun S hS => one hS
    have eq : weight Λ i = cellVolume Λ i + (∑ᶠ S ∈ simplices Λ i, share Λ S i) -
        1 / Real.sqrt 2 := rfl
    have root : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rw [eq, ← modified_volume]
    linarith only [cell i, (abs_le.mp sum).2, root, hN, hV]
  · intro h _
    unfold flux
    split_ifs
    · rw [abs_zero]
      positivity
    · have sum : |∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)| ≤
          N * (B / 4) := by
        refine sum_simplices_bound count sat Set.inter_subset_left (by positivity) fun S hS => ?_
        have h₁ := abs_le.mp (one hS.1)
        have h₂ := abs_le.mp (one hS.2)
        rw [abs_le]
        constructor
        · linarith only [h₁.1, h₂.2]
        · linarith only [h₁.2, h₂.1]
      have p₁ := part h i
      have p₂ := part i h
      rw [abs_le] at sum ⊢
      constructor
      · linarith only [sum.1, p₁.1, p₂.2, hN, hV]
      · linarith only [sum.2, p₁.2, p₂.1, hN, hV]

end Crystal.Volume
