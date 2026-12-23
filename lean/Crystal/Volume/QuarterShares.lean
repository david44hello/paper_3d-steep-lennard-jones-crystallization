-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuarterShape
public import Crystal.Volume.QuarterTransfer
import Mathlib

/-!
# Transfers inside quarters of octahedra of an accurate patch

In an accurate patch the edges of a strict quarter differ from those of the ideal quarter by at
most a multiple of the excess of the contacts, and so do its transfers from zero.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales
open scoped Classical

/-- Item (1) before Lemma 5.2 for the quarters of octahedra. -/
theorem quarter_shares (ang : SolidAngle) (bal : TransferBalance) (quarter : QuarterBound) :
    ∃ r₀ : ℝ, ∃ ε₀ > 0, ∃ C : ℝ, ∀ r ε : ℝ, r₀ ≤ r → ε ≤ ε₀ → ∀ Λ,
      Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε → ∀ S ∈ simplices Λ i,
        StrictQuarter (double Λ) S → |share Λ S i| ≤ C * excess Λ i r := by
  obtain ⟨K, hK, ε₁, hε₁, bound⟩ := quarter_transfer ang bal quarter
  refine ⟨3, min (ε₁ / 100) (1 / 200), lt_min (by positivity) (by norm_num), 50 * K / 8,
    fun r ε hr hε Λ sat i hi acc S hS strict => ?_⟩
  have hε' : ε ≤ ε₁ / 100 := hε.trans (min_le_left _ _)
  have hε'' : ε ≤ 1 / 200 := hε.trans (min_le_right _ _)
  obtain ⟨system, center⟩ := hS
  obtain ⟨a₂, b₂, along⟩ := id strict
  obtain ⟨p₂, q₂, rfl⟩ := quarter_vertices along
  obtain ⟨sub, card, diam⟩ := QSystem.basic system
  have half (x : Point) : ∃ x', x = (2 : ℝ) • x' :=
    ⟨(2 : ℝ)⁻¹ • x, (smul_inv_smul₀ (two_ne_zero' ℝ) x).symm⟩
  obtain ⟨a, rfl⟩ := half a₂
  obtain ⟨b, rfl⟩ := half b₂
  obtain ⟨p, rfl⟩ := half p₂
  obtain ⟨q, rfl⟩ := half q₂
  obtain ⟨-, -, -, -, long, short⟩ := along
  obtain ⟨ab, ap, aq, bp, bq, pq⟩ := card_four card
  have scale (x y : Point) : dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
    rw [dist_smul₀, Real.norm_ofNat]
  have root : Real.sqrt 8 = 2 * Real.sqrt 2 := sqrt_eight_eq
  have ma : (2 : ℝ) • a ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point) := by simp
  have mb : (2 : ℝ) • b ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point) := by simp
  have mp : (2 : ℝ) • p ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point) := by simp
  have mq : (2 : ℝ) • q ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point) := by simp
  have member {x : Point} (hx : (2 : ℝ) • x ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point)) :
      x ∈ Λ ∧ dist x i ≤ Real.sqrt 2 := by
    obtain ⟨z, hz, eq⟩ := sub hx
    refine ⟨by rwa [← smul_right_injective Point (two_ne_zero' ℝ) eq], ?_⟩
    have := diam _ hx _ center
    rw [scale, root] at this
    linarith only [this]
  have edge {x y : Point} (hx : (2 : ℝ) • x ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point))
      (hy : (2 : ℝ) • y ∈
      ({(2 : ℝ) • a, (2 : ℝ) • b, (2 : ℝ) • p, (2 : ℝ) • q} : Finset Point))
      (ya : (2 : ℝ) • a ≠ (2 : ℝ) • y) (yb : (2 : ℝ) • b ≠ (2 : ℝ) • y) :
      dist x y ≤ 251 / 200 := by
    have other : ({(2 : ℝ) • x, (2 : ℝ) • y} : Finset Point) ≠ {(2 : ℝ) • a, (2 : ℝ) • b} := by
      intro eq
      have : (2 : ℝ) • y ∈ ({(2 : ℝ) • a, (2 : ℝ) • b} : Finset Point) := by simp [← eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (fun h => ya h.symm) (fun h => yb h.symm)
    have := short _ hx _ hy other
    rw [scale] at this
    unfold t₀ at this
    linarith only [this]
  obtain ⟨long₁, long₂⟩ := long
  rw [scale] at long₁ long₂
  rw [root] at long₂
  unfold t₀ at long₁
  have ne {x y : Point} (h : (2 : ℝ) • x ≠ (2 : ℝ) • y) : x ≠ y := fun eq => h (by rw [eq])
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := patch_quarter sat.1 hr hε'' acc (member ma).1 (member mb).1
    (member mp).1 (member mq).1 (member ma).2 (member mb).2 (member mp).2 (member mq).2
    (by linarith only [long₁]) (by linarith only [long₂]) (edge ma mp ap bp) (edge mb mp ap bp)
    (edge ma mq aq bq) (edge mb mq aq bq) (edge mp mq aq bq) (ne ap) (ne bp) (ne aq) (ne bq)
    (ne pq)
  have least : min (excess Λ i r) (2 * ε) ≤ excess Λ i r := min_le_left _ _
  have δ₀ : 0 ≤ min (excess Λ i r) (2 * ε) := (abs_nonneg _).trans d₂
  have δ₁ : 50 * min (excess Λ i r) (2 * ε) ≤ ε₁ := by
    linarith only [min_le_right (excess Λ i r) (2 * ε), hε']
  generalize min (excess Λ i r) (2 * ε) = δ at *
  have twice {x y : Point} (h : |dist x y - 1| ≤ δ) :
      |dist ((2 : ℝ) • x) ((2 : ℝ) • y) - 2| ≤ 50 * δ := by
    rw [scale, abs_le]
    obtain ⟨l, u⟩ := abs_le.mp h
    constructor <;> linarith only [l, u, δ₀]
  have diagonal : |dist ((2 : ℝ) • a) ((2 : ℝ) • b) - Real.sqrt 8| ≤ 50 * δ := by
    rw [scale, root, abs_le]
    obtain ⟨l, u⟩ := abs_le.mp d₁
    constructor <;> linarith only [l, u]
  have main := bound _ sat _ _ _ _ system strict _ δ₁ diagonal (twice d₂) (twice d₃) (twice d₄)
    (twice d₅) (twice d₆) _ center
  have scaled := mul_le_mul_of_nonneg_left least hK
  unfold share
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
  linarith only [main, scaled]

end Crystal.Volume
