-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuarterAngle
public import Crystal.Hales.Regions
import Mathlib

/-!
# Transfers of a quarter of an octahedron

The score of a strict quarter is not positive, so each transfer is at least the solid angle
minus the volume of the Voronoi part, in suitable units. This difference vanishes at the ideal
quarter. The four transfers have sum zero, so they are also bounded above.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory
open scoped Classical

theorem square_near {y z e : ℝ} (h : |y - z| ≤ e) (he : e ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 3) :
    |y ^ 2 - z ^ 2| ≤ 7 * e := by
  have e₀ : 0 ≤ e := (abs_nonneg _).trans h
  have sum : |y + z| ≤ 7 := by
    obtain ⟨l, u⟩ := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith only [l, u, he, hz, hz']
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul sum h (abs_nonneg _) (by norm_num)

/-- The lower bound for the transfer at the first vertex, from a bound for its Voronoi part. -/
theorem transfer_lower (ang : SolidAngle) {f : ℝ} (hf : 0 ≤ f) {z : Fin 6 → ℝ}
    (ideal : gram z = 128) (zero : margin f z = 0) (range : ∀ k, 0 ≤ z k ∧ z k ≤ 3)
    (cell : ∀ v p q r : Point, ({v, p, q, r} : Finset Point).card = 4 → ∀ s : ℝ, 0 ≤ s →
      (∀ k, |edges v p q r k ^ 2 - z k ^ 2| ≤ s) →
        (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
          (1 + s) ^ 3 * f * (Real.sqrt (gram (edges v p q r)) / 12)) :
    ∃ K ≥ 0, ∃ ε > 0, ∀ Λ : Set Point, ∀ v p q r : Point,
      ({v, p, q, r} : Finset Point).card = 4 → ∀ e ≤ ε, (∀ k, |edges v p q r k - z k| ≤ e) →
        (index Λ).simplexScore id {v, p, q, r} v ≤ 0 →
          -(K * e) ≤ (index Λ).transfer id {v, p, q, r} v := by
  obtain ⟨K, hK, ε, hε, bound⟩ := margin_bound ideal zero
  refine ⟨K + 511 * f, by positivity, min ε 1, lt_min hε one_pos,
    fun Λ v p q r card e he box score => ?_⟩
  have e₀ : 0 ≤ e := (abs_nonneg _).trans (box 0)
  have e₁ : e ≤ 1 := he.trans (min_le_right _ _)
  obtain ⟨pos, small, low⟩ := bound _ e (he.trans (min_le_left _ _)) box
  have part := cell v p q r card (7 * e) (by positivity)
    fun k => square_near (box k) e₁ (range k).1 (range k).2
  have hd := δoct_pos
  have cube : (1 + 7 * e) ^ 3 ≤ 1 + 511 * e := by
    have s₂ : e ^ 2 ≤ e := by nlinarith only [e₀, e₁]
    have s₃ : e ^ 3 ≤ e := by nlinarith only [e₀, e₁, s₂]
    nlinarith only [s₂, s₃]
  have root : Real.sqrt (gram (edges v p q r)) / 12 ≤ 1 := by
    rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]
    linarith only [small]
  have root₀ : 0 ≤ Real.sqrt (gram (edges v p q r)) / 12 := by positivity
  have grow := mul_le_mul_of_nonneg_right cube (mul_nonneg hf root₀)
  have tail := mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ 511 * e * f)
  have sign : (index Λ).simplexScore id {v, p, q, r} v / (4 * δoct) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg score (by positivity)
  unfold Index.transfer
  rw [Set.image_id, id, sol_eq ang pos]
  unfold margin at low
  linarith only [part, grow, tail, sign, low]

theorem tip_range (k : Fin 6) : 0 ≤ tipEdges k ∧ tipEdges k ≤ 3 := by
  have root : Real.sqrt 8 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  fin_cases k <;> simp [tipEdges] <;> first | exact root | norm_num

theorem side_range (k : Fin 6) : 0 ≤ sideEdges k ∧ sideEdges k ≤ 3 := by
  have root : Real.sqrt 8 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  fin_cases k <;> simp [sideEdges] <;> first | exact root | norm_num

/-- The other two vertices of a quarter. -/
theorem quarter_vertices {Λ : Set Point} {a b : Point} {S : Finset Point}
    (h : QuarterAlong Λ a b S) : ∃ p q, S = {a, b, p, q} := by
  obtain ⟨-, card, ha, hb, long, -⟩ := h
  have ne : b ≠ a := by
    rintro rfl
    have := long.1
    rw [dist_self] at this
    unfold t₀ at this
    norm_num at this
  have hb' := Finset.mem_erase.mpr ⟨ne, hb⟩
  have two : ((S.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, card]
  obtain ⟨p, q, -, eq⟩ := Finset.card_eq_two.mp two
  exact ⟨p, q, by rw [← eq, Finset.insert_erase hb', Finset.insert_erase ha]⟩

/-- All transfers of a nearly ideal strict quarter are bounded by the error of its edges. -/
theorem quarter_transfer (ang : SolidAngle) (bal : TransferBalance) (quarter : QuarterBound) :
    ∃ K ≥ 0, ∃ ε > 0, ∀ Λ, Saturated Λ → ∀ a b p q : Point, QSystem Λ {a, b, p, q} →
      StrictQuarter Λ {a, b, p, q} → ∀ e ≤ ε, |dist a b - Real.sqrt 8| ≤ e →
        |dist a p - 2| ≤ e → |dist b p - 2| ≤ e → |dist a q - 2| ≤ e → |dist b q - 2| ≤ e →
          |dist p q - 2| ≤ e → ∀ v ∈ ({a, b, p, q} : Finset Point),
            |(index Λ).transfer id {a, b, p, q} v| ≤ K * e := by
  obtain ⟨K₁, hK₁, ε₁, hε₁, first⟩ := transfer_lower ang (by norm_num) gram_tip margin_tip
    tip_range fun v p q r card s hs box => tip_cell card hs box
  obtain ⟨K₂, hK₂, ε₂, hε₂, second⟩ := transfer_lower ang (by norm_num) gram_side margin_side
    side_range fun v p q r card s hs box => side_cell card hs box
  refine ⟨3 * max K₁ K₂, by positivity, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun Λ sat a b p q system strict e he ab ap bp aq bq pq v hv => ?_⟩
  have card := (QSystem.basic system).2.1
  have score := quarter Λ sat _ strict system
  have e₀ : 0 ≤ e := (abs_nonneg _).trans ab
  have he₁ := he.trans (min_le_left ε₁ ε₂)
  have he₂ := he.trans (min_le_right ε₁ ε₂)
  have m₁ := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) e₀
  have m₂ := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) e₀
  have ta : -(max K₁ K₂ * e) ≤ (index Λ).transfer id {a, b, p, q} a := by
    refine (neg_le_neg m₁).trans (first Λ a b p q card e he₁ (fun k => ?_) (score a (by simp)))
    fin_cases k <;> simpa [edges, tipEdges]
  have tb : -(max K₁ K₂ * e) ≤ (index Λ).transfer id {a, b, p, q} b := by
    have perm : ({a, b, p, q} : Finset Point) = {b, a, p, q} := by grind
    have value := score b (by simp)
    rw [perm] at card value ⊢
    refine (neg_le_neg m₁).trans (first Λ b a p q card e he₁ (fun k => ?_) value)
    fin_cases k <;> simpa [edges, tipEdges, dist_comm b a]
  have tp : -(max K₁ K₂ * e) ≤ (index Λ).transfer id {a, b, p, q} p := by
    have perm : ({a, b, p, q} : Finset Point) = {p, a, b, q} := by grind
    have value := score p (by simp)
    rw [perm] at card value ⊢
    refine (neg_le_neg m₂).trans (second Λ p a b q card e he₂ (fun k => ?_) value)
    fin_cases k <;> simpa [edges, sideEdges,dist_comm p a, dist_comm p b]
  have tq : -(max K₁ K₂ * e) ≤ (index Λ).transfer id {a, b, p, q} q := by
    have perm : ({a, b, p, q} : Finset Point) = {q, a, b, p} := by grind
    have value := score q (by simp)
    rw [perm] at card value ⊢
    refine (neg_le_neg m₂).trans (second Λ q a b p card e he₂ (fun k => ?_) value)
    fin_cases k <;> simpa [edges, sideEdges,dist_comm q a, dist_comm q b, dist_comm q p]
  have zero := bal Λ sat _ system
  rw [sum_four card] at zero
  have nonneg : 0 ≤ max K₁ K₂ * e := mul_nonneg (hK₁.trans (le_max_left _ _)) e₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;>
    linarith only [ta, tb, tp, tq, zero, nonneg]

end Crystal.Volume
