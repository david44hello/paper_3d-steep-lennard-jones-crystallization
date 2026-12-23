-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.SharesVolume
public import Crystal.Volume.SharesCircum
import Mathlib

/-!
# Transfers of a nearly regular tetrahedron

A transfer is bounded below by a function of the edge lengths that vanishes at the regular
tetrahedron. The four transfers have sum zero, so they are also bounded above.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory Filter Topology
open scoped Classical ENNReal

/-! ### The comparison function -/

/-- The transfer with a quarter of the volume in place of the Voronoi part. -/
def slack (y : Fin 6 → ℝ) : ℝ :=
  -(Real.sqrt (gram y) / 48) + angle y / (3 * δoct) - press y / (4 * δoct)

theorem slack_two : slack two = 0 := by
  have e := eight_pt
  have hd := δoct_pos
  have p : pt = 4 * Real.arctan (Real.sqrt 2 / 5) - Real.pi / 3 := rfl
  have root : Real.sqrt 128 = 2 * Real.sqrt 32 := by
    rw [show (128:ℝ) = 2 ^ 2 * 32 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  unfold slack
  rw [gram_two, angle_two, press_two, root]
  field_simp
  linarith only [e, p]

theorem slack_bound : ∃ K ≥ 0, ∃ ε > 0, ∀ y : Fin 6 → ℝ, (∀ k, 2 ≤ y k ∧ y k ≤ 2 + ε) →
    -(K * total (y - two)) ≤ slack y := by
  have root : DifferentiableAt ℝ (fun y => Real.sqrt (gram y)) two :=
    (gram_deriv.sqrt (by rw [gram_two]; norm_num)).differentiableAt
  have eq : slack = fun y => -(Real.sqrt (gram y) * (48 : ℝ)⁻¹) + angle y * (3 * δoct)⁻¹ -
      press y * (4 * δoct)⁻¹ := by
    ext y
    simp only [slack, div_eq_mul_inv]
  have diff : DifferentiableAt ℝ slack two := by
    rw [eq]
    exact ((root.mul_const _).fun_neg.fun_add (angle_differentiable.mul_const _)).fun_sub
      (press_deriv.differentiableAt.mul_const _)
  obtain ⟨K, hK, big⟩ := diff.hasFDerivAt.isBigO_sub.exists_nonneg
  obtain ⟨ε, hε, near⟩ := box_of_near big.bound
  refine ⟨K, hK, ε, hε, fun y box => ?_⟩
  have := near y box
  rw [slack_two, sub_zero, Real.norm_eq_abs] at this
  have size := mul_le_mul_of_nonneg_left (norm_le_total fun k => (box k).1) hK
  linarith only [(abs_le.mp this).1, size]

/-! ### The score of a nearly regular tetrahedron -/

theorem simplexScore_eq {Λ : Set Point} {S : Finset Point} (card : S.card = 4)
    (quasi : Quasi Λ S) (small : circum S < 1.41) (v : Point) :
    (index Λ).simplexScore id S v = compression S := by
  have none : S ∉ (index Λ).quarter := by
    rintro ⟨a, b, -, -, ha, hb, long, -⟩
    exact absurd (quasi.2 a ha b hb) (not_le.mpr long.1)
  have mem : S ∈ (index Λ).small := ⟨card, quasi, small⟩
  unfold Index.simplexScore
  simp only [none, mem, ↓reduceIte, Finset.image_id]

/-- With the balance of the transfers the Voronoi parts add up to the volume. -/
theorem cells_sum (ang : SolidAngle) (bal : TransferBalance) {Λ : Set Point} (sat : Saturated Λ)
    {v p q r : Point} (card : ({v, p, q, r} : Finset Point).card = 4)
    (quasi : Quasi Λ {v, p, q, r}) (small : circum {v, p, q, r} < 1.41)
    (hy : proper (edges v p q r)) :
    ∑ w ∈ ({v, p, q, r} : Finset Point),
      (volume (Index.simplexCell id {v, p, q, r} w)).toReal =
        Real.sqrt (gram (edges v p q r)) / 12 := by
  have zero := bal Λ sat _ (QSystem.tetrahedron _ card quasi)
  have hd := δoct_pos
  obtain ⟨hp, hq, hr⟩ := sol_all ang hy.1
  have hv := sol_eq ang hy.1
  unfold Index.transfer at zero
  simp only [simplexScore_eq card quasi small, Set.image_id, compression_eq ang card hy] at zero
  simp only [id_eq] at zero
  rw [sum_four card, hv, hp, hq, hr] at zero
  rw [sum_four card]
  unfold press at zero
  field_simp at zero ⊢
  refine mul_left_cancel₀ hd.ne' ?_
  linarith only [zero]

/-- The lower bound for the transfer at the first vertex. -/
theorem transfer_first (ang : SolidAngle) (bal : TransferBalance) : ∃ K ≥ 0, ∃ ε > 0,
    ε ≤ 1 / 2 ∧ ∀ Λ, Saturated Λ → ∀ v p q r : Point, ({v, p, q, r} : Finset Point).card = 4 →
      Quasi Λ {v, p, q, r} → (∀ k, 2 ≤ edges v p q r k ∧ edges v p q r k ≤ 2 + ε) →
        -(K * total (edges v p q r - two)) ≤ (index Λ).transfer id {v, p, q, r} v := by
  obtain ⟨K, hK, ε₁, hε₁, bound⟩ := slack_bound
  have flat : ∀ᶠ y in 𝓝 two, gram y < 144 :=
    gram_deriv.continuousAt.eventually_lt_const (by rw [gram_two]; norm_num)
  obtain ⟨ε₂, hε₂, near⟩ := box_of_near (proper_near.and (circum_near.and flat))
  refine ⟨K + 21 / 2, by linarith only [hK], min (min ε₁ ε₂) (1 / 6),
    lt_min (lt_min hε₁ hε₂) (by norm_num), (min_le_right _ _).trans (by norm_num),
    fun Λ sat v p q r card quasi box => ?_⟩
  have m₁ : min (min ε₁ ε₂) (1 / 6) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : min (min ε₁ ε₂) (1 / 6) ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m₃ : min (min ε₁ ε₂) (1 / 6) ≤ 1 / 6 := min_le_right _ _
  obtain ⟨hy, small, low⟩ := near _ fun k => ⟨(box k).1, (box k).2.trans (by gcongr)⟩
  have main := bound _ fun k => ⟨(box k).1, (box k).2.trans (by gcongr)⟩
  replace small := small v p q r rfl
  set y := edges v p q r with hyd
  set e := total (y - two) with he
  have excess (k : Fin 6) : 0 ≤ y k - 2 := sub_nonneg.mpr (box k).1
  have expand : e = (y 0 - 2) + (y 1 - 2) + (y 2 - 2) + (y 3 - 2) + (y 4 - 2) + (y 5 - 2) :=
    total_apply _
  have e₀ : 0 ≤ e := by
    linarith only [expand, excess 0, excess 1, excess 2, excess 3, excess 4, excess 5]
  have e₁ : e ≤ 1 := by
    linarith only [expand, (box 0).2, (box 1).2, (box 2).2, (box 3).2, (box 4).2, (box 5).2, m₃]
  have box' (k : Fin 6) : 2 ≤ y k ∧ y k ≤ 2 + e := by
    refine ⟨(box k).1, ?_⟩
    have := norm_le_pi_norm (y - two) k
    have size := norm_le_total fun k => (box k).1
    rw [Pi.sub_apply, two, Real.norm_of_nonneg (excess k)] at this
    linarith only [this, size, he]
  have part := cell_volume_le card e₁ box'
  have whole := hull_volume_le ({v, p, q, r} : Finset Point) (by simp)
  have sum := cells_sum ang bal sat card quasi small hy
  have fill : (volume (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point))).toReal ≤
      Real.sqrt (gram y) / 12 := by
    rw [← sum, ← ENNReal.toReal_sum fun w _ => cell_volume_ne_top _ w]
    exact ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun w _ => cell_volume_ne_top _ w) whole
  have cube : 0 ≤ (1 + 5 / 2 * e) ^ 3 / 4 := by positivity
  have real : (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      (1 + 5 / 2 * e) ^ 3 / 4 * (Real.sqrt (gram y) / 12) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hull_volume_ne_top _)) part
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal cube] at this
    exact this.trans (mul_le_mul_of_nonneg_left fill cube)
  have root : Real.sqrt (gram y) ≤ 12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [low]
  have growth : (1 + 5 / 2 * e) ^ 3 ≤ 1 + 42 * e := by
    have s₂ : e ^ 2 ≤ e := by nlinarith only [e₀, e₁]
    have s₃ : e ^ 3 ≤ e := by nlinarith only [e₀, e₁, s₂]
    nlinarith only [s₂, s₃, e₀]
  have cell : (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      Real.sqrt (gram y) / 48 + 21 / 2 * e := by
    refine real.trans ?_
    have g₀ := Real.sqrt_nonneg (gram y)
    have h₁ := mul_le_mul_of_nonneg_right growth g₀
    have h₂ := mul_le_mul_of_nonneg_left root e₀
    linarith only [h₁, h₂]
  unfold Index.transfer
  rw [simplexScore_eq card quasi small, Set.image_id, compression_eq ang card hy, id,
    sol_eq ang hy.1]
  unfold slack at main
  linarith only [main, cell]

/-- All four transfers of a nearly regular tetrahedron are bounded by its edge excess. -/
theorem transfer_bound (ang : SolidAngle) (bal : TransferBalance) : ∃ K ≥ 0, ∃ ε > 0,
    ∀ Λ, Saturated Λ → ∀ S : Finset Point, S.card = 4 → ↑S ⊆ Λ →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 + ε) → ∀ v ∈ S,
        |(index Λ).transfer id S v| ≤ K * ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2) := by
  obtain ⟨K, hK, ε, hε, hε', first⟩ := transfer_first ang bal
  refine ⟨3 / 2 * K, by positivity, ε, hε, fun Λ sat S card sub high v hv => ?_⟩
  have quasi : Quasi Λ S := ⟨sub, fun x hx y hy => (high x hx y hy).trans (by
    unfold t₀
    linarith only [hε'])⟩
  set E := ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2) with hE
  have lower : ∀ w ∈ S, -(K / 2 * E) ≤ (index Λ).transfer id S w := by
    intro w hw
    have three : (S.erase w).card = 3 := by rw [Finset.card_erase_of_mem hw, card]
    obtain ⟨p, q, r, -, -, -, eq⟩ := Finset.card_eq_three.mp three
    have eq' : S = {w, p, q, r} := by rw [← eq, Finset.insert_erase hw]
    subst eq'
    have low : ∀ x ∈ ({w, p, q, r} : Finset Point), ∀ y ∈ ({w, p, q, r} : Finset Point), x ≠ y →
        2 ≤ dist x y := fun x hx y hy ne =>
      not_lt.mp fun lt => ne (sat.1 x (sub hx) y (sub hy) lt)
    have := first Λ sat w p q r card quasi (edges_mem card low high)
    rw [hE, pair_sum card]
    linarith only [this]
  have zero := bal Λ sat S (QSystem.tetrahedron S card quasi)
  rw [← Finset.add_sum_erase _ _ hv] at zero
  have rest : (S.erase v).card • (-(K / 2 * E)) ≤ ∑ w ∈ S.erase v, (index Λ).transfer id S w :=
    Finset.card_nsmul_le_sum _ _ _ fun w hw => lower w (Finset.mem_of_mem_erase hw)
  rw [Finset.card_erase_of_mem hv, card] at rest
  have nonneg : 0 ≤ E := by
    refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => sub_nonneg.mpr ?_
    exact not_lt.mp fun lt => (Finset.ne_of_mem_erase hy)
      (sat.1 x (sub hx) y (sub (Finset.mem_of_mem_erase hy)) lt).symm
  have := lower v hv
  have scaled := mul_nonneg hK nonneg
  rw [abs_le]
  norm_num at rest
  constructor <;> linarith only [this, zero, rest, scaled]

end Crystal.Volume
