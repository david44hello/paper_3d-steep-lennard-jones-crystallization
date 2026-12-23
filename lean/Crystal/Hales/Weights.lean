-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Facts
import Mathlib.Tactic

/-!
# Weights of a unit-separated saturated packing

Equation (5.2) of the paper for an actual packing. Lengths are divided by two and volumes
by eight.
-/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open scoped Classical

/-- The packing with doubled lengths. -/
def double (Λ : Set Point) : Set Point := (fun x : Point => (2 : ℝ) • x) '' Λ

/-- The volume of the V-cell in units of the paper. -/
def cellVolume (Λ : Set Point) (i : Point) : ℝ :=
  (MeasureTheory.volume ((index (double Λ)).cell id ((2 : ℝ) • i))).toReal / 8

/-- The transfer a(S, i) in units of the paper, for a simplex of the doubled packing. -/
def share (Λ : Set Point) (S : Finset Point) (i : Point) : ℝ :=
  (index (double Λ)).transfer id S ((2 : ℝ) • i) / 8

/-- The weight w_i of (5.2). -/
def weight (Λ : Set Point) (i : Point) : ℝ :=
  cellVolume Λ i +
    (∑ᶠ S ∈ {S : Finset Point | S ∈ (index (double Λ)).system ∧ (2 : ℝ) • i ∈ S}, share Λ S i) -
    1 / Real.sqrt 2

theorem arccos_eq : Real.arccos (1 / Real.sqrt 3) = Real.arctan (Real.sqrt 2) := by
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  rw [Real.arccos_eq_arctan (by positivity)]
  congr 1
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), one_pow, div_div_eq_mul_div, div_one,
    ← Real.sqrt_mul (by norm_num)]
  norm_num

theorem arctan_sqrt_two_div_five :
    Real.arctan (Real.sqrt 2 / 5) = Real.pi - 3 * Real.arccos (1 / Real.sqrt 3) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have one : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := by rw [sq, h2]
  rw [arccos_eq]
  have first : 2 * Real.arctan (Real.sqrt 2) = Real.arctan (-(2 * Real.sqrt 2)) + Real.pi := by
    rw [Real.two_mul_arctan_add_pi one, hsq]
    congr 2
    ring
  have second : Real.arctan (-(2 * Real.sqrt 2)) + Real.arctan (Real.sqrt 2) =
      Real.arctan (-(Real.sqrt 2 / 5)) := by
    rw [Real.arctan_add (by nlinarith only [h2])]
    congr 1
    have : 1 - -(2 * Real.sqrt 2) * Real.sqrt 2 = 5 := by linarith only [h2]
    rw [this]
    ring
  simp only [Real.arctan_neg] at first second
  linarith only [first, second]

/-- Two values used for the sign of the density constant. -/
theorem δoct_pos : 0 < δoct := by
  have h : Real.pi / 4 < Real.arctan (Real.sqrt 2) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  unfold δoct
  rw [arccos_eq]
  exact div_pos (by linarith only [h]) (by positivity)

/-- The two expressions for a point after Definition 1.6. -/
theorem eight_pt : 8 * pt = -4 * δoct * Real.sqrt 32 + 16 * Real.pi / 3 := by
  have h8 : (0:ℝ) < Real.sqrt 8 := by positivity
  have h32 : Real.sqrt 32 = 2 * Real.sqrt 8 := by
    rw [show (32:ℝ) = 2 ^ 2 * 8 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have cancel : δoct * Real.sqrt 8 = -3 * Real.pi + 12 * Real.arccos (1 / Real.sqrt 3) :=
    div_mul_cancel₀ _ h8.ne'
  unfold pt
  rw [arctan_sqrt_two_div_five, h32]
  linear_combination (8 : ℝ) * cancel

/-- The scaling w = (8 pt - σ) / (32 δ_oct). -/
theorem weight_eq (Λ : Set Point) (i : Point) :
    weight Λ i = (8 * pt - packingScore (double Λ) ((2 : ℝ) • i)) / (32 * δoct) := by
  have hd := δoct_pos
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h32 : Real.sqrt 32 = 8 * (1 / Real.sqrt 2) := by
    rw [show (32:ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    field_simp
    nlinarith only [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have sum : (∑ᶠ S ∈ {S : Finset Point | S ∈ (index (double Λ)).system ∧ (2 : ℝ) • i ∈ S},
      share Λ S i) =
      (∑ᶠ S ∈ {S : Finset Point | S ∈ (index (double Λ)).system ∧ (2 : ℝ) • i ∈ S},
        (index (double Λ)).transfer id S ((2 : ℝ) • i)) / 8 := by
    simp only [share, div_eq_mul_inv]
    rw [finsum_mem_mul]
  rw [eight_pt, h32, eq_div_iff (by positivity)]
  unfold weight
  rw [sum]
  unfold cellVolume packingScore Index.score Index.correction
  ring

/-- A packing meets every ball in finitely many points. -/
theorem Packing.finite {Λ : Set Point} (h : Packing Λ) (v : Point) (r : ℝ) :
    {w | w ∈ Λ ∧ dist w v ≤ r}.Finite := by
  by_contra inf
  have sub : {w | w ∈ Λ ∧ dist w v ≤ r} ⊆ Metric.closedBall v r := fun _ hw => hw.2
  obtain ⟨x, -, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf
    (isCompact_closedBall v r) sub
  rw [accPt_iff_nhds] at acc
  obtain ⟨y, ⟨hy, hyΛ⟩, hyx⟩ := acc _ (Metric.ball_mem_nhds x one_pos)
  obtain ⟨z, ⟨hz, hzΛ⟩, hzx⟩ := acc _
    (Metric.ball_mem_nhds x (lt_min one_pos (dist_pos.mpr hyx)))
  have hz' := lt_min_iff.mp (Metric.mem_ball.mp hz)
  have near : dist y z < 2 := by
    have := dist_triangle_right y z x
    linarith only [this, Metric.mem_ball.mp hy, hz'.1]
  have := h y hyΛ.1 z hzΛ.1 near
  subst this
  exact lt_irrefl _ hz'.2

/-- Every star of a saturated packing has a labelled representative. -/
theorem exists_star {Λ : Set Point} (h : Saturated Λ) {v : Point} (hv : v ∈ Λ) :
    ∃ (n : ℕ) (f : Fin n → Point) (t : Index (Fin n)) (a : Fin n), Represents Λ v f t a := by
  have fin := h.1.finite v d₀
  obtain ⟨n, e, inj, range⟩ := fin.fin_param
  have pos : dist v v ≤ d₀ := by
    rw [dist_self]
    unfold d₀
    positivity
  have mem : v ∈ Set.range e := by
    rw [range]
    exact ⟨hv, pos⟩
  obtain ⟨a, ha⟩ := mem
  exact ⟨n, fun i => e i - v, (index Λ).comap e, a, h, hv, e, inj, range, ha, fun _ => rfl, rfl⟩

/-- The upper bound for an actual saturated packing. -/
theorem packing_bound (bound : ScoreBound) (loc : ScoreLocal) {Λ : Set Point} (h : Saturated Λ)
    {v : Point} (hv : v ∈ Λ) : packingScore Λ v ≤ 8 * pt := by
  obtain ⟨n, f, t, a, rep⟩ := exists_star h hv
  rw [← loc Λ v n f t a rep]
  exact bound n t a f (subset_closure ⟨Λ, v, rep⟩)

theorem weight_nonneg (bound : ScoreBound) (loc : ScoreLocal) {Λ : Set Point}
    (h : Saturated (double Λ)) {i : Point} (hi : i ∈ Λ) : 0 ≤ weight Λ i := by
  rw [weight_eq]
  exact div_nonneg (sub_nonneg.mpr (packing_bound bound loc h ⟨i, hi, rfl⟩))
    (mul_nonneg (by norm_num) δoct_pos.le)

theorem share_balance (bal : TransferBalance) {Λ : Set Point} (h : Saturated (double Λ))
    {S : Finset Point} (hS : QSystem (double Λ) S) :
    ∑ x ∈ S, share Λ S ((2 : ℝ)⁻¹ • x) = 0 := by
  have := bal (double Λ) h S hS
  simp only [share, smul_inv_smul₀ (two_ne_zero' ℝ)]
  rw [← Finset.sum_div, this, zero_div]

end Crystal.Hales
