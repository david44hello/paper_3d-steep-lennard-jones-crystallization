-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! Quadratic growth and interior minimizers of functions with a strongly monotone gradient. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set
namespace Crystal.Branch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex set, a function whose gradient is monotone with constant `m` lies above each of
its tangents by at least `m/2` times the squared distance. The constant may be negative. -/
theorem growth_of_monotone_gradient {Q : Set E} (hQ : Convex ℝ Q) {f : E → ℝ}
    {D : E → E →L[ℝ] ℝ} {m : ℝ} (h1 : ∀ x ∈ Q, HasFDerivWithinAt f (D x) Q x)
    (h2 : ∀ x ∈ Q, ∀ y ∈ Q, m * ‖x - y‖ ^ 2 ≤ (D x - D y) (x - y))
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    f y + D y (x - y) + m / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  set e := x - y with he
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • e ∈ Q := fun t ht => hQ.add_smul_sub_mem hy hx ht
  let k : ℝ → ℝ := fun t => f (y + t • e) - t * D y e - m / 2 * t ^ 2 * ‖e‖ ^ 2
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt k (D (y + t • e) e - D y e - m * t * ‖e‖ ^ 2) (Icc 0 1) t := by
    intro t ht
    have hl : HasDerivWithinAt (fun t : ℝ => y + t • e) e (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add y).hasDerivWithinAt
    have h3 := (h1 _ (hseg t ht)).comp_hasDerivWithinAt t hl hseg
    have h4 := ((hasDerivAt_id t).mul_const (D y e)).hasDerivWithinAt (s := Icc 0 1)
    have h5 := ((((hasDerivAt_id t).pow 2).const_mul (m / 2)).mul_const
      (‖e‖ ^ 2)).hasDerivWithinAt (s := Icc 0 1)
    refine ((h3.sub h4).sub h5).congr_deriv ?_
    simp only [id, one_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hmono : MonotoneOn k (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousWithinAt) ?_ ?_ <;> rw [interior_Icc] <;> intro t ht
    · exact ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      have h6 := h2 _ (hseg t (Ioo_subset_Icc_self ht)) y hy
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, map_smul, smul_eq_mul,
        sub_apply] at h6
      have h7 : t * (m * t * ‖e‖ ^ 2) ≤ t * (D (y + t • e) e - D y e) := by linarith
      linarith [le_of_mul_le_mul_left h7 ht.1]
  have h8 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have h9 : y + e = x := by rw [he]; abel
  simp only [k, zero_smul, one_smul, add_zero, h9] at h8
  linarith

/-- A function on a closed ball whose gradient is strongly monotone and small at the center has a
unique minimizer. It lies in the open ball, close to the center, and the function grows
quadratically away from it. -/
theorem min_of_monotone_gradient [ProperSpace E] {f : E → ℝ} {D : E → E →L[ℝ] ℝ} {x₀ : E}
    {r m g : ℝ} (hr : 0 < r) (hm : 0 < m) (hg : 0 ≤ g)
    (h1 : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (D x) x)
    (h2 : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, m * ‖x - y‖ ^ 2 ≤ (D x - D y) (x - y))
    (h3 : ‖D x₀‖ ≤ g) (h4 : 2 * g < m * r) :
    ∃ z ∈ ball x₀ r, D z = 0 ∧ m * ‖z - x₀‖ ≤ g ∧ f x₀ - g ^ 2 / (2 * m) ≤ f z ∧
      ∀ x ∈ closedBall x₀ r, f z + m / 2 * ‖x - z‖ ^ 2 ≤ f x := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  have hgrow : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      f y + D y (x - y) + m / 2 * ‖x - y‖ ^ 2 ≤ f x := fun x hx y hy =>
    growth_of_monotone_gradient (convex_closedBall x₀ r)
      (fun w hw => (h1 w hw).hasFDerivWithinAt) h2 hx hy
  have hlow : ∀ x : E, -(g * ‖x - x₀‖) ≤ D x₀ (x - x₀) := by
    intro x
    have h := (D x₀).le_of_opNorm_le h3 (x - x₀)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn ⟨x₀, hx₀⟩
    (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
  have hball : z ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    by_contra hcon
    rw [not_lt] at hcon
    have h5 := hgrow z hz x₀ hx₀
    have h6 := hlow z
    have h7 : f z ≤ f x₀ := hmin hx₀
    have h8 : m / 2 * ‖z - x₀‖ * ‖z - x₀‖ ≤ g * ‖z - x₀‖ := by nlinarith
    have h9 := le_of_mul_le_mul_right h8 (hr.trans_le hcon)
    nlinarith [mul_le_mul_of_nonneg_left hcon hm.le]
  have hD : D z = 0 :=
    (hmin.isLocalMin (closedBall_mem_nhds_of_mem hball)).hasFDerivAt_eq_zero (h1 z hz)
  refine ⟨z, hball, hD, ?_, ?_, fun x hx => ?_⟩
  · rcases (norm_nonneg (z - x₀)).eq_or_lt with h | h
    · rw [← h]; simpa using hg
    · have h5 := h2 z hz x₀ hx₀
      rw [hD, zero_sub, neg_apply] at h5
      have h6 := hlow z
      exact le_of_mul_le_mul_right (by nlinarith) h
  · have h5 := hgrow z hz x₀ hx₀
    have h6 := hlow z
    have h7 : g ^ 2 / (2 * m) - g * ‖z - x₀‖ + m / 2 * ‖z - x₀‖ ^ 2
        = (g - m * ‖z - x₀‖) ^ 2 / (2 * m) := by field_simp; ring
    have h8 : 0 ≤ (g - m * ‖z - x₀‖) ^ 2 / (2 * m) := by positivity
    linarith
  · have h5 := hgrow x hx z hz
    rw [hD, zero_apply] at h5
    linarith

end Crystal.Branch
