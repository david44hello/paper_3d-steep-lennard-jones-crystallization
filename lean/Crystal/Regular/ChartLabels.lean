-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ChartTransfer
public import Crystal.Regular.IdealSum

/-! The layer types of a chart and their Laplacians are determined by the contact graph. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Regular
open Crystal.Branch

variable {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}

theorem sum_star_layers (g : ℤ → ℝ) : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    ∑ k ∈ star x y, g k.2.2 = 6*g 0 + 3*g 1 + 3*g (-1) := by
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
  · unfold star
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ring

/-- The contact sum of a function of the layer: six contacts lie in the layer of the site and three
in each adjacent layer. -/
theorem contact_sum (ha : IsWord a) (g : ℤ → ℝ) (i : Ix) :
    ∑ᶠ k ∈ {k | q3 a i k = 3}, (g k.2.2 - g i.2.2) = Lw g i.2.2 := by
  have hn := isNormal_red ha i
  have h1 : BijOn (mv a i) {k | q3 a i k = 3} (star (red a i 1) (red a i (-1)) : Set Ix) := by
    refine ⟨fun k hk => (contact_mv_iff ha i k).1 hk, (mv a i).injective.injOn, fun k hk => ?_⟩
    refine ⟨(mv a i).symm k, ?_, by simp⟩
    rw [mem_ofPred_eq, contact_mv_iff ha, Equiv.apply_symm_apply]
    exact hk
  rw [finsum_mem_eq_of_bijOn (g := fun k : Ix => g (i.2.2 + k.2.2) - g i.2.2) (mv a i) h1
    fun k _ => by rw [mv_layer, add_sub_cancel], finsum_mem_coe_finset, Finset.sum_sub_distrib,
    sum_star_layers (fun j => g (i.2.2 + j)) _ hn.one _ hn.neg, Finset.sum_const,
    (check_star_card _ hn.one _ hn.neg).1]
  unfold Lw
  rw [add_zero, ← sub_eq_add_neg]
  norm_num
  ring

/-- The Laplacian of a function that depends on the layer only near a site of the chart. -/
theorem Chart.lap_eq (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) {G : E3 → ℝ} {g : ℤ → ℝ} (h0 : G (φ i) = g i.2.2)
    (hg : ∀ k, q3 a i k = 3 → G (φ k) = g k.2.2) : Lap Z G (φ i) = Lw g i.2.2 := by
  unfold Lap
  rw [← contact_sum h.word g i]
  symm
  refine finsum_mem_eq_of_bijOn φ (h.contacts_bijOn hr hε hi) fun k hk => ?_
  rw [h0, hg k hk]

/-- The Laplacian of the types at a site of the chart. -/
theorem Chart.lap_ff (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2) : Lap Z (ff Z) (φ i) = Lw (fw a) i.2.2 := by
  have hi' : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2 := dom_mono (by linarith) (by linarith) hi
  refine h.lap_eq hr hε hi' (h.ff_eq hr hε hi') fun k hk => h.ff_eq hr hε ?_
  exact dom_mono (by linarith) (by linarith) (dom_contact (by linarith) hi hk)

/-- The second-order type at a site of the chart. -/
theorem Chart.hh_eq (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2) : hh Z (φ i) = hw a i.2.2 := by
  unfold hh hw
  rw [h.lap_ff hr hε hi, h.ff_eq hr hε (dom_mono (by linarith) (by linarith) hi)]

/-- The Laplacian and the second-order type at the base site and its contacts. -/
theorem labels_near (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : q3 a 0 i ≤ 3) : Lap Z (ff Z) (φ i) = Lw (fw a) i.2.2 ∧ hh Z (φ i) = hw a i.2.2 := by
  have h1 : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2 := by
    have h2 : (q3 a 0 i : ℝ) ≤ 3 := by exact_mod_cast hi
    nlinarith
  exact ⟨h.lap_ff hr hε h1, h.hh_eq hr hε h1⟩

/-- The Laplacian of the second-order type at the base site. -/
theorem lap_hh (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) :
    Lap Z (hh Z) x = Lw (hw a) 0 := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
  have h1 := h.lap_eq hr hε h0 (labels_near h hr hε (by rw [q3_self]; norm_num)).2
    fun k hk => (labels_near h hr hε hk.le).2
  rwa [h.base] at h1

/-- The truncated ideal site sum of a chart is expressed by the types of the sites; hence it does
not depend on the chart. -/
theorem Sx_intrinsic (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) (W : ℝ → ℝ) :
    Sid W a 0 = SH W + D2 W*(ff Z x + Lap Z (ff Z) x/6) + W √6*(hh Z x + Lap Z (hh Z) x/3) := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
  have h1 := labels_near h hr hε (i := 0) (by rw [q3_self]; norm_num)
  have h2 := h.ff_eq hr hε h0
  rw [h.base] at h1 h2
  rw [ideal_sum h.word, lap_hh h hr hε, h1.1, h1.2, h2]
  rfl

/-- Two charts at the same site have the same truncated ideal site sum. -/
theorem Sid_eq_of_charts {r' ε' : ℝ} {a' : ℤ → ℤ} {φ' : Ix → E3} (h : Chart Z x r ε a φ)
    (h' : Chart Z x r' ε' a' φ') (hr : 5 ≤ r) (hr' : 5 ≤ r') (hε : ε ≤ 1/50) (hε' : ε' ≤ 1/50)
    (W : ℝ → ℝ) : Sid W a 0 = Sid W a' 0 := by
  rw [Sx_intrinsic h hr hε, Sx_intrinsic h' hr' hε']

end Crystal.Regular
