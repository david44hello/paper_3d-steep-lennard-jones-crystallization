-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.InputsSym
public import Crystal.Cells.SupportBound

/-! The points of a pure crystal depend continuously on the spacings, and from every label some
contact makes progress towards a given target. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {k l : Ix}

/-! ### Continuity in the spacings -/

theorem continuous_pt (q : Cr) (k : Ix) : Continuous fun z => pt q z k := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous hcpH := by unfold hcpH; fun_prop
  fin_cases i
  · change Continuous fun z : ℝ × ℝ => z.1 * ((k.1 : ℝ) + k.2.1 / 2 + off q k.2.2 / 2)
    fun_prop
  · change Continuous fun z : ℝ × ℝ => z.1 * (√3 / 2 * (k.2.1 : ℝ) + √3 / 6 * off q k.2.2)
    fun_prop
  · change Continuous fun z : ℝ × ℝ => (k.2.2 : ℝ) * hcpH z
    fun_prop

/-- For spacings near `1` the labels near the origin are close to their places in the unit
crystal. -/
theorem exists_near (q : Cr) {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∀ z : ℝ × ℝ, |z.1 - 1| ≤ κ →
    |z.2 - 1| ≤ κ → ∀ k ∈ nearBox, dist (pt q z k) (pt q (1, 1) k) ≤ ε := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (1, 1), ∀ k ∈ nearBox, dist (pt q z k) (pt q (1, 1) k) < ε :=
    (Finset.eventually_all nearBox).mpr fun k _ =>
      Metric.tendsto_nhds.mp (continuous_pt q k).continuousAt ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ / 2, half_pos hδ, fun z h1 h2 k hk => (h ?_ k hk).le⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (h1.trans_lt (half_lt_self hδ)) (h2.trans_lt (half_lt_self hδ))

/-! ### Progress towards a target -/

/-- The points of the unit crystal in the integer coordinates of close-packed layers. -/
theorem pt_one_eq_pos (q : Cr) (k : Ix) :
    pt q (1, 1) k = Geo.pos (3 * k.1 + off q k.2.2, 3 * k.2.1 + off q k.2.2, k.2.2) := by
  have h : hcpH (1, 1) = √(2 / 3) := by norm_num [hcpH]
  ext i
  fin_cases i
  · simp [pt, Geo.pos]; ring
  · simp [pt, Geo.pos]; ring
  · simp [pt, Geo.pos, h]; ring

/-- The lower step of the layer sequence at the origin. -/
def low : Cr → ℤ | .F => -1 | .H => 1

/-- The contacts of the origin are the vectors of the close-packed star. -/
theorem star_labels (q : Cr) : ∀ P ∈ Geo.Star 1 (low q), ∃ k ∈ nearBox, dsq3 q 0 k = 3 ∧
    (3 * k.1 + off q k.2.2, 3 * k.2.1 + off q k.2.2, k.2.2) = P := by
  cases q <;> decide +kernel

/-- In every direction some contact of the origin makes an angle of at most 45 degrees. -/
theorem exists_contact_zero (q : Cr) (n : E3) :
    ∃ k, dsq3 q 0 k = 3 ∧ ‖n‖ / √2 ≤ inner ℝ (pt q (1, 1) k) n := by
  obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ := Cells.support_bound (s := 1) (s' := low q) (.inl rfl)
    (by cases q <;> simp [low]) n
  obtain ⟨k, -, hk, rfl⟩ := star_labels q P hP
  exact ⟨k, hk, by rwa [pt_one_eq_pos]⟩

/-- The estimate behind `Step` at the origin. -/
theorem progress {n v v' : E3} (hn : 1 ≤ ‖n‖) (hv : ‖v‖ = 1) (h : ‖n‖ / √2 ≤ inner ℝ v n)
    (hvv : ‖v' - v‖ ≤ 1 / 100) : ‖n - v'‖ ≤ ‖n‖ - 1 / 10 := by
  have h1 : 7 / 10 * ‖n‖ ≤ inner ℝ v n := by
    refine le_trans ?_ h
    rw [le_div_iff₀ (by positivity)]
    have h2 : √2 ≤ 10 / 7 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have h3 : |inner ℝ (v' - v) n| ≤ 1 / 100 * ‖n‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hvv (norm_nonneg _))
  have h4 : ‖v'‖ ≤ 101 / 100 := by
    have := norm_add_le (v' - v) v
    rw [sub_add_cancel, hv] at this
    linarith
  have h5 := norm_sub_sq_real n v'
  have h6 : inner ℝ n v' = inner ℝ (v' - v) n + inner ℝ v n := by
    rw [← inner_add_left, sub_add_cancel, real_inner_comm]
  have h7 : ‖v'‖ ^ 2 ≤ (101 / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [h5, h6]
  nlinarith [(abs_le.mp h3).1]

/-- For spacings near `1`, from every label some contact makes progress towards the target. -/
theorem exists_step (q : Cr) : ∃ κ > 0, ∀ z, Adz q (1 / 1000) z → |z.1 - 1| ≤ κ → |z.2 - 1| ≤ κ →
    Step q z := by
  obtain ⟨κ, hκ, hnear⟩ := exists_near q (ε := 1 / 100) (by norm_num)
  refine ⟨κ, hκ, fun z hz h1 h2 i p hp => ?_⟩
  obtain ⟨T, hT, rfl⟩ := exists_sym_zero q i
  obtain ⟨A, hA⟩ := sym_isometry hz hT
  have hd : ∀ k, dist p (pt q z (T k)) = ‖A.symm p - pt q z k‖ := fun k => by
    rw [← dist_eq_norm, ← hA, ← A.dist_eq (A.symm p), A.apply_symm_apply]
  rw [hd, pt_origin, sub_zero] at hp
  obtain ⟨k, hk, h⟩ := exists_contact_zero q (A.symm p)
  refine ⟨T k, (mem_star_sym hT).mpr (mem_star.mpr hk.le), ?_⟩
  rw [hd, hd, pt_origin, sub_zero]
  refine progress hp ?_ h ?_
  · have h3 := dist_sq_one q 0 k
    rw [pt_origin, dist_zero_left, hk] at h3
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [h3]; norm_num
  · rw [← dist_eq_norm]
    exact hnear z h1 h2 k (near_zero (hk.le.trans (by norm_num)))

end Crystal.Paths
