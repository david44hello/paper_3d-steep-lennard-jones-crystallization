-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.PureTail
public import Crystal.Tail.TailSmall
public import Crystal.Branch.VolumeDerivatives

/-! The difference of the enthalpies of the two relaxed crystals is minus the interaction at the
distance `√(8/3)`, up to the envelope at `√3` and the square of the envelope at `√(8/3)`. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

theorem norm_unit_pt (q : Cr) (i : Ix) : ‖pt q (1,1) i‖ = √(nn q i) := by
  rw [norm_pt_eq (by simp)]
  congr 1
  unfold sqd
  ring

/-- The truncated site sum of a pure word as a sum over the third and all further shells. -/
theorem site_sum_eq (W : ℝ → ℝ) (q : Cr) :
    Sid W (off q) 0 = 1/2*∑' i : {i : Ix // 8/3 ≤ nn q i}, Tail.W0 W √(nn q i) := by
  rw [Sid_eq_tsum]
  congr 1
  refine Eq.trans ?_
    (tsum_subtype {i : Ix | 8/3 ≤ nn q i} fun i => Tail.W0 W √(nn q i)).symm
  refine tsum_congr fun k => ?_
  have e1 : q3 (off q) 0 k = nn3 q k := by
    have : off q 0 = 0 := by cases q <;> simp [off]
    simp only [q3, p3, nn3, Prod.fst_zero, Prod.snd_zero, this, sub_zero]
  have e2 : 8 ≤ nn3 q k ↔ k ∈ {i : Ix | 8/3 ≤ nn q i} := by
    rw [mem_ofPred_eq, nn_eq_nn3, div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Iff.rfl
  unfold shell
  rw [e1]
  by_cases hk : 8 ≤ nn3 q k
  · rw [ite_eq_left hk, indicator_of_mem (e2.1 hk), nn_eq_nn3]
    simp only [Regular.W0, cutoff, Tail.W0, chi, eta0]
  · rw [ite_eq_right hk, indicator_of_notMem fun h' => hk (e2.2 h')]

/-- The enthalpy of a unit crystal: the first two shells and the volume, the truncated site sum, and
the tail. -/
theorem unit_enthalpy {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 4 ≤ s) (h : Adm b s W A P)
    (q : Cr) : H2 q W P (1,1) = 6*W 1 + 3*W √2 + P/√2 + Sid W (off q) 0
      + RV (Winf W) (range (pt q (1,1))) (pt q (1,1) 0) := by
  have hz : ‖((1,1) : ℝ × ℝ) - (1,1)‖ ≤ 1/1000 := by simp
  have hsep := range_sep (q := q) hz
  have h0 : pt q (1,1) 0 ∈ range (pt q (1,1)) := mem_range_self 0
  rw [RV_range hz]
  have sW : Summable fun i : {i : Ix // i ≠ 0} => W √(nn q i) := by
    have h1 : Summable fun y : {y // y ∈ range (pt q (1,1)) ∧ y ≠ pt q (1,1) 0} =>
        W (dist (pt q (1,1) 0) y) := site_summable hsep h0 hb hs h fun _ hy => hy
    refine ((siteEquiv (q := q) hz).summable_iff.2 h1).congr fun i => ?_
    simp only [Function.comp_apply, siteEquiv_apply]
    rw [pt_zero, dist_zero_left, norm_unit_pt]
  have s0 : Summable fun i : {i : Ix // i ≠ 0} => Tail.W0 W √(nn q i) :=
    sW.abs.of_norm_bounded fun i => by rw [norm_eq_abs]; exact abs_W0_le W _
  have e1 : ∑' i : {i : Ix // i ≠ 0}, W ‖pt q (1,1) i‖
      - ∑' i : {i : Ix // i ≠ 0}, Winf W ‖pt q (1,1) i‖
      = ∑' i : {i : Ix // i ≠ 0}, Tail.W0 W √(nn q i) := by
    simp only [norm_unit_pt]
    have s1 : Summable fun i : {i : Ix // i ≠ 0} => Winf W √(nn q i) :=
      sW.abs.of_norm_bounded fun i => by rw [norm_eq_abs]; exact abs_Winf_le W _
    rw [← sW.tsum_sub s1]
    refine tsum_congr fun i => ?_
    linarith [W0_add_Winf W √(nn q i)]
  have s2 : Summable fun i : {i : Ix // 1 ≤ nn q i} => Tail.W0 W √(nn q i) :=
    ((Equiv.subtypeEquivRight fun i => (one_le_nn_iff (q := q) (i := i)).symm).summable_iff
      (f := fun i : {i : Ix // 1 ≤ nn q i} => Tail.W0 W √(nn q i))).1 s0
  have s3 : Summable fun i : {i : Ix // 2 ≤ nn q i} => Tail.W0 W √(nn q i) :=
    s2.comp_injective (i := fun i : {i : Ix // 2 ≤ nn q i} =>
      (⟨i, by linarith [i.2]⟩ : {i : Ix // 1 ≤ nn q i})) fun i k hik =>
        Subtype.ext (Subtype.mk.inj hik)
  have r6 := sqrt_six_bounds.1
  have he := eta0_pos
  have e2 : ∑ i ∈ sh1 q, Tail.W0 W √(nn q i) = 12*W 1 := by
    have h1 := sum_sh1 q fun _ => W 1
    rw [Finset.sum_congr rfl fun i hi => show Tail.W0 W √(nn q i) = W 1 by
      rw [mem_sh1.1 hi, sqrt_one, W0_of_le W (by linarith)], h1]
    ring
  have e3 : ∑ i ∈ sh2 q, Tail.W0 W √(nn q i) = 6*W √2 := by
    have h1 := sum_sh2 q fun _ => W √2
    have h2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    rw [Finset.sum_congr rfl fun i hi => show Tail.W0 W √(nn q i) = W √2 by
      rw [mem_sh2.1 hi, W0_of_le W (by linarith)], h1]
  have e4 := tsum_sh1 (q := q) (g := fun i => Tail.W0 W √(nn q i)) s2
  have e5 := tsum_sh2 (q := q) (g := fun i => Tail.W0 W √(nn q i)) s3
  rw [tsum_ne_zero q fun i => Tail.W0 W √(nn q i), e4, e5, e2, e3] at e1
  have e6 : H2 q W P (1,1) = P/√2 + 1/2*∑' i : {i : Ix // i ≠ 0}, W ‖pt q (1,1) i‖ := by
    unfold H2
    rw [hcpVol_one.1]
    ring
  rw [site_sum_eq]
  linarith

/-- The tail beyond the shell at `√6` is at most a constant times the envelope at `√6`. -/
theorem unit_tail {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∃ s₀ ≥ 4, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    ∀ q, |RV (Winf W) (range (pt q (1,1))) (pt q (1,1) 0)| ≤ C*A √6 := by
  obtain ⟨C, hC, H⟩ := RV_WD_bound hb
  obtain ⟨s₁, -, H₁⟩ := tail_small hb 3 one_pos
  refine ⟨C, hC, max 4 s₁, le_max_left _ _, fun s hs W A P h q => ?_⟩
  have k0 : 4 ≤ s := (le_max_left _ _).trans hs
  obtain ⟨t1, t2⟩ := H₁ s ((le_max_right _ _).trans hs) W A P h
  have hsep := range_sep (q := q) (z := (1,1)) (by simp)
  have h1 := RV_hasSum (site_summable (W := W) hsep (mem_range_self 0) hb k0 h fun _ hy => hy)
  have h2 := tsum_of_norm_bounded (t1.hasSum.mul_left C) fun n => by
    rw [norm_eq_abs, ← mul_assoc]
    exact H s (by linarith) W A P h _ (pt q (1,1) 0) hsep n
  rw [h1.tsum_eq, norm_eq_abs] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

/-- The difference of the two truncated site sums is minus the interaction at `√(8/3)`, up to
values at distances from `√3` on. -/
theorem site_sum_gap {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    |Sid W (off .F) 0 - Sid W (off .H) 0 + W T0| ≤ 25*A √3 := by
  have hr : ∀ t : ℝ, 3 ≤ t → |W √t| ≤ A √3 := fun t ht =>
    (Regular.abs_le_env h (by positivity)).trans
      (env_anti hb hs h (by positivity) (sqrt_le_sqrt ht))
  have h1 := abs_le.1 (hr 3 le_rfl)
  have h2 := abs_le.1 (hr 4 (by norm_num))
  have h3 := abs_le.1 (hr 5 (by norm_num))
  have h4 := abs_le.1 (hr (11/3) (by norm_num))
  have h5 := abs_le.1 (hr (17/3) (by norm_num))
  have h6 := abs_le.1 (hr 6 (by norm_num))
  have e4 : √4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
  rw [e4] at h2
  rw [ideal_sum_F, ideal_sum_H, SF_eq]
  unfold D2 a2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- The gap of the two relaxed crystals is `-W(√(8/3))`, up to the envelope at `√3` and the square
of the envelope at `√(8/3)`. -/
theorem relaxed_gap {b : ℝ} (hb : 1 < b) (C₀ : ℝ) : ∃ C ≥ 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
    Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
      |H2 .F W P (zF,zF) - H2 .H W P zH + W T0| ≤ C*(A √3 + A T0^2) := by
  obtain ⟨C, hC, s₁, h4, H⟩ := unit_tail hb
  refine ⟨25 + 2*C + 2*|C₀|, by positivity, s₁, by linarith, fun s hs W A P h zF zH hF hH => ?_⟩
  have hs4 : 4 ≤ s := h4.trans hs
  have hs0 : 0 < s := by linarith
  have a1 := abs_le.1 (H s hs W A P h .F)
  have a2 := abs_le.1 (H s hs W A P h .H)
  have a3 := abs_le.1 (site_sum_gap hb hs0 h)
  have a4 := unit_enthalpy hb hs4 h .F
  have a5 := unit_enthalpy hb hs4 h .H
  have hB : 0 ≤ A T0^2 := sq_nonneg _
  have a6 := abs_le.1 (hF.gain.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hB))
  have a7 := abs_le.1 (hH.gain.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hB))
  have a8 : A √6 ≤ A √3 := env_anti hb hs0 h (by positivity) (sqrt_le_sqrt (by norm_num))
  have a9 : 0 < A √3 := Crystal.Branch.env_pos h (by positivity)
  have b1 : C*A √6 ≤ C*A √3 := mul_le_mul_of_nonneg_left a8 hC.le
  have b2 : 0 ≤ C*A T0^2 := by positivity
  have b3 : 0 ≤ |C₀| *A √3 := by positivity
  have b4 : (25 + 2*C + 2*|C₀|)*(A √3 + A T0^2) = 25*A √3 + 2*(C*A √3) + 2*(|C₀| *A √3)
      + 25*A T0^2 + 2*(C*A T0^2) + 2*(|C₀| *A T0^2) := by ring
  rw [b4, abs_le]
  constructor <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2, a7.1, a7.2]

end Crystal.Patch
