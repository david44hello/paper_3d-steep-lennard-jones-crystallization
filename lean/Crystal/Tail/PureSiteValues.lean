-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.PureTail
public import Crystal.Tail.TailSmall
public import Crystal.Regular.PureValue
public import Crystal.Branch.VolumeDerivatives

/-! The truncated site value of a pure crystal: its relation to the enthalpy, its value at the unit
crystal, and its value at the relaxed crystal. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-- On the box, the truncated site value and the dyadic site sums add up to the enthalpy per site
minus a constant. -/
theorem pure_split {b s P : ℝ} {W A : ℝ → ℝ} {q : Cr} {z : ℝ × ℝ} (hb : 1 < b) (hs : 125 ≤ s)
    (h : Adm b s W A P) (hz : z ∈ box b s) :
    HasSum (fun n => rD W q z n) (H2 q W P z - (6*W 1 + 3*W √2 + P/√2) - r0 W P q z) := by
  have h1 := res_split (range_sep (q := q) (box_near hb hs hz).le) (mem_range_self 0) h hb
    (by linarith)
  rw [pure_value hb (by linarith) h hz (mem_range_self 0)] at h1
  exact h1

/-! ### The unit crystal -/

theorem one_mem_box {b s : ℝ} (hb : 1 < b) (hs : 0 < s) : ((1,1) : ℝ × ℝ) ∈ box b s := by
  unfold box cb
  exact mem_ball_self (by positivity)

theorem norm_pt_one (q : Cr) (i : Ix) : ‖pt q (1,1) i‖ = √(nn q i) := by
  rw [norm_pt_eq (by simp)]
  congr 1
  unfold sqd
  ring

/-- The truncated site sum of the ideal stacking as a sum over the third and all further shells. -/
theorem Sid_eq (W : ℝ → ℝ) (q : Cr) :
    Sid W (off q) 0 = 1/2*∑' i : {i : Ix // 8/3 ≤ nn q i}, W0 W √(nn q i) := by
  rw [Sid_eq_tsum]
  congr 1
  refine Eq.trans ?_ (tsum_subtype {i : Ix | 8/3 ≤ nn q i} fun i => W0 W √(nn q i)).symm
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
    simp only [Crystal.Regular.W0, cutoff, W0, chi, eta0]
  · rw [ite_eq_right hk, indicator_of_notMem fun h' => hk (e2.2 h')]

/-- At the unit bond lengths the truncated site value is the truncated site sum of the ideal
stacking. -/
theorem r0_one {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P)
    (q : Cr) : r0 W P q (1,1) = Sid W (off q) 0 := by
  have hz : ‖((1,1) : ℝ × ℝ) - (1,1)‖ ≤ 1/1000 := by simp
  have hsep := range_sep (q := q) hz
  have h0 : pt q (1,1) 0 ∈ range (pt q (1,1)) := mem_range_self 0
  have v1 := pure_value hb hs h (one_mem_box hb (by linarith)) h0
  have v2 := res_sub_res0 hsep h0 h hb (by linarith)
  rw [RV_range hz] at v2
  have sW : Summable fun i : {i : Ix // i ≠ 0} => W √(nn q i) := by
    have h1 : Summable fun y : {y // y ∈ range (pt q (1,1)) ∧ y ≠ pt q (1,1) 0} =>
        W (dist (pt q (1,1) 0) y) := site_summable hsep h0 hb (by linarith) h fun _ hy => hy
    refine ((siteEquiv (q := q) hz).summable_iff.2 h1).congr fun i => ?_
    simp only [Function.comp_apply, siteEquiv_apply]
    rw [pt_zero, dist_zero_left, norm_pt_one]
  have s0 : Summable fun i : {i : Ix // i ≠ 0} => W0 W √(nn q i) :=
    sW.abs.of_norm_bounded fun i => by rw [norm_eq_abs]; exact abs_W0_le W _
  have e1 : ∑' i : {i : Ix // i ≠ 0}, W ‖pt q (1,1) i‖
      - ∑' i : {i : Ix // i ≠ 0}, Winf W ‖pt q (1,1) i‖
      = ∑' i : {i : Ix // i ≠ 0}, W0 W √(nn q i) := by
    simp only [norm_pt_one]
    have s1 : Summable fun i : {i : Ix // i ≠ 0} => Winf W √(nn q i) :=
      sW.abs.of_norm_bounded fun i => by rw [norm_eq_abs]; exact abs_Winf_le W _
    rw [← sW.tsum_sub s1]
    refine tsum_congr fun i => ?_
    linarith [W0_add_Winf W √(nn q i)]
  have s2 : Summable fun i : {i : Ix // 1 ≤ nn q i} => W0 W √(nn q i) :=
    ((Equiv.subtypeEquivRight fun i => (one_le_nn_iff (q := q) (i := i)).symm).summable_iff
      (f := fun i : {i : Ix // 1 ≤ nn q i} => W0 W √(nn q i))).1 s0
  have s3 : Summable fun i : {i : Ix // 2 ≤ nn q i} => W0 W √(nn q i) :=
    s2.comp_injective (i := fun i : {i : Ix // 2 ≤ nn q i} =>
      (⟨i, by linarith [i.2]⟩ : {i : Ix // 1 ≤ nn q i})) fun i k hik =>
        Subtype.ext (Subtype.mk.inj hik)
  have r6 := sqrt_six_bounds.1
  have he := eta0_pos
  have e2 : ∑ i ∈ sh1 q, W0 W √(nn q i) = 12*W 1 := by
    have h1 := sum_sh1 q fun _ => W 1
    rw [Finset.sum_congr rfl fun i hi => show W0 W √(nn q i) = W 1 by
      rw [mem_sh1.1 hi, sqrt_one, W0_of_le W (by linarith)], h1]
    ring
  have e3 : ∑ i ∈ sh2 q, W0 W √(nn q i) = 6*W √2 := by
    have h1 := sum_sh2 q fun _ => W √2
    have h2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    rw [Finset.sum_congr rfl fun i hi => show W0 W √(nn q i) = W √2 by
      rw [mem_sh2.1 hi, W0_of_le W (by linarith)], h1]
  have e4 := tsum_sh1 (q := q) (g := fun i => W0 W √(nn q i)) s2
  have e5 := tsum_sh2 (q := q) (g := fun i => W0 W √(nn q i)) s3
  rw [tsum_ne_zero q fun i => W0 W √(nn q i), e4, e5, e2, e3] at e1
  have e6 : H2 q W P (1,1) = P/√2 + 1/2*∑' i : {i : Ix // i ≠ 0}, W ‖pt q (1,1) i‖ := by
    unfold H2
    rw [hcpVol_one.1]
    ring
  rw [Sid_eq]
  change Res0 W P (range (pt q (1,1))) (pt q (1,1) 0) = _
  linarith

/-! ### The relaxed crystal -/

/-- At the relaxed crystal the truncated site value differs from the truncated site sum of the ideal
stacking by at most a constant times the square of the envelope at `√(8/3)`. -/
theorem r0_near_S {b : ℝ} (hb : 1 < b) (C₀ : ℝ) : ∃ C > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
    Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      z ∈ box b s ∧ |r0 W P q z - Sid W (off q) 0| ≤ C*A T0^2 := by
  obtain ⟨C, hC, H⟩ := rD_lipschitz hb
  obtain ⟨s₁, hs₁, H₁⟩ := tail_small hb 4 one_pos
  have hcb : 0 < cb b := by unfold cb; positivity
  have hT : 1 < T0 := by unfold T0; rw [lt_sqrt (by norm_num)]; norm_num
  obtain ⟨s₂, hs₂, H₂⟩ := env_small hb hT 0 (show 0 < cb b/(2*(|C₀|+1)) by positivity)
  refine ⟨|C₀| + C*|C₀| + 1, by positivity, max 125 (max s₁ s₂), by positivity, ?_⟩
  intro s hs W A P h q z hR
  have k0 : 125 ≤ s := (le_max_left _ _).trans hs
  have k1 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have k2 : s₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs0 : 0 < s := by linarith
  have hB := Crystal.Branch.env_pos h (show 0 < T0 by linarith)
  have hz1 : ‖z - (1,1)‖ ≤ |C₀| * A T0/s := hR.near.trans (by gcongr; exact le_abs_self C₀)
  have hz : z ∈ box b s := by
    unfold box
    rw [mem_ball, dist_eq_norm]
    refine hz1.trans_lt ?_
    have h1 := H₂ s k2 W A P h
    rw [pow_zero, one_mul, le_div_iff₀ (by positivity)] at h1
    gcongr
    nlinarith [abs_nonneg C₀]
  refine ⟨hz, ?_⟩
  have m1 := one_mem_box hb hs0
  have d1 := pure_split (q := q) hb k0 h hz
  have d2 := pure_split (q := q) hb k0 h m1
  have d3 := d1.sub d2
  obtain ⟨t1, t2⟩ := H₁ s k1 W A P h
  have d4 : |H2 q W P z - H2 q W P (1,1) - (r0 W P q z - r0 W P q (1,1))|
      ≤ C*(∑' n, dy n^4*mD A s n)*‖z - (1,1)‖ := by
    have e1 : HasSum (fun n => C*(dy n^4*mD A s n)*‖z - (1,1)‖)
        (C*(∑' n, dy n^4*mD A s n)*‖z - (1,1)‖) := (t1.hasSum.mul_left C).mul_right _
    have e2 := tsum_of_norm_bounded e1 fun n => by
      rw [norm_eq_abs]
      exact H s (by linarith) W A P h q n z (1,1) (box_near hb k0 hz) (by simp)
    rw [d3.tsum_eq, norm_eq_abs] at e2
    refine le_trans (le_of_eq ?_) e2
    congr 1
    ring
  have hJ := (abs_W_sqrt_six_le hb hs0 h).2
  have hS0 : 0 ≤ ∑' n, dy n^4*mD A s n := tsum_nonneg fun n => by
    have := mD_nonneg h n
    have := dy_pos n
    positivity
  have d5 : C*(∑' n, dy n^4*mD A s n)*‖z - (1,1)‖ ≤ C*|C₀| * A T0^2 := by
    have g1 : ‖z - (1,1)‖ ≤ |C₀| * A T0 := hz1.trans (div_le_self (by positivity) (by linarith))
    have g2 : ∑' n, dy n^4*mD A s n ≤ A T0 := by linarith
    calc _ ≤ C*A T0*(|C₀| * A T0) := by gcongr
      _ = _ := by ring
  have d6 : |H2 q W P z - H2 q W P (1,1)| ≤ |C₀| * A T0^2 :=
    hR.gain.trans (by gcongr; exact le_abs_self C₀)
  rw [← r0_one hb (by linarith) h q]
  have d7 := abs_le.1 (d4.trans d5)
  have d8 := abs_le.1 d6
  have d9 : 0 < A T0^2 := by positivity
  rw [abs_le]
  constructor <;> linarith [d7.1, d7.2, d8.1, d8.2]

end Crystal.Tail
