-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.BranchesCalculus

/-!
# The site sums beyond the second shell

Both site sums, taken over the sites at squared distance at least three in the unit crystal, are
small together with their first two derivatives in the box of radius `c / s`.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric
open Crystal.Branch (lin TS e0 nn sqd SqTail S4 S4max cb)
set_option maxSynthPendingDepth 3

/-! ### The two notations for the sites -/

theorem nn_F (i : Pure.Ix) : nn .F i.1 = Pure.qF i := by
  obtain ⟨⟨m, n, j⟩, hi⟩ := i
  simp only [nn, Branch.off, Pure.qF]
  push_cast
  ring

theorem nn_H (i : Pure.Ix) : nn .H i.1 = Pure.aH i + Pure.bH i := by
  obtain ⟨⟨m, n, j⟩, hi⟩ := i
  by_cases h : Even j
  · simp only [nn, Branch.off, Pure.aH, Pure.bH, h, ite_true]
    push_cast
    ring
  · simp only [nn, Branch.off, Pure.aH, Pure.bH, h, ite_false]
    push_cast
    ring

theorem sqd_F (i : Pure.Ix) (z : ℝ) : sqd .F i.1 (z, z) = Pure.qF i*z^2 := by
  rw [sqd, nn_F]
  ring

theorem sqd_H (i : Pure.Ix) (z : ℝ × ℝ) :
    sqd .H i.1 z = Pure.ell (Pure.aH i) (Pure.bH i) z := by
  rw [sqd, nn_H]
  simp only [Pure.ell, Pure.bH]
  ring

/-- The power with exponent `-σ`. -/
def pw (σ : ℝ) : ℝ → ℝ := fun t => t^(-σ)

theorem e0_pw {q : Branch.Cr} {i : ℤ × ℤ × ℤ} {z : ℝ × ℝ} (h : 0 ≤ sqd q i z) (σ : ℝ) :
    e0 q (pw σ) i z = (sqd q i z)^(-σ/2) := by
  rw [e0, Branch.sqp, pw, Branch.sqrt_rpow_neg h, neg_div]

/-- A sum over the nonzero sites with a condition is a sum over the sites that satisfy it. -/
theorem tail_sum (q : Branch.Cr) {σ : ℝ} {z : ℝ × ℝ} {g : Pure.Ix → ℝ}
    (hz : ∀ i : Pure.Ix, 0 ≤ sqd q i.1 z) (hg : ∀ i : Pure.Ix, g i = (sqd q i.1 z)^(-σ/2)) :
    ∑' i : Pure.Ix, (if 3 ≤ nn q i.1 then g i else 0) = TS (e0 q (pw σ)) q 3 z := by
  classical
  let G : ℤ × ℤ × ℤ → ℝ := fun i => if 3 ≤ nn q i then e0 q (pw σ) i z else 0
  have h1 : ∑' i : Pure.Ix, (if 3 ≤ nn q i.1 then g i else 0) = ∑' i : Pure.Ix, G i.1 := by
    refine tsum_congr fun i => ?_
    simp only [G]
    split
    · rw [hg, e0_pw (hz i)]
    · rfl
  have h2 : ∑' i : Pure.Ix, G i.1 = ∑' i, indicator {i | i ≠ 0} G i := tsum_subtype {i | i ≠ 0} G
  have h3 : TS (e0 q (pw σ)) q 3 z =
      ∑' i, indicator {i | 3 ≤ nn q i} (fun i => e0 q (pw σ) i z) i :=
    tsum_subtype {i | 3 ≤ nn q i} fun i => e0 q (pw σ) i z
  rw [h1, h2, h3]
  refine tsum_congr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have h0 : ¬ (3:ℝ) ≤ nn q 0 := by rw [Branch.nn_zero]; norm_num
    rw [indicator_of_notMem (by simp),
      indicator_of_notMem (show (0 : ℤ × ℤ × ℤ) ∉ {i | 3 ≤ nn q i} from h0)]
  · rw [indicator_of_mem (show i ∈ {i | i ≠ 0} from hi)]
    simp only [G, indicator, mem_ofPred_eq]

/-! ### Bounds in the box -/

variable {b s c σ : ℝ}

/-- The constant in the bounds for the tails. -/
def tailC (b : ℝ) : ℝ := 15*(4*b^2)*3^2*S4max

theorem tailC_nonneg (b : ℝ) : 0 ≤ tailC b := by
  have := Branch.S4max_nonneg
  unfold tailC
  positivity

/-- The sum over the far sites is small to second order in the box. -/
theorem TS_bounds (hb : 1 < b) (hs : 5 ≤ s) (hσ : σ = s ∨ σ = b*s) (q : Branch.Cr) {z : ℝ × ℝ}
    (hz : z ∈ Branch.box b s) :
    |TS (e0 q (pw σ)) q 3 z| ≤ tailC b*3^(-σ/2) ∧
      Pure.Bd (TS (e0 q (pw σ)) q 3) z (2*tailC b*s*3^(-σ/2)) (4*tailC b*s^2*3^(-σ/2)) := by
  have hs0 : 0 < s := by linarith
  have lo : s ≤ σ := by
    rcases hσ with h | h <;> rw [h]
    nlinarith
  have hi : σ ≤ b*s := by
    rcases hσ with h | h <;> rw [h]
    nlinarith
  have three : (1:ℝ) ≤ 3 := by norm_num
  have tail : SqTail b s 3 (4*b^2*(√3)^(-σ)) (pw σ) := Branch.pow_tail hb hs lo hi three
  obtain ⟨b0, b1, b2, b11, b12, b22⟩ := Branch.abs_TS_le hb hs three tail hz q
  have h3 : 0 < (3:ℝ)^(-σ/2) := Real.rpow_pos_of_pos (by norm_num) _
  have hK : 15*(4*b^2*(√3)^(-σ))*3^2*S4 q ≤ tailC b*3^(-σ/2) := by
    rw [Pure.sqrt3_half, tailC]
    have h4 := Branch.S4_le q
    have h5 : 0 ≤ 15*(4*b^2*(√3)^(-σ))*3^2 := by positivity
    calc _ ≤ 15*(4*b^2*(√3)^(-σ))*3^2*S4max := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring
  set K := 15*(4*b^2*(√3)^(-σ))*3^2*S4 q
  have hK1 : K*s ≤ tailC b*3^(-σ/2)*s := by gcongr
  have hK2 : K*s^2 ≤ tailC b*3^(-σ/2)*s^2 := by gcongr
  have d := fun z hz => Branch.lattice_C2 (z := z) hb hs three tail hz q
  obtain ⟨c11, c12, c22⟩ := Branch.lattice_continuousOn hb hs three tail q
  obtain ⟨f1, f2⟩ := partials_fderiv (Branch.isOpen_box b s) (fun z hz => (d z hz).1)
    (fun z hz => (d z hz).2.1) (fun z hz => (d z hz).2.2) hz
  refine ⟨b0.trans hK, partials_contDiffAt (Branch.isOpen_box b s) (fun z hz => (d z hz).1)
    (fun z hz => (d z hz).2.1) (fun z hz => (d z hz).2.2) c11 c12 c22 hz, ?_, ?_⟩
  · rw [f1]
    refine (Branch.norm_lin_le _ _).trans ?_
    linarith
  · rw [f2]
    refine (norm_second_le _ _ _).trans ?_
    linarith

theorem box_pos (hb : 1 < b) (hs : 5 ≤ s) (q : Branch.Cr) {z : ℝ × ℝ} (hz : z ∈ Branch.box b s)
    (i : Pure.Ix) : 0 < sqd q i.1 z :=
  (Branch.sqd_window hb hs hz (Branch.one_le_nn i.2)).2

theorem tailH_eq (hb : 1 < b) (hs : 5 ≤ s) (σ : ℝ) {z : ℝ × ℝ} (hz : z ∈ Branch.box b s) :
    Pure.tailH σ z = 1/2*TS (e0 .H (pw σ)) .H 3 z := by
  rw [← tail_sum .H (g := fun i => (Pure.ell (Pure.aH i) (Pure.bH i) z)^(-σ/2))
    (fun i => (box_pos hb hs .H hz i).le) fun i => by rw [sqd_H], Pure.tailH]
  simp only [nn_H]
  ring

theorem tailF_eq (hb : 1 < b) (hs : 5 ≤ s) (σ : ℝ) {x : ℝ}
    (hx : ((x, x) : ℝ × ℝ) ∈ Branch.box b s) :
    Pure.tailF σ x = 1/2*TS (e0 .F (pw σ)) .F 3 (x, x) := by
  rw [← tail_sum .F (g := fun i => (Pure.qF i*x^2)^(-σ/2))
    (fun i => (box_pos hb hs .F hx i).le) fun i => by rw [sqd_F], Pure.tailF]
  simp only [nn_F]
  ring

/-- Half of a small function is small. -/
theorem half_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {y : E}
    (e : f =ᶠ[𝓝 y] fun w => 1/2*g w) (h0 : |g y| ≤ tailC b*3^(-σ/2)) (hs : 0 ≤ s)
    (h : Pure.Bd g y (2*tailC b*s*3^(-σ/2)) (4*tailC b*s^2*3^(-σ/2))) :
    Pure.TailBound (4*tailC b) s σ f y := by
  have hC := tailC_nonneg b
  have h3 : 0 < (3:ℝ)^(-σ/2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨k0, k1, k2⟩ := (h.const_mul (1/2)).congr e
  have h1 : 0 ≤ tailC b*3^(-σ/2) := by positivity
  have h4 : 0 ≤ tailC b*s*3^(-σ/2) := by positivity
  have h5 : 0 ≤ tailC b*s^2*3^(-σ/2) := by positivity
  have h2 : |(1/2:ℝ)| = 1/2 := abs_of_pos (by norm_num)
  rw [h2] at k1 k2
  refine ⟨k0, ?_, k1.trans (by linarith), k2.trans (by linarith)⟩
  rw [e.self_of_nhds, Real.norm_eq_abs, abs_mul, h2]
  linarith

/-- Both site sums converge, and both tails are small to second order in the box. -/
theorem tails_small (hb : 1 < b) (hc : c ≤ cb b/2) : Pure.IN2 b c := by
  refine ⟨fun σ hσ => ⟨fun z hz => Pure.summable_F hσ hz, fun z hz => Pure.summable_H hσ hz⟩,
    4*tailC b, 5, fun s hs σ hσ => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have hs0 : 0 < s := by linarith
    have mem : ((y, y) : ℝ × ℝ) ∈ Branch.box b s :=
      Branch.closedBall_subset_box hb hs0 hc (Branch.diag_mem hy)
    have near : ∀ᶠ x in 𝓝 y, ((x, x) : ℝ × ℝ) ∈ Branch.box b s :=
      diag.continuous.continuousAt.eventually ((Branch.isOpen_box b s).mem_nhds mem)
    obtain ⟨k0, k1⟩ := TS_bounds hb hs hσ .F mem
    exact half_bound (near.mono fun x hx => tailF_eq hb hs σ hx) k0 hs0.le
      (Pure.Bd.comp_linear diag norm_diag_le k1)
  · have hs0 : 0 < s := by linarith
    have mem : y ∈ Branch.box b s := Branch.closedBall_subset_box hb hs0 hc hy
    obtain ⟨k0, k1⟩ := TS_bounds hb hs hσ .H mem
    have near : ∀ᶠ x in 𝓝 y, x ∈ Branch.box b s := (Branch.isOpen_box b s).mem_nhds mem
    exact half_bound (near.mono fun x hx => tailH_eq hb hs σ hx) k0 hs0.le k1

end Crystal.Main
