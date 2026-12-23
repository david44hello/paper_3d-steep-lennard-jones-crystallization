-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.DistanceTable
public import Crystal.Regular.Words
public import Crystal.Regular.BandRatios

/-! The truncated interaction of a site with an ideal stacking, expressed by the layer types. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Regular
open Crystal.Branch

/-- A smooth cutoff, `1` up to `√6 + 1/25` and `0` from `√6 + 3/50` on. -/
def cutoff (t : ℝ) : ℝ := 1 - smoothTransition ((t - √6 - 2*(1/50))/(1/50))
/-- The interaction truncated just above the distance `√6`. -/
def W0 (W : ℝ → ℝ) (t : ℝ) : ℝ := cutoff t * W t
/-- Half the truncated interaction of a site with all sites beyond its octahedral partners. -/
def Sid (W : ℝ → ℝ) (a : ℤ → ℤ) (i : Ix) : ℝ :=
  1/2*∑ᶠ k ∈ {k : Ix | 8 ≤ q3 a i k}, W0 W √((q3 a i k : ℝ)/3)
/-- The interaction with an aligned layer two layers away. -/
def a2 (W : ℝ → ℝ) : ℝ := W T0 + 6*W √(11/3) + 6*W √(17/3)
/-- The difference between a shifted and an aligned layer two layers away. -/
def D2 (W : ℝ → ℝ) : ℝ := 3*W √3 + 3*W 2 + 6*W √5 - a2 W
/-- The value of the truncated site sum in the hexagonal crystal. -/
def SH (W : ℝ → ℝ) : ℝ := 9*W √3 + 3*W 2 + 6*W √5 + 3*W √6 + a2 W
/-- The value of the truncated site sum in the cubic crystal. -/
def SF (W : ℝ → ℝ) : ℝ := 12*W √3 + 6*W 2 + 12*W √5 + 4*W √6

theorem SF_eq (W : ℝ → ℝ) : SF W = SH W + D2 W + W √6 := by unfold SF SH D2; ring

/-! ### The cutoff -/

theorem cutoff_of_le {t : ℝ} (h : t ≤ √6 + 1/25) : cutoff t = 1 := by
  unfold cutoff
  rw [smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cutoff_of_ge {t : ℝ} (h : √6 + 3/50 ≤ t) : cutoff t = 0 := by
  unfold cutoff
  rw [smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The truncated interaction as a function of three times the squared distance. -/
def shell (W : ℝ → ℝ) (t : ℤ) : ℝ := if 8 ≤ t then W0 W √((t : ℝ)/3) else 0

theorem shell_lt (W : ℝ → ℝ) {t : ℤ} (h : t < 8) : shell W t = 0 := by
  unfold shell; rw [ite_eq_right (by omega)]

theorem shell_mid (W : ℝ → ℝ) {t : ℤ} (h : 8 ≤ t) (h1 : t ≤ 18) :
    shell W t = W √((t : ℝ)/3) := by
  unfold shell W0
  have h2 : (t : ℝ) ≤ 18 := by exact_mod_cast h1
  rw [ite_eq_left h, cutoff_of_le, one_mul]
  have h3 : √((t : ℝ)/3) ≤ √6 := sqrt_le_sqrt (by linarith)
  linarith

theorem shell_far (W : ℝ → ℝ) : ∀ t ≥ 19, shell W t = 0 := by
  intro t h
  unfold shell W0
  have h2 : (19 : ℝ) ≤ t := by exact_mod_cast h
  rw [ite_eq_left (by omega), cutoff_of_ge, zero_mul]
  have h3 : √6 < 2.45 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h4 : 2.51 ≤ √((t : ℝ)/3) := le_sqrt_of_sq_le (by norm_num; linarith)
  linarith

/-! ### Splitting a site sum into layers -/

/-- Only finitely many sites are close to a given site. -/
theorem short_finite (a : ℤ → ℤ) (i : Ix) : {k : Ix | q3 a i k ≤ 18}.Finite := by
  have h1 : (⋃ j ∈ Icc (i.2.2 - 3) (i.2.2 + 3), (fun x : ℤ × ℤ => ((x.1, x.2, j) : Ix)) ''
      (Icc (i.1 - 8 - |a j - a i.2.2|) (i.1 + 8 + |a j - a i.2.2|) ×ˢ
        Icc (i.2.1 - 8 - |a j - a i.2.2|) (i.2.1 + 8 + |a j - a i.2.2|))).Finite :=
    (finite_Icc _ _).biUnion fun j _ => ((finite_Icc _ _).prod (finite_Icc _ _)).image _
  refine h1.subset fun k hk => ?_
  have hk' : p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1) + 2*(k.2.2-i.2.2)^2 ≤ 18 := hk
  have h2 := p3_nonneg (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1)
  have h3 : (k.2.2-i.2.2)^2 ≤ 9 := by linarith
  have h4 : k.2.2-i.2.2 ≤ 3 := by nlinarith
  have h5 : -3 ≤ k.2.2-i.2.2 := by nlinarith
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := p3_index_bounds
    (show p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1) ≤ 18 by nlinarith [sq_nonneg (k.2.2-i.2.2)])
  have h6 := le_abs_self (a k.2.2 - a i.2.2)
  have h7 := neg_abs_le (a k.2.2 - a i.2.2)
  simp only [mem_iUnion]
  refine ⟨k.2.2, mem_Icc.2 ⟨by linarith, by linarith⟩, (k.1, k.2.1), ?_, rfl⟩
  exact ⟨mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩,
    mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

/-- Indices relative to a site, with the layer first. -/
def layerEquiv (i : Ix) : ℤ × ℤ × ℤ ≃ Ix where
  toFun y := (y.2.1 + i.1, y.2.2 + i.2.1, i.2.2 + y.1)
  invFun k := (k.2.2 - i.2.2, k.1 - i.1, k.2.1 - i.2.1)
  left_inv y := by ext <;> simp
  right_inv k := by ext <;> simp

theorem q3_layerEquiv (a : ℤ → ℤ) (i : Ix) (j : ℤ) (x : ℤ × ℤ) :
    q3 a i (layerEquiv i (j, x)) = p3 (a (i.2.2 + j) - a i.2.2) x.1 x.2 + 2*j^2 := by
  simp [q3, layerEquiv]

/-- A site sum of a function supported on short distances is a sum over seven layers. -/
theorem sum_by_layers {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) (a : ℤ → ℤ) (i : Ix) :
    ∑ᶠ k : Ix, w (q3 a i k) = ∑ j ∈ Finset.Icc (-3:ℤ) 3,
      ∑ᶠ x : ℤ × ℤ, w (p3 (a (i.2.2 + j) - a i.2.2) x.1 x.2 + 2*j^2) := by
  have h1 : (Function.support fun y => w (q3 a i (layerEquiv i y))).Finite := by
    refine ((short_finite a i).preimage (layerEquiv i).injective.injOn).subset fun y hy => ?_
    by_contra h
    exact hy (hw _ (by simp only [mem_preimage, mem_ofPred_eq] at h; omega))
  rw [← finsum_comp_equiv (layerEquiv i), finsum_curry _ h1]
  simp only [q3_layerEquiv]
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  by_contra h
  refine hj (layer_far hw _ ?_)
  simp only [Finset.coe_Icc, mem_Icc] at h
  rw [le_abs]
  omega

theorem sum_seven (g : ℤ → ℝ) : ∑ j ∈ Finset.Icc (-3:ℤ) 3, g j
    = g (-3) + g (-2) + g (-1) + g 0 + g 1 + g 2 + g 3 := by
  rw [show Finset.Icc (-3:ℤ) 3 = {-3,-2,-1,0,1,2,3} by decide]
  simp
  ring

theorem layer_two {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) (c : ℤ) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 8) = w 8 + 6*w 11 + 6*w 17
      + (if (3:ℤ) ∣ c then (0:ℝ) else 1)*(3*w 9 + 3*w 12 + 6*w 15 - (w 8 + 6*w 11 + 6*w 17)) := by
  split_ifs with h
  · rw [layer_two_aligned hw h]; ring
  · rw [layer_two_shifted hw h]; ring

theorem layer_three {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) (c : ℤ) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 18) = (if (3:ℤ) ∣ c then (1:ℝ) else 0)*w 18 := by
  split_ifs with h
  · rw [layer_three_aligned hw h, one_mul]
  · rw [layer_three_shifted hw h, zero_mul]

/-- The truncated site sum as a sum over all sites. -/
theorem Sid_eq_finsum (W : ℝ → ℝ) (a : ℤ → ℤ) (i : Ix) :
    Sid W a i = 1/2*∑ᶠ k, shell W (q3 a i k) := by
  unfold Sid
  rw [finsum_mem_def]
  congr 1
  refine finsum_congr fun k => ?_
  unfold shell
  by_cases h : 8 ≤ q3 a i k
  · rw [indicator_of_mem (by exact h), ite_eq_left h]
  · rw [indicator_of_notMem (by exact h), ite_eq_right h]

theorem shell_support_finite (W : ℝ → ℝ) (a : ℤ → ℤ) (i : Ix) :
    (Function.support fun k => shell W (q3 a i k)).Finite := by
  refine (short_finite a i).subset fun k hk => ?_
  by_contra h
  exact hk (shell_far W _ (by simp only [mem_ofPred_eq] at h; omega))

/-- The truncated site sum as a series; only finitely many terms are nonzero. -/
theorem Sid_eq_tsum (W : ℝ → ℝ) (a : ℤ → ℤ) (i : Ix) :
    Sid W a i = 1/2*∑' k, shell W (q3 a i k) := by
  rw [Sid_eq_finsum, tsum_eq_finsum (shell_support_finite W a i)]

/-- The truncated site sum of an ideal stacking depends on the word only through the types of the
nearby layers. -/
theorem ideal_sum {a : ℤ → ℤ} (ha : IsWord a) (W : ℝ → ℝ) (i : Ix) :
    Sid W a i = SH W + D2 W*(fw a i.2.2 + Lw (fw a) i.2.2/6)
      + W √6*(hw a i.2.2 + Lw (hw a) i.2.2/3) := by
  have hw := shell_far W
  have e0 : ∑ᶠ x : ℤ × ℤ, shell W (p3 (a (i.2.2 + 0) - a i.2.2) x.1 x.2 + 0)
      = shell W 0 + 6*shell W 3 + 6*shell W 9 + 6*shell W 12 := by
    simp only [add_zero]
    exact layer_zero hw (by simp)
  have e1 := layer_one hw (c := a (i.2.2 + 1) - a i.2.2)
    (layer_letters_adjacent ha (by simp))
  have e1' := layer_one hw (c := a (i.2.2 + -1) - a i.2.2)
    (layer_letters_adjacent ha (by simp))
  have e2 := layer_two hw (a (i.2.2 + 2) - a i.2.2)
  have e2' := layer_two hw (a (i.2.2 + -2) - a i.2.2)
  have e3 := layer_three hw (a (i.2.2 + 3) - a i.2.2)
  have e3' := layer_three hw (a (i.2.2 + -3) - a i.2.2)
  rw [Sid_eq_finsum, sum_by_layers hw, sum_seven]
  norm_num only at e1 e1' e2 e2' e3 e3' ⊢
  rw [e0, e1, e1', e2, e2', e3, e3']
  have s2 := second_layer a i.2.2
  have s3 := third_layer ha i.2.2
  simp only [sub_eq_add_neg (i.2.2)] at s2 s3
  have v0 := shell_lt W (t := 0) (by norm_num)
  have v3 := shell_lt W (t := 3) (by norm_num)
  have v6 := shell_lt W (t := 6) (by norm_num)
  have v8 : shell W 8 = W T0 := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num [T0]
  have v9 : shell W 9 = W √3 := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num
  have v11 : shell W 11 = W √(11/3) := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num
  have v12 : shell W 12 = W 2 := by
    rw [shell_mid W (by norm_num) (by norm_num)]
    congr 1
    rw [show ((12:ℤ):ℝ)/3 = 2^2 by norm_num, sqrt_sq (by norm_num)]
  have v15 : shell W 15 = W √5 := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num
  have v17 : shell W 17 = W √(17/3) := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num
  have v18 : shell W 18 = W √6 := by
    rw [shell_mid W (by norm_num) (by norm_num)]; norm_num
  rw [v0, v3, v6, v8, v9, v11, v12, v15, v17, v18, ← s2, ← s3]
  unfold SH D2 a2
  ring

/-! ### The two crystals -/

theorem isWord_off (q : Cr) : IsWord (off q) := by
  intro j
  cases q with
  | F => simp only [off]; omega
  | H =>
    simp only [off, Int.even_add_one]
    split_ifs <;> omega

theorem fw_off_H (j : ℤ) : fw (off .H) j = 0 := by
  have h : Even (j + 1) ↔ Even (j - 1) := by
    rw [Int.even_add_one, Int.even_sub_one]
  unfold fw off
  simp [h]

theorem fw_off_F (j : ℤ) : fw (off .F) j = 1 := by
  unfold fw off
  refine ite_eq_right ?_
  dsimp only
  omega

/-- In the hexagonal crystal every site has the value `SH`. -/
theorem ideal_sum_H (W : ℝ → ℝ) (i : Ix) : Sid W (off .H) i = SH W := by
  rw [ideal_sum (isWord_off .H)]
  simp [hw, Lw, fw_off_H]

/-- In the cubic crystal every site has the value `SF`. -/
theorem ideal_sum_F (W : ℝ → ℝ) (i : Ix) : Sid W (off .F) i = SF W := by
  rw [ideal_sum (isWord_off .F), SF_eq]
  simp only [hw, Lw, fw_off_F]
  ring

/-! ### Size of the two differences -/

theorem abs_le_env {b s P r : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (hr : 0 < r) :
    |W r| ≤ A r := by
  cases h with
  | pow u h0 h1 =>
    unfold Wpow Apow
    have t1 : 0 < r ^ (-(b*s)) := by positivity
    have t2 : 0 ≤ u * r ^ (-s) := by positivity
    rw [abs_le]
    constructor <;> linarith
  | gauss => exact (abs_of_pos (exp_pos _)).le

theorem env_anti {b s P r r' : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P)
    (hr : 0 < r) (hrr : r ≤ r') : A r' ≤ A r := by
  cases h with
  | pow u h0 h1 =>
    unfold Apow
    have e1 : r' ^ (-(b*s)) ≤ r ^ (-(b*s)) := rpow_le_rpow_of_nonpos hr hrr (by nlinarith)
    have e2 : r' ^ (-s) ≤ r ^ (-s) := rpow_le_rpow_of_nonpos hr hrr (by linarith)
    exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 h0)
  | gauss =>
    unfold Wg
    apply exp_le_exp.2
    have e1 : r^2 ≤ r'^2 := pow_le_pow_left₀ hr.le hrr 2
    nlinarith

theorem abs_le_env_T0 {b s P r : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P)
    (hr : T0 ≤ r) : |W r| ≤ A T0 :=
  (abs_le_env h (T0_pos.trans_le hr)).trans (env_anti hb hs h T0_pos hr)

/-- The difference `D2` is at most `25` times the envelope at `√(8/3)`. -/
theorem abs_D2_le {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    |D2 W| ≤ 25*A T0 := by
  have hr : ∀ t : ℝ, 8/3 ≤ t → |W √t| ≤ A T0 := fun t ht =>
    abs_le_env_T0 hb hs h (by unfold T0; exact sqrt_le_sqrt ht)
  have h1 := abs_le.1 (hr 3 (by norm_num))
  have h2 := abs_le.1 (abs_le_env_T0 hb hs h (show T0 ≤ 2 by linarith [T0_upper]))
  have h3 := abs_le.1 (hr 5 (by norm_num))
  have h4 := abs_le.1 (abs_le_env_T0 hb hs h le_rfl)
  have h5 := abs_le.1 (hr (11/3) (by norm_num))
  have h6 := abs_le.1 (hr (17/3) (by norm_num))
  unfold D2 a2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- The interaction at `√6` is bounded by the envelope there, and that by the envelope at
`√(8/3)`. -/
theorem abs_W_sqrt_six_le {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) : |W √6| ≤ A √6 ∧ A √6 ≤ A T0 :=
  ⟨abs_le_env h (by positivity),
    env_anti hb hs h T0_pos (by unfold T0; exact sqrt_le_sqrt (by norm_num))⟩

end Crystal.Regular
