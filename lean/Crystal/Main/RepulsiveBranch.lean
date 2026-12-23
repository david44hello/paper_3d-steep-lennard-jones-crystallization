-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.RepulsiveShells
public import Crystal.Main.RepulsiveContinuity

/-!
# The repulsive branches

For a purely repulsive power and for the Gaussian the relaxed hexagonal crystal has the larger
enthalpy, by a fixed part of the interaction at the distance `√(8/3)`. For the Gaussian the relaxed
cubic spacing is continuous in the exponent.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric
open Crystal.Branch (Adm H2 T0 kap RelaxedAt)

/-! ### The repulsive models as admissible interactions -/

theorem repulsive_adm (g : Bool) {s : ℝ} (hs : 4 < s) (zF z₁ z₂ : ℝ) :
    Adm 2 s (repulsive g s zF z₁ z₂).W (Branch.modelEnvelope (repulsive g s zF z₁ z₂))
      (repulsive g s zF z₁ z₂).P :=
  Branch.adm_of_allowed (repulsive_allowed g hs zF z₁ z₂)

/-- Without attraction the interaction is its own envelope. -/
theorem repulsive_envelope (g : Bool) (s zF z₁ z₂ : ℝ) :
    Branch.modelEnvelope (repulsive g s zF z₁ z₂) = (repulsive g s zF z₁ z₂).W := by
  funext r
  cases g <;> simp [Branch.modelEnvelope, repulsive, Model.W, Branch.Wg, Branch.Apow]

/-- The box condition depends only on the exponent, the interaction, the pressure and the
spacings. -/
theorem relaxed_congr {A B : Model} {r : ℝ} (hs : A.s = B.s) (hW : A.W = B.W) (hP : A.P = B.P)
    (hF : A.zF = B.zF) (h₁ : A.z₁ = B.z₁) (h₂ : A.z₂ = B.z₂) (h : A.relaxed r) :
    B.relaxed r := by
  have e1 : A.HF = B.HF := by
    funext z
    rw [Model.HF, Model.HF, hW, hP]
  have e2 : A.HH = B.HH := by
    funext x y
    rw [Model.HH, Model.HH, hW, hP]
  simpa only [Model.relaxed, Model.gF, Model.gH, hs, hF, h₁, h₂, e1, e2] using h

/-! ### One exponent -/

/-- For every small box and every large exponent there are relaxed spacings with the two
comparison bounds, and the cubic one is an inner minimizer with quadratic growth. -/
theorem repulsive_at (g : Bool) : ∃ box₀ > 0, box₀ ≤ 1 ∧ ∀ box, 0 < box → box ≤ box₀ →
    ∃ s₀ ≥ 5, ∀ s, s₀ ≤ s → ∃ zF z₁ z₂ : ℝ,
      (repulsive g s zF z₁ z₂).relaxed box ∧
      (repulsive g s zF z₁ z₂).HF 1 - (repulsive g s zF z₁ z₂).HH 1 1 ≤
        -(3/4)*(repulsive g s zF z₁ z₂).W ideal ∧
      (repulsive g s zF z₁ z₂).HH 1 1 - (repulsive g s zF z₁ z₂).gH ≤
        (repulsive g s zF z₁ z₂).W ideal/4 ∧
      |zF - 1| ≤ box/(2*s) ∧
      ∀ x, |x-1| ≤ box/s → (repulsive g s 1 1 1).HF zF + kap 2*s^2*(x-zF)^2 ≤
        (repulsive g s 1 1 1).HF x := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hT : (1:ℝ) < T0 := by rw [T0, Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨c₁, hc₁, C, hC, hmain⟩ := Branch.exists_relaxed_model hb
  refine ⟨min c₁ 1, by positivity, min_le_right _ _, fun box hbox hbox' => ?_⟩
  have hbox1 : box ≤ 1 := hbox'.trans (min_le_right _ _)
  obtain ⟨s₁, h5, hs₁⟩ := hmain box hbox (hbox'.trans (min_le_left _ _))
  have hG := unitGap_nonneg 2
  obtain ⟨s₂, -, hs₂⟩ := envelope_third hb (by positivity : 0 < 1/(4*(unitGap 2+1)))
  obtain ⟨s₃, -, hs₃⟩ := Branch.env_small hb hT 0 (by positivity : 0 < min (box/(2*C)) (1/(4*C)))
  refine ⟨max s₁ (max s₂ s₃), h5.trans (le_max_left _ _), fun s hs => ?_⟩
  have k1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have k2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have k3 : s₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs5 : 5 ≤ s := h5.trans k1
  have hs0 : 0 < s := by linarith
  have adm := repulsive_adm g (by linarith : 4 < s) 1 1 1
  rw [repulsive_envelope] at adm
  set W := (repulsive g s 1 1 1).W with hW
  set P := (repulsive g s 1 1 1).P with hP
  obtain ⟨B, -, B2, -, B4, B5, B6, hH, hF, -⟩ := hs₁ s k1 _ _ _ adm
  have small := hs₃ s k3 _ _ _ adm
  rw [pow_zero, one_mul, le_min_iff] at small
  have pos : 0 < W T0 := Branch.env_pos adm (by linarith)
  have small1 : C*W T0 ≤ box/2 := by
    have := (le_div_iff₀ (by positivity)).1 small.1
    linarith
  have small2 : C*W T0 ≤ 1/4 := by
    have := (le_div_iff₀ (by positivity)).1 small.2
    linarith
  have evF (x : ℝ) (hx : 0 < x) : (repulsive g s 1 1 1).HF x = H2 .F W P (x,x) :=
    (Branch.H2_eq_HF _ hx).symm
  have one_H : (repulsive g s 1 1 1).HH 1 1 = H2 .H W P (1,1) :=
    (Branch.H2_eq_HH (repulsive g s 1 1 1) (z := (1,1)) (by norm_num) (by norm_num)).symm
  have hr : box/s ≤ 1/5 := by
    rw [div_le_iff₀ hs0]
    linarith
  have nearH := ball_subset_closedBall hH.1
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at nearH
  have val_H : (repulsive g s 1 1 1).HH B.z₁ B.z₂ = H2 .H W P (B.z₁,B.z₂) := by
    have h1 := abs_le.1 (nearH.1.trans hr)
    have h2 := abs_le.1 (nearH.2.trans hr)
    simp only at h1 h2
    refine (Branch.H2_eq_HH (repulsive g s 1 1 1) (z := (B.z₁,B.z₂)) ?_ ?_).symm
    · simp only
      linarith [h1.1]
    · simp only
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  have near_pos (x : ℝ) (hx : |x-1| ≤ box/s) : 0 < x := by
    linarith [(abs_le.1 (hx.trans hr)).1]
  refine ⟨B.zF, B.z₁, B.z₂, relaxed_congr B2 B4 B5 rfl rfl rfl B6, ?_, ?_, ?_, ?_⟩
  · change (repulsive g s 1 1 1).HF 1 - (repulsive g s 1 1 1).HH 1 1 ≤ -(3/4)*W T0
    rw [evF 1 one_pos, one_H]
    have h1 := (abs_le.1 (unit_difference hb hs5 adm)).2
    have h2 := hs₂ s k2 _ _ _ adm
    have h3 : unitGap 2*W √3 ≤ W T0/4 := by
      have h4 : (unitGap 2+1)*W √3 ≤ W T0/4 := by
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h5 : 0 < W √3 := Branch.env_pos adm (by positivity)
      linarith
    linarith
  · change (repulsive g s 1 1 1).HH 1 1 - (repulsive g s 1 1 1).HH B.z₁ B.z₂ ≤ W T0/4
    rw [one_H, val_H]
    have h1 := hH.2.2.1
    have h2 : C*W T0^2 ≤ W T0/4 := by
      have := mul_le_mul_of_nonneg_right small2 pos.le
      linarith
    linarith
  · have h1 := hF.2.1
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hs0 (by positivity)]
    nlinarith
  · intro x hx
    have h1 := hF.2.2.2 x (by rwa [mem_closedBall, Real.dist_eq])
    have h2 := ball_subset_closedBall hF.1
    rw [mem_closedBall, Real.dist_eq] at h2
    rw [evF x (near_pos x hx), evF B.zF (near_pos _ h2)]
    simpa only [Real.norm_eq_abs, sq_abs] using h1

/-! ### All exponents -/

/-- Section 3 for a purely repulsive power (exponent ratio two, weight zero) and for the
Gaussian. -/
theorem exists_repulsive (gaussian : Bool) : ∃ box₀ > 0, ∀ box, 0 < box → box ≤ box₀ →
    ∃ (s₀ : ℝ) (M : ℝ → Model), 4 < s₀ ∧
      (gaussian = true → ContinuousOn (fun s => (M s).zF) (Set.Ici s₀)) ∧
      ∀ s, s₀ ≤ s → (M s).b = 2 ∧ (M s).s = s ∧ (M s).gaussian = gaussian ∧ (M s).u = 0 ∧
        (M s).allowed ∧ (M s).relaxed box ∧
        (M s).HF 1 - (M s).HH 1 1 ≤ -(3/4)*(M s).W ideal ∧
        (M s).HH 1 1 - (M s).gH ≤ (M s).W ideal / 4 := by
  obtain ⟨box₀, h0, h1, all⟩ := repulsive_at gaussian
  refine ⟨box₀, h0, fun box hbox hbox' => ?_⟩
  obtain ⟨s₀, h5, hs₀⟩ := all box hbox hbox'
  choose! zF z₁ z₂ rel gap saving near low using hs₀
  refine ⟨s₀, fun s => repulsive gaussian s (zF s) (z₁ s) (z₂ s), by linarith, ?_,
    fun s hs => ⟨rfl, rfl, rfl, rfl, repulsive_allowed _ (by linarith) _ _ _, rel s hs, gap s hs,
      saving s hs⟩⟩
  rintro rfl
  have hc : box ≤ s₀/4 := by linarith
  exact argmin_continuous (f := fun s z => (repulsive true s 1 1 1).HF z) (by linarith) hbox hc
    (Branch.kap_pos (by norm_num : (1:ℝ) < 2))
    (gaussian_enthalpy_continuous.mono (prod_mono (Ici_subset_Ici.2 h5) Subset.rfl)) near low

end Crystal.Main
