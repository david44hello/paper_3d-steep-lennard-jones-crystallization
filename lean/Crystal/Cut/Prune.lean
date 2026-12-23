-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.Defs
public import Crystal.Cut.PrunePairs

/-!
# The energy of pruning

For large exponents the repulsion at distances below one grows exponentially in the exponent.
It pays for all attraction and for every quantity that is linear in the exponent.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace Pruning

/-- An exponential function eventually exceeds any linear one. -/
theorem linear_power {ρ : ℝ} (hρ : 1 < ρ) (k m : ℝ) : ∀ᶠ s : ℝ in atTop, k * s + m ≤ ρ ^ s := by
  have hl := Real.log_pos hρ
  have hl2 : 0 < Real.log ρ^2 := pow_pos hl 2
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (2 * (|k| + |m|) / Real.log ρ^2)] with s h₁ h₂
  have h₀ : 0 ≤ s := by linarith only [h₁]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hρ)]
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (mul_nonneg hl.le h₀))
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl2).mp h₂) h₀
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self k) h₀
  have h₅ := (le_abs_self m).trans (le_mul_of_one_le_right (abs_nonneg m) h₁)
  nlinarith only [h₃,h₄,h₅,mul_nonneg hl.le h₀]

/-- Uniform growth of the repulsion on an interval that ends below one. -/
theorem repulsion {b η : ℝ} (hb : 1 < b) (hη : 0 < η) (k m : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
      ∀ r, 0 < r → r ≤ 1/(1+η) → k * s + m ≤ A.W r := by
  have hq : 1 < 1+η := by linarith only [hη]
  have hq₀ := zero_lt_one.trans hq
  have hb' := sub_pos.mpr hb
  have ht : 1/(1+η) < 1 := (div_lt_one hq₀).mpr hq
  have ht₀ : 0 < 1/(1+η) := by positivity
  have hg : 1 < Real.exp (1 - (1/(1+η))^2) :=
    Real.one_lt_exp_iff.mpr (sub_pos.mpr (pow_lt_one₀ ht₀.le ht two_ne_zero))
  filter_upwards [eventually_gt_atTop 0,linear_power hq k m,linear_power hg k m,
    linear_power (Real.one_lt_rpow hq hb') 0 (b+1)] with s hs e₁ e₂ e₃ A hAb hAs ha r hr hrt
  rw [zero_mul,zero_add,← Real.rpow_mul hq₀.le] at e₃
  have pow {a : ℝ} (h : 0 < a) : (1+η)^a ≤ r^(-a) := by
    have h' := Real.rpow_le_rpow_of_nonpos hr hrt (neg_nonpos.mpr h.le)
    rwa [one_div,Real.inv_rpow hq₀.le,Real.rpow_neg hq₀.le,inv_inv] at h'
  unfold Model.W
  cases h : A.gaussian
  · simp only [Bool.false_eq_true,ite_false,hAb,hAs]
    have hu := Exceptional.upper ha h
    rw [hAb] at hu
    have p₁ := pow hs
    have p₂ := e₃.trans (pow (mul_pos hb' hs))
    have p₀ : 0 < r^(-s) := Real.rpow_pos_of_pos hr _
    rw [show -(b*s) = -((b-1)*s) + -s by ring,Real.rpow_add hr]
    have p₃ := mul_le_mul_of_nonneg_right p₂ p₀.le
    linarith only [e₁,p₁,p₃,mul_le_mul_of_nonneg_right hu p₀.le]
  · simp only [ite_true,hAs]
    refine e₂.trans ?_
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have h' := pow_le_pow_left₀ hr.le hrt 2
    linarith only [mul_le_mul_of_nonneg_left h' hs.le]

/-- The pressure grows at most linearly in the exponent. -/
theorem pressure_upper {A : Model} (ha : A.allowed) : A.P ≤ 12 * A.b * A.s := by
  have hs : 0 < A.s := by linarith only [ha.2.1]
  have hb := zero_lt_one.trans ha.1
  have hbs := mul_pos hb hs
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hv : 2/3 ≤ vCell := by
    unfold vCell
    rw [le_div_iff₀ (zero_lt_one.trans hr)]
    have : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [this]
  have cell := mul_le_mul_of_nonneg_left hv (show 0 ≤ 12 * A.b * A.s by positivity)
  unfold Model.P
  split
  · rw [div_le_iff₀ ScaleTerms.vpos]
    have e : Real.exp (-A.s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs])
    linarith only [cell,mul_le_mul_of_nonneg_left e hs.le,mul_le_mul_of_nonneg_right ha.1.le hs.le]
  next h =>
    rw [div_le_iff₀ ScaleTerms.vpos]
    have hu := (ha.2.2 (Bool.eq_false_iff.mpr h)).1
    have x := Real.rpow_le_one_of_one_le_of_nonpos hr.le (neg_nonpos.mpr hbs.le)
    have y := mul_nonneg hs.le (mul_nonneg hu
      (show 0 ≤ 2 + Real.sqrt 2 ^ (-A.s) by positivity))
    linarith only [cell,y,mul_le_mul_of_nonneg_left x hbs.le,hbs]

/-- The amount to be paid for each removed site grows at most linearly in the exponent. -/
theorem price_upper {A : Model} (ha : A.allowed) {c : ℝ} (hc' : c ≤ 1) :
    A.ref + 3 * c * (1 + A.P) ≤ 48 * A.b * A.s + 12 := by
  have hP := Reduction.monotonePressure ha
  have hs : 0 < A.s := by linarith only [ha.2.1]
  have hr : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have w := (upper_tail ha hr).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hs.le))
  have v : vCell ≤ 1 := by
    unfold vCell
    exact div_le_one_of_le₀ hr (by positivity)
  unfold Model.ref
  linarith only [w,Exceptional.unit ha,pressure_upper ha,mul_le_mul_of_nonneg_left v hP,
    mul_le_mul_of_nonneg_right hc' (show 0 ≤ 1 + A.P by linarith only [hP])]

end Pruning
open Pruning

/-- The energy of pruning, uniformly in the normalized parameter. -/
theorem prune {b η R : ℝ} (hb : 1 < b) (hη : 0 < η) (hη' : η < 1 / 100) :
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed → ∀ X : Periodic,
      ∃ Y Z : Periodic, Pruned X Y Z η R ∧ ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        ((Y.n : ℝ) - Z.n) * (A.ref + 3 * c * (1 + A.P)) ≤ Y.total A.W - Z.total A.W := by
  filter_upwards [eventually_ge_atTop 8,repulsion hb hη (48*b) (12 + 3*(b*cubeMass))]
    with s hs growth A hAb hAs ha X
  have hq : 0 < 1+η := by linarith only [hη]
  have half : (1:ℝ)/2 ≤ 1/(1+η) := one_div_le_one_div_of_le hq (by linarith only [hη'])
  have short : 1/(1+η) ≤ 1 := (div_le_one hq).mpr (by linarith only [hη])
  obtain ⟨Y,sites,period,large⟩ := enlarge X (max R 1)
  have large₁ : ∀ j, j ≠ 0 → 1 ≤ ‖Y.shift j‖ := fun j hj => (le_max_right _ _).trans (large j hj)
  obtain ⟨T,hT,hn,sep,cover⟩ := maximal_orbit Y fun j hj => short.trans (large₁ j hj)
  refine ⟨Y,restrict Y T hn hT,⟨sites,period,rfl,rfl,hT,
    fun j hj => (le_max_left _ _).trans (large j hj),sep,?_⟩,fun c hc hc' => ?_⟩
  · rintro _ ⟨y,hy,j,rfl⟩
    by_cases h : y ∈ T
    · exact ⟨_,⟨y,h,j,rfl⟩,.inr rfl⟩
    · obtain ⟨z,hz,hd⟩ := cover y hy h
      exact ⟨z + Y.shift j,orbit_shift hz j,.inl (by rwa [dist_add_right])⟩
  have hbs : 0 ≤ b * s := mul_nonneg (zero_lt_one.trans hb).le (by linarith only [hs])
  have mass := mul_nonneg (zero_lt_one.trans hb).le cubeMass_nn
  have low := prune_lower (H := 48*b*s + (12 + 3*(b*cubeMass))) ha (hAs ▸ hs) large₁ half
    (growth A hAb hAs ha) (by rw [hAb]; linarith only [hbs,mass]) hT sep cover
  have price := price_upper ha hc'
  rw [hAb,hAs] at price
  rw [hAb] at low
  have less : (0:ℝ) ≤ Y.reps.card - T.card :=
    sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hT)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ less) low
  linarith only [price]

end Crystal.Defect
