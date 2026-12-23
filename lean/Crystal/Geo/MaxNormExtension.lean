-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! Representation of a linear functional that is bounded by a maximum norm. -/

@[expose] public section
noncomputable section
namespace Crystal.Geo

/-- The coefficients of a linear functional on `ι → ℝ` have absolute sum at most its norm bound. -/
theorem sum_abs_coeff_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) →ₗ[ℝ] ℝ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ w, |F w| ≤ K * ‖w‖) : ∑ e, |F (Pi.single e 1)| ≤ K := by
  set w : ι → ℝ := fun e => SignType.sign (F (Pi.single e 1)) with hw
  have hFw : F w = ∑ e, |F (Pi.single e 1)| := by
    rw [LinearMap.pi_apply_eq_sum_univ F w]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs : (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [hs, smul_eq_mul, hw]
    exact sign_mul_self _
  have hnorm : ‖w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e => ?_
    rcases lt_trichotomy (F (Pi.single e 1)) 0 with hc | hc | hc <;> simp [hw, hc]
  calc ∑ e, |F (Pi.single e 1)| = F w := hFw.symm
    _ ≤ |F w| := le_abs_self _
    _ ≤ K * ‖w‖ := h w
    _ ≤ K := mul_le_of_le_one_right hK hnorm

/-- A linear functional `f` with `|f v| ≤ K * max_e |(T v) e|` is a combination of the
coordinates of `T` whose coefficients have absolute sum at most `K`. -/
theorem l1_rep {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] ι → ℝ)
    (f : V →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (h : ∀ v, |f v| ≤ K * ‖T v‖) :
    ∃ b : ι → ℝ, (∀ v, f v = ∑ e, b e * T v e) ∧ ∑ e, |b e| ≤ K := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
    T.range_rangeRestrict
  have hgT : ∀ w : LinearMap.range T, T (g w) = w := fun w => by
    have := LinearMap.congr_fun hg w
    simpa using congrArg Subtype.val this
  have hfg : ∀ v, f (g (T.rangeRestrict v)) = f v := fun v => by
    have h0 : T (g (T.rangeRestrict v) - v) = 0 := by
      rw [map_sub, hgT]
      simp
    have h1 := h (g (T.rangeRestrict v) - v)
    rw [h0, norm_zero, mul_zero, map_sub] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have hbound : ∀ w : LinearMap.range T, ‖(f ∘ₗ g) w‖ ≤ K * ‖w‖ := fun w => by
    have := h (g w)
    rw [hgT] at this
    simpa using this
  obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range T)
    ((f ∘ₗ g).mkContinuous K hbound)
  have hFK : ∀ w, |F w| ≤ K * ‖w‖ := fun w => by
    have h1 := F.le_opNorm w
    have h2 : ‖F‖ ≤ K := hFn ▸ LinearMap.mkContinuous_norm_le _ hK hbound
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
  refine ⟨fun e => F (Pi.single e 1), fun v => ?_, sum_abs_coeff_le F.toLinearMap hK hFK⟩
  have h1 : F (T v) = f v := by
    have := hF (T.rangeRestrict v)
    rw [← hfg v]
    simpa using this
  rw [← h1]
  have h2 := LinearMap.pi_apply_eq_sum_univ F.toLinearMap (T v)
  refine h2.trans (Finset.sum_congr rfl fun e _ => ?_)
  have hs : (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [hs, smul_eq_mul, mul_comm]
  rfl

end Crystal.Geo
