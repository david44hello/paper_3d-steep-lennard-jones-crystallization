-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Numbers

/-! The change of units between the normalized parameter `u` and the physical pressure, and its
inverse. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

variable {b s u p : ℝ}

theorem aa_pos (hb : 0 < b) (hu : 0 < u) : 0 < aa b s u := Real.rpow_pos_of_pos (div_pos hu hb) _

theorem hasDerivAt_aa (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (aa b s) (aa b s u/((b-1)*s*u)) u := by
  have hb0 : 0 < b := by linarith
  have h : 0 < u/b := div_pos hu hb0
  have hd : (b-1)*s ≠ 0 := (mul_pos (by linarith) hs).ne'
  refine (((hasDerivAt_id u).div_const b).rpow_const (p := 1/((b-1)*s))
    (Or.inl h.ne')).congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one h.ne', aa]
  have hb1 : b - 1 ≠ 0 := by linarith
  field_simp

theorem hasDerivAt_Pn (b s u : ℝ) : HasDerivAt (Pn b s) (dP s) u := by
  have h := (((hasDerivAt_id u).mul_const (2+√2^(-s))).const_sub
    (b*(2+√2^(-(b*s))))).const_mul (√2*s)
  refine h.congr_deriv ?_
  rw [dP]; ring

/-- The derivative of the physical pressure in `u`. -/
theorem pp_deriv (hb : 1 < b) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (pp b s) (-(aa b s u)^(-(b*s)-3)*
      (√2*s*(2+√2^(-s)) + (b*s+3)*Pn b s u/((b-1)*s*u))) u := by
  have ha : 0 < aa b s u := aa_pos (by linarith) hu
  have hb1 : b - 1 ≠ 0 := by linarith
  refine ((hasDerivAt_Pn b s u).mul ((hasDerivAt_aa hb hs hu).rpow_const (p := -(b*s)-3)
    (Or.inl ha.ne'))).congr_deriv ?_
  rw [Real.rpow_sub_one ha.ne', dP]
  field_simp
  ring

theorem slope_pos (hb : 1 < b) (hs : 0 < s) (hu : u ∈ Ioc 0 (umax b s)) :
    0 < √2*s*(2+√2^(-s)) + (b*s+3)*Pn b s u/((b-1)*s*u) := by
  have h1 := sqrt_two_rpow_pos (-s)
  have h2 := Pn_nonneg hs.le hu.2
  have h3 : 0 < (b-1)*s*u := mul_pos (mul_pos (by linarith) hs) hu.1
  have h4 : 0 ≤ (b*s+3)*Pn b s u/((b-1)*s*u) :=
    div_nonneg (mul_nonneg (by nlinarith) h2) h3.le
  positivity

theorem deriv_pp_neg (hb : 1 < b) (hs : 0 < s) (hu : u ∈ Ioc 0 (umax b s)) :
    deriv (pp b s) u < 0 := by
  rw [(pp_deriv hb hs hu.1).deriv]
  exact mul_neg_of_neg_of_pos
    (neg_lt_zero.2 (Real.rpow_pos_of_pos (aa_pos (by linarith) hu.1) _)) (slope_pos hb hs hu)

theorem pp_anti (hb : 1 < b) (hs : 0 < s) : StrictAntiOn (pp b s) (Ioc 0 (umax b s)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun _ hu => (pp_deriv hb hs hu.1).continuousAt.continuousWithinAt)
    fun _ hu => deriv_pp_neg hb hs (interior_subset hu)

theorem aa_tendsto_zero (hb : 1 < b) (hs : 0 < s) : Tendsto (aa b s) (𝓝[>] 0) (𝓝[>] 0) := by
  have hk : 0 < 1/((b-1)*s) := one_div_pos.2 (mul_pos (by linarith) hs)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : ContinuousAt (aa b s) 0 :=
      (continuousAt_id.div_const b).rpow_const (Or.inr hk.le)
    have h0 : aa b s 0 = 0 := by rw [aa, zero_div, Real.zero_rpow hk.ne']
    rw [ContinuousAt, h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact aa_pos (by linarith) hu

theorem pp_tendsto_top (hb : 1 < b) (hs : 0 < s) : Tendsto (pp b s) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (Pn b s) (𝓝[>] 0) (𝓝 (Pn b s 0)) :=
    (hasDerivAt_Pn b s 0).continuousAt.mono_left nhdsWithin_le_nhds
  have h2 : 0 < Pn b s 0 := by
    have := sqrt_two_rpow_pos (-(b*s))
    rw [Pn, zero_mul, sub_zero]; positivity
  exact h1.pos_mul_atTop h2 ((tendsto_rpow_neg_nhdsGT_zero
    (by nlinarith : -(b*s)-3 < 0)).comp (aa_tendsto_zero hb hs))

theorem pp_umax (b s : ℝ) : pp b s (umax b s) = 0 := by rw [pp, Pn_umax, zero_mul]

theorem pp_nonneg (hb : 1 < b) (hs : 0 < s) (hu : u ∈ Ioc 0 (umax b s)) : 0 ≤ pp b s u :=
  mul_nonneg (Pn_nonneg hs.le hu.2) (Real.rpow_nonneg (aa_pos (by linarith) hu.1).le _)

theorem pp_image (hb : 1 < b) (hs : 0 < s) : pp b s '' Ioc 0 (umax b s) = Ici 0 := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact pp_nonneg hb hs hu
  · intro p hp
    obtain ⟨u, h1, h2⟩ := (((pp_tendsto_top hb hs).eventually_ge_atTop p).and
      (Ioo_mem_nhdsGT (umax_pos hb hs.le))).exists
    have h3 : ContinuousOn (pp b s) (Icc u (umax b s)) := fun v hv =>
      (pp_deriv hb hs (h2.1.trans_le hv.1)).continuousAt.continuousWithinAt
    obtain ⟨v, hv, hpv⟩ := intermediate_value_Icc' h2.2.le h3 ⟨by rw [pp_umax]; exact hp, h1⟩
    exact ⟨v, ⟨h2.1.trans_le hv.1, hv.2⟩, hpv⟩

/-- The physical pressure is a strictly decreasing map of `(0, umax]` onto `[0, ∞)`. -/
theorem pressure_range (hb : 1 < b) : IN1 b :=
  ⟨1, fun s hs => ⟨pp_anti hb (by linarith), pp_image hb (by linarith)⟩⟩

/-- The parameter `u` that belongs to a physical pressure. -/
def UU (b s p : ℝ) : ℝ := Function.invFunOn (pp b s) (Ioc 0 (umax b s)) p

theorem exists_u (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) :
    ∃ u ∈ Ioc 0 (umax b s), pp b s u = p := by
  have h : p ∈ pp b s '' Ioc 0 (umax b s) := by rw [pp_image hb hs]; exact hp
  exact h

theorem UU_mem (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : UU b s p ∈ Ioc 0 (umax b s) :=
  Function.invFunOn_mem (exists_u hb hs hp)

theorem pp_UU (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : pp b s (UU b s p) = p :=
  Function.invFunOn_eq (exists_u hb hs hp)

theorem UU_pp (hb : 1 < b) (hs : 0 < s) (hu : u ∈ Ioc 0 (umax b s)) : UU b s (pp b s u) = u :=
  (pp_anti hb hs).injOn (UU_mem hb hs (pp_nonneg hb hs hu)) hu
    (pp_UU hb hs (pp_nonneg hb hs hu))

theorem UU_zero (hb : 1 < b) (hs : 0 < s) : UU b s 0 = umax b s := by
  rw [← pp_umax b s]; exact UU_pp hb hs ⟨umax_pos hb hs.le, le_rfl⟩

/-- Comparing a parameter with `u` is comparing the pressures in the opposite order. -/
theorem UU_lt_iff (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) (hu : u ∈ Ioc 0 (umax b s)) :
    UU b s p < u ↔ pp b s u < p := by
  rw [← (pp_anti hb hs).lt_iff_gt hu (UU_mem hb hs hp), pp_UU hb hs hp]

theorem lt_UU_iff (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) (hu : u ∈ Ioc 0 (umax b s)) :
    u < UU b s p ↔ p < pp b s u := by
  rw [← (pp_anti hb hs).lt_iff_gt (UU_mem hb hs hp) hu, pp_UU hb hs hp]

theorem UU_anti (hb : 1 < b) (hs : 0 < s) : StrictAntiOn (UU b s) (Ici 0) :=
  fun p hp q hq hpq => by
    rw [UU_lt_iff hb hs hq (UU_mem hb hs hp), pp_UU hb hs hp]; exact hpq

theorem UU_continuous (hb : 1 < b) (hs : 0 < s) : ContinuousOn (UU b s) (Ici 0) := by
  intro p hp
  have h0 := UU_mem hb hs hp
  refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 : max v (UU b s p/2) ∈ Ioc 0 (umax b s) :=
      ⟨lt_max_of_lt_right (by linarith [h0.1]), max_le (hv.le.trans h0.2) (by linarith [h0.1, h0.2])⟩
    have h2 : max v (UU b s p/2) < UU b s p := max_lt hv (by linarith [h0.1])
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds ((lt_UU_iff hb hs hp h1).1 h2))] with q hq hq'
    exact (le_max_left _ _).trans_lt ((lt_UU_iff hb hs hq h1).2 hq')
  · rcases lt_or_ge (umax b s) v with h | h
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (UU_mem hb hs hq).2.trans_lt h
    · have h1 : v ∈ Ioc 0 (umax b s) := ⟨h0.1.trans hv, h⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds ((UU_lt_iff hb hs hp h1).1 hv))] with q hq hq'
      exact (UU_lt_iff hb hs hq h1).2 hq'

theorem UU_deriv (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) :
    HasDerivWithinAt (UU b s) (deriv (pp b s) (UU b s p))⁻¹ (Ici 0) p := by
  have h0 := UU_mem hb hs hp
  have h1 := (pp_deriv hb hs h0.1).differentiableAt.hasDerivAt
  have h2 : Tendsto (UU b s) (𝓝[Ici 0] p) (𝓝[univ] (UU b s p)) := by
    rw [nhdsWithin_univ]; exact UU_continuous hb hs p hp
  exact (h1.hasFDerivAt_equiv (deriv_pp_neg hb hs h0).ne).hasFDerivWithinAt.of_local_left_inverse
    h2 hp (by filter_upwards [self_mem_nhdsWithin] with q hq using pp_UU hb hs hq)

theorem UU_tendsto (hb : 1 < b) (hs : 0 < s) : Tendsto (UU b s) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with p hp
    exact hv.trans (UU_mem hb hs hp).1
  · have h1 : min v (umax b s) ∈ Ioc 0 (umax b s) :=
      ⟨lt_min hv (umax_pos hb hs.le), min_le_right _ _⟩
    filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop (pp b s (min v (umax b s)))]
      with p hp hp'
    exact ((UU_lt_iff hb hs hp h1).2 hp').trans_le (min_le_left _ _)
  · filter_upwards [eventually_ge_atTop 0] with p hp
    exact (UU_mem hb hs hp).1

/-- The physical pressure has a strictly decreasing, continuous and differentiable inverse on
`[0, ∞)`, which tends to zero at infinity. -/
theorem pp_inv (hb : 1 < b) (hs : 0 < s) : ∃ U : ℝ → ℝ,
    (∀ p ≥ 0, U p ∈ Ioc 0 (umax b s) ∧ pp b s (U p) = p) ∧
    (∀ u ∈ Ioc 0 (umax b s), U (pp b s u) = u) ∧ StrictAntiOn U (Ici 0) ∧
    ContinuousOn U (Ici 0) ∧
    (∀ p ≥ 0, HasDerivWithinAt U (deriv (pp b s) (U p))⁻¹ (Ici 0) p) ∧
    Tendsto U atTop (𝓝[>] 0) :=
  ⟨UU b s, fun _ hp => ⟨UU_mem hb hs hp, pp_UU hb hs hp⟩, fun _ hu => UU_pp hb hs hu,
    UU_anti hb hs, UU_continuous hb hs, fun _ hp => UU_deriv hb hs hp, UU_tendsto hb hs⟩

end Crystal.Pure
