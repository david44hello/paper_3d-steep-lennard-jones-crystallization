-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.NearCoef
public import Crystal.Tail.NearTools
public import Crystal.Tail.PureSiteValues
public import Crystal.Patch.ResidualDefs

/-! The coefficients of the truncated residual give its derivative along every homogeneous change of
the bond lengths, and they are small for large exponents. -/

@[expose] public section
noncomputable section
open Metric Set Filter Topology
open scoped Classical InnerProductSpace
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Lin Adz Feas mem_EP)
open Crystal.Patch (Variation)

seal B

variable {q : Cr} {z ζ : ℝ × ℝ} {W A : ℝ → ℝ} {P K b s : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {m : ℕ}
  {x k l : Ix}

/-! ### The pure crystal as a chart -/

theorem relax_bar (a : ℤ → ℤ) (z : ℝ × ℝ) (i : Ix) :
    Cells.relax z (bar a (1,1) i) = bar a z i := by
  have h1 : hcpH (1,1) = √(2/3) := by unfold hcpH; norm_num
  have h2 : √(2/3) ≠ (0:ℝ) := by positivity
  ext j
  fin_cases j
  · simp [Cells.relax, bar]
  · simp [Cells.relax, bar]
  · simp only [Cells.relax, bar, h1]
    simp
    field_simp

/-- Close to the origin the labels of a pure crystal are close to those of the unit crystal. -/
theorem pt_near_unit {t : ℝ} (hz : ‖z - (1,1)‖ ≤ t) (ht : t ≤ 1/10) {i : Ix}
    (hi : (q3 (off q) 0 i : ℝ) ≤ 3*5^2) : dist (pt q z i) (bar (off q) (1,1) i) ≤ 25*t := by
  have h1 : |z.1 - 1| ≤ t := (norm_fst_le (z - (1,1))).trans hz
  have h2 : |z.2 - 1| ≤ t := (norm_snd_le (z - (1,1))).trans hz
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h1
  have h3 := Cells.norm_relax_sub_le h1 h2 ht (bar (off q) (1,1) i)
  rw [relax_bar, ← pt_eq_bar, ← dist_eq_norm] at h3
  have h4 : ‖bar (off q) (1,1) i‖ ≤ 5 := by
    have h5 := (dq_le_iff (off q) 0 i (by norm_num : (0:ℝ) ≤ 5)).2 hi
    unfold dq at h5
    rwa [← pt_eq_bar, pt_origin, dist_zero_left] at h5
  exact h3.trans (by nlinarith)

/-- A pure crystal with bond lengths close to `1` is a chart of itself. -/
theorem pure_chart {t : ℝ} (hz : ‖z - (1,1)‖ ≤ t) (ht : t ≤ 1/1000) :
    Chart (range (pt q z)) (pt q z 0) 5 (25*t) (off q) (pt q z) := by
  have hz' : ‖z - (1,1)‖ ≤ 1/1000 := hz.trans ht
  refine ⟨isWord_off q, rfl, fun i _ => mem_range_self i, (pt_inj hz').injOn, ?_,
    IsometryEquiv.refl E3, fun i hi => pt_near_unit hz (by linarith) hi⟩
  rintro _ ⟨i, rfl⟩ hd
  refine ⟨i, ?_, rfl⟩
  have h1 := (sqd_bounds (q := q) hz' i).1
  rw [pt_origin, dist_zero_right, norm_pt_eq hz' i] at hd
  have h2 : sqd q i z ≤ 4^2 := by
    have := (Real.sqrt_le_left (by norm_num)).1 (show √(sqd q i z) ≤ 4 by linarith)
    exact this
  have h3 : (q3 (off q) 0 i : ℝ) = 3*nn q i := by
    have e1 := bar_dist_sq_one (off q) 0 i
    rw [← pt_eq_bar, pt_origin, dist_zero_left, norm_pt_one,
      Real.sq_sqrt (nn_nonneg q i)] at e1
    linarith
  rw [h3]
  linarith

/-- The truncated residual of a pure crystal as a function of the lengths of its labels. -/
theorem r0_labels {t : ℝ} (hz : ‖z - (1,1)‖ ≤ t) (ht : t ≤ 1/1250) (ht' : 25*t ≤ rhoC)
    (W : ℝ → ℝ) (P : ℝ) : r0 W P q z = labRes W P (off q) (pt q z) :=
  (pure_chart hz (by linarith)).res0_labels le_rfl (by linarith) ht' W P

/-! ### Derivatives of the lengths -/

/-- The labels of a pure crystal move with a definite velocity when the bond lengths change. -/
theorem exists_velocity (hz : Adz q (1/1000) z) (ζ : ℝ × ℝ) :
    ∃ u : Ix → E3, ∀ i, HasDerivAt (fun t : ℝ => pt q (z + t•ζ) i) (u i) 0 := by
  have hb := Paths.adz_bounds hz
  have h1 : HasDerivAt (fun t : ℝ => (z + t•ζ).1) ζ.1 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const ζ.1).const_add z.1
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => (z + t•ζ).2) ζ.2 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const ζ.2).const_add z.2
    simpa using this
  have h3 := (h2.pow 2).sub ((h1.pow 2).div_const 3)
  obtain ⟨c, h4⟩ : ∃ c, HasDerivAt (fun t : ℝ => √((z + t•ζ).2^2 - (z + t•ζ).1^2/3)) c 0 :=
    ⟨_, h3.sqrt (by
      have : 0 < z.2^2 - z.1^2/3 := by linarith [hb.2.1]
      simpa using this.ne')⟩
  refine ⟨fun i => ζ.1 • (!₂[(i.1:ℝ) + i.2.1/2 + off q i.2.2/2, √3/2*i.2.1 + √3/6*off q i.2.2, 0]
      : E3) + c • (!₂[0, 0, (i.2.2:ℝ)] : E3), fun i => ?_⟩
  have h5 := (h1.smul_const (!₂[(i.1:ℝ) + i.2.1/2 + off q i.2.2/2,
    √3/2*i.2.1 + √3/6*off q i.2.2, 0] : E3)).add (h4.smul_const (!₂[0, 0, (i.2.2:ℝ)] : E3))
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  ext j
  fin_cases j
  · simp [pt]
  · simp [pt]
  · simp [pt, hcpH, mul_comm]

/-- The derivative of the distance of two labels is their first variation. -/
theorem hasDerivAt_dz (hz : Adz q (1/1000) z) {u : Ix → E3}
    (hu : ∀ i, HasDerivAt (fun t : ℝ => pt q (z + t•ζ) i) (u i) 0) (hkl : k ≠ l) :
    HasDerivAt (fun t : ℝ => dz q (z + t•ζ) k l) (Lin q z u k l) 0 := by
  have h1 := ((hu l).sub (hu k)).norm_sq
  have hpos : 0 < ‖pt q z l - pt q z k‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h => hkl (Paths.pt_injective hz h).symm
  have h2 := h1.sqrt (by simpa using hpos.ne')
  have e1 : (fun t : ℝ => dz q (z + t•ζ) k l)
      = fun t => √(‖pt q (z + t•ζ) l - pt q (z + t•ζ) k‖^2) := by
    funext t
    rw [Real.sqrt_sq (norm_nonneg _), dz, dist_comm, dist_eq_norm]
  rw [e1]
  refine h2.congr_deriv ?_
  simp only [Pi.sub_apply, zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), Lin]
  field_simp

/-- The first variation of a contact is the change of its bond length. -/
theorem lin_contact (hz : Adz q (1/1000) z) {u : Ix → E3}
    (hu : ∀ i, HasDerivAt (fun t : ℝ => pt q (z + t•ζ) i) (u i) 0) (h : dsq3 q k l = 3) :
    Lin q z u k l = Patch.lengthChange ζ k l := by
  have hkl : k ≠ l := fun e => by
    rw [e, dsq3_eq_q3, q3_self] at h; norm_num at h
  have h1 := hasDerivAt_dz hz hu hkl
  have hb := Paths.adz_bounds hz
  have hb2 := abs_le.1 hz.2.1
  have hc : Continuous fun t : ℝ => z + t•ζ := by fun_prop
  have h0 : (fun t : ℝ => z + t•ζ) 0 = z := by simp
  have ev : ∀ᶠ t : ℝ in 𝓝 0, 0 < (z + t•ζ).1 ∧ 0 < (z + t•ζ).2 ∧
      (z + t•ζ).1^2 < 3*(z + t•ζ).2^2 := by
    refine (hc.fst.continuousAt.eventually (lt_mem_nhds ?_)).and
      ((hc.snd.continuousAt.eventually (lt_mem_nhds ?_)).and
        ((hc.fst.pow 2).continuousAt.eventually_lt (continuousAt_const.mul
          (hc.snd.pow 2).continuousAt) ?_))
    · simpa using hb.1
    · simp; linarith
    · simpa using hb.2.1
  have h2 : HasDerivAt (fun t : ℝ => dz q (z + t•ζ) k l) (Patch.lengthChange ζ k l) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => (if l.2.2 = k.2.2 then z.1 else z.2)
        + t*Patch.lengthChange ζ k l) (Patch.lengthChange ζ k l) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const (Patch.lengthChange ζ k l)).const_add
        (if l.2.2 = k.2.2 then z.1 else z.2)
      simpa using this
    refine h3.congr_of_eventuallyEq (ev.mono fun t ht => ?_)
    simp only [dz]
    rw [dist_contact_eq ht.1.le ht.2.1.le ht.2.2.le h]
    unfold Patch.lengthChange
    by_cases e : l.2.2 = k.2.2
    · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e.symm]; simp
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right (Ne.symm e)]; simp
  exact h1.unique h2

/-- The bond lengths of a pure crystal differ from `1` by at most the distance of the parameters. -/
theorem contact_near (hz : Adz q (1/1000) z) (h : dsq3 q k l = 3) :
    |dz q z k l - 1| ≤ ‖z - (1,1)‖ := by
  have hb := Paths.adz_bounds hz
  have hb2 := abs_le.1 hz.2.1
  rw [dz, dist_contact_eq hb.1.le (by linarith) hb.2.1.le h]
  split_ifs
  · exact norm_fst_le (z - (1,1))
  · exact norm_snd_le (z - (1,1))

theorem lengthChange_comm (ζ : ℝ × ℝ) (k l : Ix) :
    Patch.lengthChange ζ k l = Patch.lengthChange ζ l k := by
  unfold Patch.lengthChange
  simp only [eq_comm]

/-! ### The derivative of the truncated residual -/

theorem far_ne {y : Ix} (hy : y ∈ farIx (off q) x) : x ≠ y := fun e => by
  have := hy.1
  rw [e, q3_self] at this
  norm_num at this

/-- The coefficients give the derivative of the truncated residual of the pure crystal along every
change of the bond lengths. -/
theorem near_hom (hz : ‖z - (1,1)‖ < 1/1250) (hz' : 25*‖z - (1,1)‖ < rhoC)
    (hza : Adz q (1/1000) z) (hβ : FarFeas q z m K β) (hm : 2 ≤ m)
    (hW : ∀ k, dsq3 q 0 k = 3 → DifferentiableAt ℝ W (dz q z 0 k))
    (hW0 : ∀ d > 0, DifferentiableAt ℝ (W0 W) d)
    (hT : ∀ σ ∈ Labs (off q) MT 0, DifferentiableAt ℝ (DT P) (len tetLt (pt q z ∘ σ)))
    (hO : ∀ σ ∈ Labs (off q) MO 0, DifferentiableAt ℝ (DO W P) (len octLt (pt q z ∘ σ)))
    (ζ : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => r0 W P q (z + t•ζ))
      (∑ e ∈ EP q 0 m, aNear W P q z β 0 e.1 e.2*Patch.lengthChange ζ e.1 e.2) 0 := by
  obtain ⟨u, hu⟩ := exists_velocity hza ζ
  have h0 : z + (0:ℝ)•ζ = z := by simp
  have hc : Continuous fun t : ℝ => ‖z + t•ζ - (1,1)‖ := by fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝 0, r0 W P q (z + t•ζ) = labRes W P (off q) (pt q (z + t•ζ)) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖z + t•ζ - (1,1)‖ < min (1/1250) (rhoC/25) := by
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      change ‖z + (0:ℝ)•ζ - (1,1)‖ < _
      rw [h0, lt_min_iff]
      exact ⟨hz, by linarith⟩
    exact h1.mono fun t ht => by
      rw [lt_min_iff] at ht
      exact r0_labels le_rfl ht.1.le (by linarith [ht.2]) W P
  refine HasDerivAt.congr_of_eventuallyEq ?_ ev
  rw [sum_aNear hm (lengthChange_comm ζ) 0]
  unfold labRes
  have hd : ∀ {k l}, dsq3 q k l = 3 →
      HasDerivAt (fun t : ℝ => dz q (z + t•ζ) k l) (Patch.lengthChange ζ k l) 0 := fun {k l} h => by
    rw [← lin_contact hza hu h]
    exact hasDerivAt_dz hza hu fun e => by
      rw [e, dsq3_eq_q3, q3_self] at h; norm_num at h
  have hlen : ∀ {ι : Type} [Fintype ι] (lt : ι → ι → Prop) [Fintype (Ed lt)] {M : ι → ι → ℤ}
      {σ : ι → Ix}, σ ∈ Labs (off q) M 0 → (∀ e : Ed lt, M e.1.1 e.1.2 = 3) →
      HasDerivAt (fun t : ℝ => len lt (pt q (z + t•ζ) ∘ σ))
        (fun e => Patch.lengthChange ζ (σ e.1.1) (σ e.1.2)) 0 := by
    intro ι _ lt _ M σ hσ hM
    refine hasDerivAt_pi.2 fun e => ?_
    exact hd (by rw [dsq3_eq_q3, hσ.1, hM e])
  refine HasDerivAt.add (HasDerivAt.add (HasDerivAt.add (HasDerivAt.const_mul _ ?_)
    (HasDerivAt.div_const ?_ _)) (HasDerivAt.div_const ?_ _)) (HasDerivAt.const_mul _ ?_)
  · refine HasDerivAt.fun_sum fun k hk => ?_
    rw [mem_fs (ctIx_finite (isWord_off q) 0)] at hk
    have hk' : dsq3 q 0 k = 3 := by rw [dsq3_eq_q3]; exact hk
    have h1 : HasDerivAt W (deriv W (dz q z 0 k)) (dz q (z + (0:ℝ)•ζ) 0 k) := by
      rw [h0]; exact (hW k hk').hasDerivAt
    have h2 := h1.comp (0:ℝ) (hd hk')
    have h3 := (h2.sub_const (W 1)).sub (((hd hk').sub_const 1).const_mul (deriv W 1))
    rw [sub_mul]
    exact h3
  · refine HasDerivAt.fun_sum fun σ hσ => ?_
    rw [mem_fs (labs_finite (isWord_off q) MT_le 0)] at hσ
    refine HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hT σ hσ).hasFDerivAt
      (hlen tetLt hσ fun e => (tet_edge e).1) ?_
    rw [h0]
  · refine HasDerivAt.fun_sum fun σ hσ => ?_
    rw [mem_fs (labs_finite (isWord_off q) MO_le 0)] at hσ
    refine HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hO σ hσ).hasFDerivAt
      (hlen octLt hσ fun e => (oct_edge e).1) ?_
    rw [h0]
  · refine HasDerivAt.fun_sum fun y hy => ?_
    rw [mem_fs (farIx_finite (isWord_off q) 0)] at hy
    have hne := far_ne hy
    have h1 : HasDerivAt (W0 W) (deriv (W0 W) (dz q z 0 y)) (dz q (z + (0:ℝ)•ζ) 0 y) := by
      rw [h0]
      refine (hW0 _ ?_).hasDerivAt
      exact dist_pos.2 fun h => hne (Paths.pt_injective hza h)
    have h2 := h1.comp (0:ℝ) (hasDerivAt_dz hza hu hne)
    have h3 : ∑ e ∈ EP q 0 m, β 0 y e.1 e.2*Patch.lengthChange ζ e.1 e.2 = Lin q z u 0 y := by
      rw [(hβ 0 y hy).rep u]
      exact Finset.sum_congr rfl fun e he => by rw [lin_contact hza hu (mem_EP.1 he).2]
    rw [h3]
    exact h2

/-! ### Size of the coefficients -/

/-- The contact lengths of a labelled cell of the pure crystal are close to `1`. -/
theorem len_pure (hza : Adz q (1/1000) z) {ι : Type} [Fintype ι] (lt : ι → ι → Prop)
    [Fintype (Ed lt)] {M : ι → ι → ℤ} {σ : ι → Ix} (hσ : σ ∈ Labs (off q) M x)
    (hM : ∀ e : Ed lt, M e.1.1 e.1.2 = 3) : ‖len lt (pt q z ∘ σ) - 1‖ ≤ ‖z - (1,1)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  have h1 : dsq3 q (σ e.1.1) (σ e.1.2) = 3 := by rw [dsq3_eq_q3, hσ.1, hM e]
  exact contact_near hza h1

/-- A bound of the coefficients at the origin by the slopes of the interaction and of the cells. -/
theorem near_l1_zero (hβ : FarFeas q z m K β) (hs : ∀ x y k l, β x y k l = β x y l k)
    (hm : 2 ≤ m) {c₁ c₂ c₃ N : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hK : 0 ≤ K)
    (h1 : ∀ k, dsq3 q 0 k = 3 → |deriv W (dz q z 0 k) - deriv W 1| ≤ c₁)
    (hT : ∀ σ ∈ Labs (off q) MT 0, ‖fderiv ℝ (DT P) (len tetLt (pt q z ∘ σ))‖ ≤ c₂)
    (hO : ∀ σ ∈ Labs (off q) MO 0, ‖fderiv ℝ (DO W P) (len octLt (pt q z ∘ σ))‖ ≤ c₂)
    (h3 : ∀ y ∈ farIx (off q) 0, |deriv (W0 W) (dz q z 0 y)| ≤ c₃)
    (n1 : ((fs (ctIx (off q) 0)).card : ℝ) ≤ N) (n2 : ((fs (Labs (off q) MT 0)).card : ℝ) ≤ N)
    (n3 : ((fs (Labs (off q) MO 0)).card : ℝ) ≤ N) (n4 : ((fs (farIx (off q) 0)).card : ℝ) ≤ N) :
    ∑ e ∈ EP q 0 m, |aNear W P q z β 0 e.1 e.2| ≤ N*(c₁ + 2*c₂ + c₃*K) := by
  set δ : Ix → Ix → ℝ := fun k l => SignType.sign (aNear W P q z β 0 k l) with hδ
  have hδs : ∀ k l, δ k l = δ l k := fun k l => by simp only [hδ]; rw [aNear_symm hs]
  have hδ1 : ∀ k l, |δ k l| ≤ 1 := fun k l => by
    simp only [hδ]
    rcases lt_trichotomy (aNear W P q z β 0 k l) 0 with h | h | h
    · simp [sign_neg h]
    · simp [h]
    · simp [sign_pos h]
  have e1 : ∑ e ∈ EP q 0 m, |aNear W P q z β 0 e.1 e.2|
      = ∑ e ∈ EP q 0 m, aNear W P q z β 0 e.1 e.2*δ e.1 e.2 :=
    Finset.sum_congr rfl fun e _ => (self_mul_sign _).symm
  have hN : 0 ≤ N := (Nat.cast_nonneg _).trans n1
  have hbd : ∀ {α : Type} (S : Finset α) (f : α → ℝ) (c : ℝ), 0 ≤ c → (S.card : ℝ) ≤ N →
      (∀ i ∈ S, |f i| ≤ c) → |∑ i ∈ S, f i| ≤ N*c := fun S f c hc hS hf => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c hf).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hS hc
  have hsy : ∀ {ι : Type} (M : ι → ι → ℤ) [Fintype ι], (1:ℝ) ≤ symN M := fun M _ => by
    exact_mod_cast symN_pos M
  have hdiv : ∀ {a c t : ℝ}, |a| ≤ c → 1 ≤ t → |a/t| ≤ c := fun {a c t} h ht => by
    rw [abs_div, abs_of_pos (by linarith : 0 < t)]
    exact (div_le_self (abs_nonneg _) ht).trans h
  have hvec : ∀ {E : Type} [Fintype E] (v : E → ℝ), (∀ e, |v e| ≤ 1) → ‖v‖ ≤ 1 := fun v hv =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 hv
  rw [e1, sum_aNear hm hδs 0]
  have b1 := hbd (fs (ctIx (off q) 0))
    (fun k => (deriv W (dz q z 0 k) - deriv W 1)*δ 0 k) c₁ hc₁ n1 fun k hk => by
      rw [mem_fs (ctIx_finite (isWord_off q) 0)] at hk
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hδ1 _ _)).trans
        (h1 k (by rw [dsq3_eq_q3]; exact hk))
  have b2 := hbd (fs (Labs (off q) MT 0)) (fun σ => fderiv ℝ (DT P) (len tetLt (pt q z ∘ σ))
    fun e => δ (σ e.1.1) (σ e.1.2)) c₂ hc₂ n2 fun σ hσ => by
      rw [mem_fs (labs_finite (isWord_off q) MT_le 0)] at hσ
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (hvec _ fun e => hδ1 _ _)).trans (hT σ hσ)
  have b3 := hbd (fs (Labs (off q) MO 0)) (fun σ => fderiv ℝ (DO W P) (len octLt (pt q z ∘ σ))
    fun e => δ (σ e.1.1) (σ e.1.2)) c₂ hc₂ n3 fun σ hσ => by
      rw [mem_fs (labs_finite (isWord_off q) MO_le 0)] at hσ
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (hvec _ fun e => hδ1 _ _)).trans (hO σ hσ)
  have b4 := hbd (fs (farIx (off q) 0)) (fun y => deriv (W0 W) (dz q z 0 y)
    *∑ e ∈ EP q 0 m, β 0 y e.1 e.2*δ e.1 e.2) (c₃*K) (by positivity) n4 fun y hy => by
      rw [mem_fs (farIx_finite (isWord_off q) 0)] at hy
      rw [abs_mul]
      refine mul_le_mul (h3 y hy) ?_ (abs_nonneg _) hc₃
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
        (hβ 0 y hy).l1)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hδ1 _ _)
  have b2' := hdiv b2 (show (1:ℝ) ≤ 4*symN MT by linarith [hsy MT])
  have b3' := hdiv b3 (show (1:ℝ) ≤ 6*symN MO by linarith [hsy MO])
  rw [abs_le] at b1 b2' b3' b4
  nlinarith [b1.2, b2'.2, b3'.2, b4.2, mul_nonneg hN hc₁, mul_nonneg hN (mul_nonneg hc₃ hK)]

/-- The far labels of a pure crystal are at distance at least about `√(8/3)`. -/
theorem far_lower (hz : ‖z - (1,1)‖ ≤ 1/10) {y : Ix} (hy : y ∈ farIx (off q) 0) :
    T0*(1 - 5*‖z - (1,1)‖) ≤ dz q z 0 y := by
  have h1 : |z.1 - 1| ≤ ‖z - (1,1)‖ := norm_fst_le (z - (1,1))
  have h2 : |z.2 - 1| ≤ ‖z - (1,1)‖ := norm_snd_le (z - (1,1))
  have h3 := Cells.norm_relax_sub_le h1 h2 hz (bar (off q) (1,1) y)
  rw [relax_bar, ← pt_eq_bar] at h3
  have h4 : T0 ≤ ‖bar (off q) (1,1) y‖ := by
    have e1 := bar_dist_sq_one (off q) 0 y
    rw [← pt_eq_bar, pt_origin, dist_zero_left, pt_eq_bar] at e1
    have e2 : (8:ℝ) ≤ q3 (off q) 0 y := by exact_mod_cast hy.1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [T0_sq, e1]
    linarith
  have h5 := norm_sub_norm_le (bar (off q) (1,1) y) (pt q z y)
  rw [norm_sub_rev] at h5
  have h6 : dz q z 0 y = ‖pt q z y‖ := by rw [dz, pt_origin, dist_zero_left]
  rw [h6]
  have h7 : 0 ≤ 1 - 5*‖z - (1,1)‖ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h4 h7]

/-- The coefficients of the truncated residual give its first variation, and at each root their
absolute values add up to at most a constant times `s A(√(8/3))`. -/
theorem near_variation (hb : 1 < b) (C₀ : ℝ) (hK : 0 ≤ K) (hm : 2 ≤ m) : ∃ C > 0, ∃ s₀ > 0,
    ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      ∀ β : Ix → Ix → Ix → Ix → ℝ, (∀ x y k l, β x y k l = β x y l k) →
        (∀ π ∈ Sym q, ∀ x y k l, β (π x) (π y) (π k) (π l) = β x y k l) → FarFeas q z m K β →
        Variation q z m (C*s*A T0) (r0 W P q) (aNear W P q z β) := by
  have hρ := rhoC_pos
  obtain ⟨C₁, hC₁, s₁, hs₁, H1⟩ := relx_facts hb C₀ (κ := min (1/2000) (rhoC/50)) (by positivity)
  obtain ⟨C₂, hC₂, s₂, hs₂, H2⟩ := exists_nearBd hb
  obtain ⟨C₃, hC₃, H3⟩ := cell_taylor hb
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ q, ((fs (ctIx (off q) 0)).card : ℝ) ≤ N ∧
      ((fs (Labs (off q) MT 0)).card : ℝ) ≤ N ∧ ((fs (Labs (off q) MO 0)).card : ℝ) ≤ N ∧
      ((fs (farIx (off q) 0)).card : ℝ) ≤ N := by
    refine ⟨∑ q ∈ ({.F, .H} : Finset Cr), (((fs (ctIx (off q) 0)).card : ℝ)
      + (fs (Labs (off q) MT 0)).card + (fs (Labs (off q) MO 0)).card
      + (fs (farIx (off q) 0)).card), fun q => ?_⟩
    rw [Finset.sum_pair (by simp)]
    cases q <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [
      Nat.cast_nonneg (α := ℝ) (fs (ctIx (off .F) 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (Labs (off .F) MT 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (Labs (off .F) MO 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (farIx (off .F) 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (ctIx (off .H) 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (Labs (off .H) MT 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (Labs (off .H) MO 0)).card,
      Nat.cast_nonneg (α := ℝ) (fs (farIx (off .H) 0)).card]
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans (hN .F).1
  have hC₂' : 0 ≤ C₂ := by linarith
  have hC₀ := abs_nonneg C₀
  refine ⟨N*(C₁ + 2*(C₃*(C₂+1)*|C₀|) + 2*C₂*K) + 1, by positivity, max s₁ s₂, by positivity,
    fun s hs W A P h q z hz β hβs hβe hβ => ?_⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := H1 s ((le_max_left _ _).trans hs) W A P h q z hz
  have hn := H2 s ((le_max_right _ _).trans hs) W A P h
  have hs1 := hn.s1
  obtain ⟨-, -, T3, T4⟩ := H3 s hs1 W A P h
  have hA := hn.mid0
  have hz0 := norm_nonneg (z - (1,1))
  have k1 : ‖z - (1,1)‖ ≤ 1/2000 := z1.trans (min_le_left _ _)
  have k2 : ‖z - (1,1)‖ ≤ rhoC/50 := z1.trans (min_le_right _ _)
  have hza : Adz q (1/1000) z := ⟨z2.1.trans ((min_le_left _ _).trans (by norm_num)),
    z2.2.1.trans ((min_le_left _ _).trans (by norm_num)), z2.2.2⟩
  have hct : ∀ k l, dsq3 q k l = 3 → DifferentiableAt ℝ W (dz q z k l) ∧
      |deriv W (dz q z k l) - deriv W 1| ≤ C₁*s*A T0 := fun k l hkl => z5 _ (contact_near hza hkl)
  have lT : ∀ x, ∀ σ ∈ Labs (off q) MT x, ‖len tetLt (pt q z ∘ σ) - 1‖ ≤ ‖z - (1,1)‖ :=
    fun x σ hσ => len_pure hza tetLt hσ fun e => (tet_edge e).1
  have lO : ∀ x, ∀ σ ∈ Labs (off q) MO x, ‖len octLt (pt q z ∘ σ) - 1‖ ≤ ‖z - (1,1)‖ :=
    fun x σ hσ => len_pure hza octLt hσ fun e => (oct_edge e).1
  have hcell : C₃*(P + s^2*A (13/10))*‖z - (1,1)‖ ≤ C₃*(C₂+1)*|C₀| * s*A T0 := by
    have e1 : P + s^2*A (13/10) ≤ (C₂+1)*s := by linarith [hn.P1, hn.om]
    have e2 : 0 ≤ P + s^2*A (13/10) := add_nonneg hn.P0 hn.om0
    calc _ ≤ C₃*((C₂+1)*s)*(|C₀| * A T0/s) := by gcongr
      _ = C₃*(C₂+1)*|C₀| * 1 * A T0 := by field_simp
      _ ≤ C₃*(C₂+1)*|C₀| * s*A T0 := by gcongr
  refine ⟨⟨fun x k l hkl => aNear_supp hβ hm hkl, fun x k l => aNear_symm hβs,
    fun π hπ x k l => aNear_equi hza hβe hπ, fun x => ?_⟩, fun ζ _ => ?_⟩
  · -- the bound at the origin is carried to every root
    have h0 := near_l1_zero (W := W) (P := P) hβ hβs hm (c₁ := C₁*s*A T0)
      (c₂ := C₃*(C₂+1)*|C₀| * s*A T0) (c₃ := 2*C₂*s*A T0) (N := N)
      (by positivity) (by positivity) (by positivity) hK (fun k hk => (hct 0 k hk).2)
      (fun σ hσ => ((T3 _ ((lT 0 σ hσ).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (lT 0 σ hσ) (mul_nonneg hC₃.le
          (add_nonneg hn.P0 hn.om0)))).trans hcell)
      (fun σ hσ => ((T4 _ ((lO 0 σ hσ).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (lO 0 σ hσ) (mul_nonneg hC₃.le
          (add_nonneg hn.P0 hn.om0)))).trans hcell)
      (fun y hy => by
        have e1 := far_lower (q := q) (by linarith : ‖z - (1,1)‖ ≤ 1/10) hy
        have e2 : 1 ≤ dz q z 0 y := by nlinarith [T0_lower]
        have e3 := z4 _ e1
        calc _ ≤ C₂*s*A (dz q z 0 y) := hn.d1 _ e2
          _ ≤ C₂*s*(2*A T0) := by gcongr
          _ = _ := by ring)
      (hN q).1 (hN q).2.1 (hN q).2.2.1 (hN q).2.2.2
    obtain ⟨π, hπ, rfl⟩ := Paths.exists_sym_zero q x
    have h1 : ∑ e ∈ EP q (π 0) m, |aNear W P q z β (π 0) e.1 e.2|
        = ∑ e ∈ EP q 0 m, |aNear W P q z β 0 e.1 e.2| := by
      symm
      refine Finset.sum_equiv (π.prodCongr π) (fun e => ?_) fun e _ => ?_
      · exact (Paths.mem_EP_sym hπ (k := e.1) (l := e.2)).symm
      · simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
        rw [aNear_equi hza hβe hπ]
    rw [h1]
    refine h0.trans ?_
    have : 0 ≤ s*A T0 := by positivity
    calc _ = N*(C₁ + 2*(C₃*(C₂+1)*|C₀|) + 2*C₂*K)*(s*A T0) := by ring
      _ ≤ (N*(C₁ + 2*(C₃*(C₂+1)*|C₀|) + 2*C₂*K) + 1)*(s*A T0) := by gcongr; linarith
      _ = _ := by ring
  · refine near_hom (by linarith) (by linarith) hza hβ hm (fun k hk => (hct 0 k hk).1) hn.diff
      (fun σ hσ => differentiableAt_DT hb hs1 h ((lT 0 σ hσ).trans (by linarith)))
      (fun σ hσ => differentiableAt_DO hb hs1 h ((lO 0 σ hσ).trans (by linarith))) ζ

end Crystal.Tail
