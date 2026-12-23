-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.DyadicBounds
public import Crystal.Branch.UnitCondition

/-! Second-order bounds for a volume term plus an admissible interaction of a few distances near
`√2`, after the first-order part has been removed. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Tail
open Crystal.Branch

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A twice continuously differentiable function has, near a point, a bounded and Lipschitz
derivative. -/
theorem c2_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F} {a : X}
    (h : ContDiffAt ℝ 2 g a) : ∃ M > 0, ∃ ρ > 0, ∀ x ∈ closedBall a ρ,
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ M ∧
      ∀ y ∈ closedBall a ρ, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ M * ‖x - y‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) a := h.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have e1 : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x :=
    (h.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have e2 : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ g x‖ < ‖fderiv ℝ g a‖ + 1 :=
    h1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (e1.and (e2.and (eventually_mem_set.mpr ht)))
  refine ⟨‖fderiv ℝ g a‖ + 1 + K, by positivity, ρ, hρ, fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hb hx
  refine ⟨h2, h3.le.trans (le_add_of_nonneg_right K.2), fun y hy => ?_⟩
  refine (hK.norm_sub_le h4 (hb hy).2.2).trans ?_
  have : 0 ≤ ‖fderiv ℝ g a‖ + 1 := by positivity
  gcongr
  linarith

/-- The pressure of an admissible interaction is nonnegative. -/
theorem adm_P_nonneg {b s P : ℝ} {W A : ℝ → ℝ} (hs : 0 < s) (h : Adm b s W A P) : 0 ≤ P := by
  cases h with
  | pow u h0 h1 => exact (Ppow_nonneg_iff hs).mpr h1
  | gauss => unfold Pg; positivity

theorem differentiableAt_deriv {b s P t : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (ht : 0 < t) :
    DifferentiableAt ℝ (deriv W) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ W) t :=
    (adm_contDiffAt (m := 2) h ht).fderiv_right (by norm_num)
  have h2 : deriv W = fun x => fderiv ℝ W x 1 := by funext x; simp
  rw [h2]
  exact (h1.clm_apply contDiffAt_const).differentiableAt (by norm_num)

/-- Between `13/10` and `3/2` the first derivative of an admissible interaction is bounded and
Lipschitz, with constants given by the envelope at `13/10`. -/
theorem adm_deriv_lipschitz {b s P t t' : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 1 ≤ s)
    (h : Adm b s W A P) (ht : t ∈ Icc (13/10) (3/2)) (ht' : t' ∈ Icc (13/10) (3/2)) :
    |deriv W t| ≤ 5*b*(s^2*A (13/10)) ∧
      |deriv W t - deriv W t'| ≤ 38*b^2*(s^2*A (13/10))*|t - t'| := by
  have hs0 : 0 < s := by linarith
  have hA : ∀ x ∈ Icc (13/10 : ℝ) (3/2), A x ≤ A (13/10) ∧ 0 < A x := fun x hx =>
    ⟨Crystal.Regular.env_anti hb hs0 h (by norm_num) hx.1, env_pos h (by linarith [hx.1])⟩
  constructor
  · obtain ⟨h1, h2⟩ := hA t ht
    refine (adm_deriv_bounds hb hs h (by linarith [ht.1])).1.trans ?_
    have h3 : 1 + t ≤ 5/2 := by linarith [ht.2]
    have h4 : s ≤ s^2 := by nlinarith
    have h5 : 0 ≤ 1 + t := by linarith [ht.1]
    calc 2*b*s*(1+t)*A t ≤ 2*b*s^2*(5/2)*A (13/10) := by gcongr
      _ = _ := by ring
  · have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv W)
      (s := Icc (13/10) (3/2)) (C := 38*b^2*(s^2*A (13/10))) (x := t') (y := t)
      (fun x hx => differentiableAt_deriv h (by linarith [hx.1])) (fun x hx => ?_)
      (convex_Icc _ _) ht' ht
    · simpa only [Real.norm_eq_abs] using key
    · obtain ⟨h1, h2⟩ := hA x hx
      have h3 : 1 + x ≤ 5/2 := by linarith [hx.2]
      have h5 : 0 ≤ 1 + x := by linarith [hx.1]
      rw [Real.norm_eq_abs]
      refine (adm_deriv_bounds hb hs h (by linarith [hx.1])).2.trans ?_
      calc 6*b^2*s^2*(1+x)^2*A x ≤ 6*b^2*s^2*(5/2)^2*A (13/10) := by gcongr
        _ = 75/2*(b^2*(s^2*A (13/10))) := by ring
        _ ≤ 38*b^2*(s^2*A (13/10)) := by
          have : 0 ≤ b^2*(s^2*A (13/10)) := by
            have := h1.trans' h2.le
            positivity
          linarith

/-- A volume term and an interaction of `m` distances, without their first-order parts at `a`. -/
def cellF {m : ℕ} (v : X → ℝ) (δ : X → Fin m → ℝ) (v₁ w₁ : X →L[ℝ] ℝ) (a : X) (W : ℝ → ℝ) (P : ℝ)
    (x : X) : ℝ :=
  P*(v x - v a - v₁ (x - a)) + ∑ i, (W (δ x i) - W √2) - deriv W √2*w₁ (x - a)

variable {m : ℕ} {v : X → ℝ} {δ : X → Fin m → ℝ} {v₁ w₁ : X →L[ℝ] ℝ} {a : X}

theorem cellF_self (hδa : ∀ i, δ a i = √2) (W : ℝ → ℝ) (P : ℝ) :
    cellF v δ v₁ w₁ a W P a = 0 := by simp [cellF, hδa]

/-- The derivative of the reduced cell function. -/
theorem hasFDerivAt_cellF {x : X} {W : ℝ → ℝ} {P : ℝ} (hv : DifferentiableAt ℝ v x)
    (hδ : DifferentiableAt ℝ δ x) (hW : ∀ i, DifferentiableAt ℝ W (δ x i)) :
    HasFDerivAt (cellF v δ v₁ w₁ a W P)
      (P • (fderiv ℝ v x - v₁) + ∑ i, deriv W (δ x i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (fderiv ℝ δ x)
        - deriv W √2 • w₁) x := by
  have lin : ∀ u : X →L[ℝ] ℝ, HasFDerivAt (fun x => u (x - a)) u x := fun u => by
    have := (u.hasFDerivAt (x := x)).sub_const (u a)
    simpa only [map_sub] using this
  have h1 := ((hv.hasFDerivAt.sub_const (v a)).sub (lin v₁)).const_mul P
  have h2 : HasFDerivAt (fun x => ∑ i, (W (δ x i) - W √2)) (∑ i, deriv W (δ x i) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (fderiv ℝ δ x)) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h3 : HasFDerivAt (fun x => δ x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (fderiv ℝ δ x)) x :=
      hasFDerivAt_pi'.mp hδ.hasFDerivAt i
    exact ((hW i).hasDerivAt.comp_hasFDerivAt x h3).sub_const _
  exact (h1.add h2).sub ((lin w₁).const_mul (deriv W √2))

/-- Near `a` the reduced cell function has a Lipschitz derivative, with a constant proportional to
`P + s² A(13/10)`. The radius does not depend on the interaction. -/
theorem cellF_bounds (hv : ContDiffAt ℝ 2 v a) (hδ : ContDiffAt ℝ 2 δ a)
    (hδa : ∀ i, δ a i = √2) (hv1 : HasFDerivAt v v₁ a)
    (hδ1 : HasFDerivAt (fun x => ∑ i, δ x i) w₁ a) :
    ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, ∀ b > 1, ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
      (∀ x ∈ closedBall a ρ, DifferentiableAt ℝ (cellF v δ v₁ w₁ a W P) x) ∧
      fderiv ℝ (cellF v δ v₁ w₁ a W P) a = 0 ∧
      ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
        ‖fderiv ℝ (cellF v δ v₁ w₁ a W P) x - fderiv ℝ (cellF v δ v₁ w₁ a W P) y‖
          ≤ C*(P + s^2*A (13/10))*‖x - y‖ := by
  obtain ⟨M₁, hM₁, ρ₁, hρ₁, B₁⟩ := c2_local hv
  obtain ⟨M₂, hM₂, ρ₂, hρ₂, B₂⟩ := c2_local hδ
  have h2lo : (13/10 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2hi : √2 < (3/2 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have e3 : ∀ᶠ x in 𝓝 a, ∀ i, δ x i ∈ Icc (13/10 : ℝ) (3/2) := by
    refine eventually_all.mpr fun i => ?_
    have h1 : Tendsto (fun x => δ x i) (𝓝 a) (𝓝 √2) := by
      rw [← hδa i]
      exact (continuousAt_pi.mp hδ.continuousAt i).tendsto
    exact h1.eventually (Icc_mem_nhds h2lo h2hi)
  obtain ⟨ρ₃, hρ₃, B₃⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp e3
  refine ⟨min ρ₁ (min ρ₂ ρ₃), by positivity, fun ρ hρ b hb => ?_⟩
  have s1 : closedBall a ρ ⊆ closedBall a ρ₁ := closedBall_subset_closedBall
    (hρ.trans (min_le_left _ _))
  have s2 : closedBall a ρ ⊆ closedBall a ρ₂ := closedBall_subset_closedBall
    (hρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s3 : closedBall a ρ ⊆ closedBall a ρ₃ := closedBall_subset_closedBall
    (hρ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb0 : 0 < b := by linarith
  refine ⟨M₁ + m*(38*b^2*M₂^2 + 5*b*M₂), by positivity, fun s hs W A P hW => ?_⟩
  have hs0 : 0 < s := by linarith
  have hP := adm_P_nonneg hs0 hW
  have hA : 0 < A (13/10) := env_pos hW (by norm_num)
  have hdW : ∀ x : X, (∀ i, δ x i ∈ Icc (13/10 : ℝ) (3/2)) → ∀ i, DifferentiableAt ℝ W (δ x i) :=
    fun x hx i => (adm_contDiffAt (m := 1) hW (by linarith [(hx i).1])).differentiableAt
      (by norm_num)
  have hD : ∀ x ∈ closedBall a ρ, HasFDerivAt (cellF v δ v₁ w₁ a W P)
      (P • (fderiv ℝ v x - v₁) + ∑ i, deriv W (δ x i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (fderiv ℝ δ x)
        - deriv W √2 • w₁) x := fun x hx =>
    hasFDerivAt_cellF (B₁ x (s1 hx)).1 (B₂ x (s2 hx)).1 (hdW x (B₃ (s3 hx)))
  refine ⟨fun x hx => (hD x hx).differentiableAt, ?_, fun x hx y hy => ?_⟩
  · have hda : DifferentiableAt ℝ δ a := hδ.differentiableAt (by norm_num)
    have h1 := hasFDerivAt_cellF (v₁ := v₁) (w₁ := w₁) (a := a) (P := P) hv1.differentiableAt hda
      (fun i => by
        rw [hδa i]
        exact (adm_contDiffAt (m := 1) hW (by positivity)).differentiableAt (by norm_num))
    rw [h1.fderiv, hv1.fderiv, sub_self, smul_zero, zero_add]
    have h2 : HasFDerivAt (fun x => ∑ i, δ x i) (∑ i,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp (fderiv ℝ δ a)) a :=
      HasFDerivAt.fun_sum fun i _ => hasFDerivAt_pi'.mp hda.hasFDerivAt i
    simp only [hδa]
    rw [← Finset.smul_sum, h2.unique hδ1, sub_self]
  · rw [(hD x hx).fderiv, (hD y hy).fderiv]
    set p : Fin m → (Fin m → ℝ) →L[ℝ] ℝ :=
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i with hp
    have hp1 : ∀ i (T : X →L[ℝ] (Fin m → ℝ)), ‖(p i).comp T‖ ≤ ‖T‖ := fun i T => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      exact (norm_le_pi_norm (T z) i).trans (T.le_opNorm z)
    have e : P • (fderiv ℝ v x - v₁) + ∑ i, deriv W (δ x i) • (p i).comp (fderiv ℝ δ x)
          - deriv W √2 • w₁
        - (P • (fderiv ℝ v y - v₁) + ∑ i, deriv W (δ y i) • (p i).comp (fderiv ℝ δ y)
          - deriv W √2 • w₁)
        = P • (fderiv ℝ v x - fderiv ℝ v y)
          + ∑ i, ((deriv W (δ x i) - deriv W (δ y i)) • (p i).comp (fderiv ℝ δ x)
            + deriv W (δ y i) • (p i).comp (fderiv ℝ δ x - fderiv ℝ δ y)) := by
      have e1 : ∀ i, (deriv W (δ x i) - deriv W (δ y i)) • (p i).comp (fderiv ℝ δ x)
            + deriv W (δ y i) • (p i).comp (fderiv ℝ δ x - fderiv ℝ δ y)
          = deriv W (δ x i) • (p i).comp (fderiv ℝ δ x)
            - deriv W (δ y i) • (p i).comp (fderiv ℝ δ y) := fun i => by
        rw [ContinuousLinearMap.comp_sub]; module
      simp only [e1, Finset.sum_sub_distrib]
      module
    rw [e]
    have b1 : ‖P • (fderiv ℝ v x - fderiv ℝ v y)‖ ≤ P*(M₁*‖x - y‖) := by
      rw [norm_smul, Real.norm_of_nonneg hP]
      exact mul_le_mul_of_nonneg_left ((B₁ x (s1 hx)).2.2 y (s1 hy)) hP
    have hω : 0 ≤ s^2*A (13/10) := by positivity
    have b2 : ∀ i, ‖(deriv W (δ x i) - deriv W (δ y i)) • (p i).comp (fderiv ℝ δ x)
            + deriv W (δ y i) • (p i).comp (fderiv ℝ δ x - fderiv ℝ δ y)‖
        ≤ (38*b^2*M₂^2 + 5*b*M₂)*(s^2*A (13/10))*‖x - y‖ := fun i => by
      have hx3 := B₃ (s3 hx) i
      have hy3 := B₃ (s3 hy) i
      obtain ⟨-, w2⟩ := adm_deriv_lipschitz hb hs hW hx3 hy3
      obtain ⟨w1, -⟩ := adm_deriv_lipschitz hb hs hW hy3 hx3
      have hd : |δ x i - δ y i| ≤ M₂*‖x - y‖ := by
        have := (convex_closedBall a ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := δ)
          (fun z hz => (B₂ z (s2 hz)).1) (fun z hz => (B₂ z (s2 hz)).2.1) hy hx
        exact (norm_le_pi_norm (δ x - δ y) i).trans this
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have c1 : |deriv W (δ x i) - deriv W (δ y i)| * ‖(p i).comp (fderiv ℝ δ x)‖
          ≤ 38*b^2*(s^2*A (13/10))*(M₂*‖x - y‖)*M₂ := by
        refine mul_le_mul (w2.trans ?_) ((hp1 i _).trans (B₂ x (s2 hx)).2.1) (norm_nonneg _)
          (by positivity)
        gcongr
      have c2 : |deriv W (δ y i)| * ‖(p i).comp (fderiv ℝ δ x - fderiv ℝ δ y)‖
          ≤ 5*b*(s^2*A (13/10))*(M₂*‖x - y‖) :=
        mul_le_mul w1 ((hp1 i _).trans ((B₂ x (s2 hx)).2.2 y (s2 hy))) (norm_nonneg _)
          (by positivity)
      refine (add_le_add c1 c2).trans (le_of_eq ?_)
      ring
    refine (norm_add_le _ _).trans ((add_le_add b1 (norm_sum_le _ _)).trans ?_)
    refine (add_le_add_right (Finset.sum_le_sum fun i _ => b2 i) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have c3 : 0 ≤ P*(m*(38*b^2*M₂^2 + 5*b*M₂))*‖x - y‖ := by positivity
    have c4 : 0 ≤ M₁*(s^2*A (13/10))*‖x - y‖ := by positivity
    nlinarith [c3, c4]

/-- The first-order Taylor formula with a quadratic remainder for a function whose derivative is
Lipschitz on a ball. -/
theorem taylor_of_lipschitz {F : X → ℝ} {ρ K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ F x)
    (hl : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K*‖x - y‖)
    {x y : X} (hx : x ∈ closedBall a ρ) (hy : y ∈ closedBall a ρ) :
    |F y - F x - fderiv ℝ F x (y - x)| ≤ K*‖y - x‖^2 := by
  have hs : Convex ℝ (closedBall a ρ ∩ closedBall x ‖y - x‖) :=
    (convex_closedBall _ _).inter (convex_closedBall _ _)
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F) (f' := fderiv ℝ F)
    (φ := fderiv ℝ F x) (C := K*‖y - x‖) (x := x) (y := y)
    (fun z hz => (hd z hz.1).hasFDerivAt.hasFDerivWithinAt) (fun z hz => by
      refine (hl z hz.1 x hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [← dist_eq_norm]; exact hz.2)
    ⟨hx, by simp⟩ ⟨hy, by simp [dist_eq_norm]⟩
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  ring

end Crystal.Tail
