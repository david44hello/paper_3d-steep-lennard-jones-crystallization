-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Rigidity

/-! The edge lengths are smooth coordinates, up to isometries, for the frameworks close to a rigid
model whose edge rates can be prescribed freely. -/

@[expose] public section
noncomputable section
open Module Metric Set Filter Topology
namespace Crystal.Tail
open Crystal.Geo (E3)
open Crystal.Cells (InfRigid rigidity)
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} {q p r : ι → E3}

/-- The edges of a framework, each listed once with its two ends in a fixed order. -/
abbrev Ed (lt : ι → ι → Prop) := {e : ι × ι // lt e.1 e.2}

/-- The edge lengths of a framework. -/
def len (lt : ι → ι → Prop) (p : ι → E3) (e : Ed lt) : ℝ := dist (p e.1.1) (p e.1.2)

/-- A model framework: unit edges, freely prescribable edge rates, infinitesimal rigidity, and
every framework with the same mutual distances is an isometric image. -/
structure Model (lt : ι → ι → Prop) (q : ι → E3) : Prop where
  unit : ∀ i j, lt i j → dist (q i) (q j) = 1
  rates : ∀ d : Ed lt → ℝ, ∃ u : ι → E3, ∀ e : Ed lt,
    ⟪q e.1.1 - q e.1.2, u e.1.1 - u e.1.2⟫_ℝ = d e
  rigid : InfRigid {e | lt e.1 e.2 ∨ lt e.2 e.1} q
  congr : ∀ r : ι → E3, (∀ i j, dist (r i) (r j) = dist (q i) (q j)) →
    ∃ g : E3 ≃ᵢ E3, ∀ i, g (q i) = r i

omit [Fintype ι] in
theorem Model.len_eq (h : Model lt q) : len lt q = 1 := funext fun e => h.unit _ _ e.2

/-- The linear form that gives the rate of one edge length at a framework with unit edges. -/
def rate (q : ι → E3) (e : ι × ι) : (ι → E3) →L[ℝ] ℝ :=
  (innerSL ℝ (q e.1 - q e.2)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) e.1
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) e.2)

omit [Fintype ι] in
theorem rate_apply (q u : ι → E3) (e : ι × ι) :
    rate q e u = ⟪q e.1 - q e.2, u e.1 - u e.2⟫_ℝ := rfl

/-- The derivative of a distance of two vertices. -/
theorem hasFDerivAt_dist (q : ι → E3) (e : ι × ι) (h : dist (q e.1) (q e.2) ≠ 0) :
    HasFDerivAt (fun p : ι → E3 => dist (p e.1) (p e.2))
      ((dist (q e.1) (q e.2))⁻¹ • rate q e) q := by
  have h1 : HasFDerivAt (fun p : ι → E3 => p e.1 - p e.2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) e.1
        - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) e.2) q :=
    (hasFDerivAt_apply e.1 q).sub (hasFDerivAt_apply e.2 q)
  have h2 := h1.norm_sq.sqrt (by rw [← dist_eq_norm]; positivity)
  have h3 : (fun p : ι → E3 => dist (p e.1) (p e.2)) = fun p => √(‖p e.1 - p e.2‖ ^ 2) := by
    funext p; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rw [h3]
  refine h2.congr_fderiv ?_
  ext1 u
  simp only [_root_.smul_apply, rate, smul_eq_mul, nsmul_eq_mul,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have h4 : ‖q e.1 - q e.2‖ ≠ 0 := by rwa [← dist_eq_norm]
  push_cast
  field_simp

theorem contDiffAt_dist (q : ι → E3) (e : ι × ι) (h : dist (q e.1) (q e.2) ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun p : ι → E3 => dist (p e.1) (p e.2)) q :=
  ContDiffAt.dist (f := fun p : ι → E3 => p e.1) (g := fun p : ι → E3 => p e.2) ℝ
    (by fun_prop) (by fun_prop) (dist_ne_zero.mp h)

variable [Fintype (Ed lt)]

theorem Model.contDiffAt_len (h : Model lt q) {n : WithTop ℕ∞} : ContDiffAt ℝ n (len lt) q :=
  contDiffAt_pi.mpr fun e => contDiffAt_dist q e.1 (by rw [h.unit _ _ e.2]; norm_num)

omit [Fintype (Ed lt)] in
/-- The derivative of the edge lengths at the model. -/
theorem Model.hasFDerivAt_len (h : Model lt q) :
    HasFDerivAt (len lt) (ContinuousLinearMap.pi fun e : Ed lt => rate q e.1) q := by
  refine hasFDerivAt_pi.mpr fun e => ?_
  have h1 := h.unit _ _ e.2
  refine (hasFDerivAt_dist q e.1 (by rw [h1]; norm_num)).congr_fderiv ?_
  rw [h1, inv_one, one_smul]

/-- Near a model the edge lengths are coordinates: there is a smooth family of frameworks with
prescribed edge lengths, and every framework close to the model is an isometric image of one. -/
theorem Model.coordinates (h : Model lt q) : ∃ (Ψ : (Ed lt → ℝ) → ι → E3) (ε : ℝ), 0 < ε ∧
    Ψ 1 = q ∧ ContDiffAt ℝ 2 Ψ 1 ∧ (∀ᶠ l in 𝓝 1, len lt (Ψ l) = l) ∧
    ∀ p : ι → E3, (∀ i, dist (p i) (q i) ≤ ε) →
      ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (len lt p) i) := by
  classical
  set L : (ι → E3) →L[ℝ] (Ed lt → ℝ) := ContinuousLinearMap.pi fun e : Ed lt => rate q e.1 with hL
  have hLs : LinearMap.range (L : (ι → E3) →ₗ[ℝ] (Ed lt → ℝ)) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun d => ?_
    obtain ⟨u, hu⟩ := h.rates d
    exact ⟨u, funext hu⟩
  obtain ⟨B, hB⟩ := L.exists_rightInverse_of_surjective hLs
  have hLB : ∀ d, L (B d) = d := fun d => by
    have := congrArg (fun T : (Ed lt → ℝ) →L[ℝ] (Ed lt → ℝ) => T d) hB
    simpa using this
  -- the edge lengths along a complement of the rigid motions
  let S : (Ed lt → ℝ) → ι → E3 := fun l => q + B (l - 1)
  have hS1 : S 1 = q := by simp [S]
  have hSc : ∀ l, ContDiffAt ℝ 2 S l := fun l =>
    contDiffAt_const.add (B.contDiff.contDiffAt.comp l (contDiffAt_id.sub contDiffAt_const))
  have hSd : HasFDerivAt S B 1 := by
    have h1 : HasFDerivAt (fun l : Ed lt → ℝ => l - 1) (ContinuousLinearMap.id ℝ _) 1 :=
      (hasFDerivAt_id _).sub_const 1
    have h2 := HasFDerivAt.comp (f := fun l : Ed lt → ℝ => l - 1) (g := B) 1 B.hasFDerivAt h1
    exact (h2.const_add q).congr_fderiv (ContinuousLinearMap.comp_id B)
  let f : (Ed lt → ℝ) → Ed lt → ℝ := fun l => len lt (S l)
  have hf1 : f 1 = 1 := by simp only [f, hS1]; exact h.len_eq
  have hfc : ContDiffAt ℝ 2 f 1 :=
    ContDiffAt.comp (g := len lt) (f := S) 1 (by rw [hS1]; exact h.contDiffAt_len) (hSc 1)
  have hfd : HasFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (Ed lt → ℝ) : (Ed lt → ℝ) →L[ℝ] (Ed lt → ℝ))) 1 := by
    have h1 : HasFDerivAt (len lt) L (S 1) := by rw [hS1]; exact h.hasFDerivAt_len
    refine (h1.comp 1 hSd).congr_fderiv ?_
    ext1 d
    exact hLB d
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let θ := hfc.localInverse hfd h2
  have hθ1 : θ 1 = 1 := by
    have := hfc.localInverse_apply_image hfd h2
    rwa [hf1] at this
  have hθc : ContDiffAt ℝ 2 θ 1 := by
    have := hfc.to_localInverse hfd h2
    rwa [hf1] at this
  have hθr : ∀ᶠ l in 𝓝 1, f (θ l) = l := by
    have := (hfc.hasStrictFDerivAt' hfd h2).eventually_right_inverse
    rwa [hf1] at this
  let Ψ : (Ed lt → ℝ) → ι → E3 := fun l => S (θ l)
  have hΨ1 : Ψ 1 = q := by simp only [Ψ, hθ1, hS1]
  have hΨc : ContDiffAt ℝ 2 Ψ 1 := ContDiffAt.comp (g := S) (f := θ) 1 (hSc _) hθc
  obtain ⟨ε₀, hε₀, C, -, hrig⟩ := rigidity h.rigid
  -- frameworks close to the model are covered
  have hlen : Tendsto (len lt) (𝓝 q) (𝓝 1) := by
    have := (h.contDiffAt_len (n := 0)).continuousAt.tendsto
    rwa [h.len_eq] at this
  have hΨt : Tendsto Ψ (𝓝 1) (𝓝 q) := by
    have := hΨc.continuousAt.tendsto
    rwa [hΨ1] at this
  have ev : ∀ᶠ p in 𝓝 q, dist p q ≤ ε₀ ∧ dist (Ψ (len lt p)) q ≤ ε₀ ∧
      len lt (Ψ (len lt p)) = len lt p := by
    have e1 : ∀ᶠ p in 𝓝 q, dist p q ≤ ε₀ := closedBall_mem_nhds q hε₀
    have e2 : ∀ᶠ l in 𝓝 (1 : Ed lt → ℝ), dist (Ψ l) q ≤ ε₀ :=
      hΨt.eventually (closedBall_mem_nhds q hε₀)
    exact e1.and ((hlen.eventually e2).and (hlen.eventually hθr))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ev
  refine ⟨Ψ, ε, hε, hΨ1, hΨc, hθr, fun p hp => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hball (show p ∈ closedBall q ε from (dist_pi_le_iff hε.le).mpr hp)
  obtain ⟨g, hg⟩ := hrig p (Ψ (len lt p)) (fun i => (dist_le_pi_dist p q i).trans h3)
    (fun i => (dist_le_pi_dist _ q i).trans h4) 0 le_rfl (by
      rintro ⟨i, j⟩ (hij | hij)
      · have := congrFun h5 ⟨(i, j), hij⟩
        simp only [len] at this
        rw [this, sub_self, abs_zero]
      · have := congrFun h5 ⟨(j, i), hij⟩
        simp only [len] at this
        rw [dist_comm (p i), dist_comm (Ψ (len lt p) i), this, sub_self, abs_zero])
  refine ⟨g, fun i => ?_⟩
  have h6 := hg i
  rw [mul_zero] at h6
  exact dist_le_zero.mp h6

omit [Fintype ι] [Fintype (Ed lt)] in
/-- The coordinates also cover the frameworks close to an isometric image of the model. -/
theorem Model.cover (h : Model lt q) {Ψ : (Ed lt → ℝ) → ι → E3} {ε : ℝ}
    (hΨ : ∀ p : ι → E3, (∀ i, dist (p i) (q i) ≤ ε) → ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (len lt p) i))
    (hr : ∀ i j, dist (r i) (r j) = dist (q i) (q j)) (hp : ∀ i, dist (p i) (r i) ≤ ε) :
    ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (len lt p) i) := by
  obtain ⟨g, hg⟩ := h.congr r hr
  have hl : len lt (fun i => g.symm (p i)) = len lt p := funext fun e => g.symm.dist_eq _ _
  obtain ⟨g', hg'⟩ := hΨ (fun i => g.symm (p i)) fun i => by
    rw [← g.dist_eq, g.apply_symm_apply, hg]; exact hp i
  refine ⟨g'.trans g, fun i => ?_⟩
  rw [IsometryEquiv.trans_apply, ← hl, ← hg', g.apply_symm_apply]

/-- In length coordinates the derivative of a function of the vertices whose derivative at the
model is a combination of edge rates is the same combination of the coordinates. -/
theorem Model.deriv_coordinates (h : Model lt q)
    {Ψ : (Ed lt → ℝ) → ι → E3} (h1 : Ψ 1 = q)
    (hc : ContDiffAt ℝ 2 Ψ 1) (hl : ∀ᶠ l in 𝓝 1, len lt (Ψ l) = l)
    {F : (ι → E3) → ℝ} {c : ℝ}
    (hF : HasFDerivAt F (c • ∑ e : Ed lt, rate q e.1) q) :
    HasFDerivAt (fun l => F (Ψ l))
      (c • ∑ e : Ed lt, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ed lt => ℝ) e) 1 := by
  have hd := (hc.differentiableAt (by norm_num)).hasFDerivAt
  rw [← h1] at hF
  refine (hF.comp 1 hd).congr_fderiv ?_
  have h2 : HasFDerivAt (fun l => len lt (Ψ l))
      ((ContinuousLinearMap.pi fun e : Ed lt => rate q e.1).comp (fderiv ℝ Ψ 1)) 1 := by
    have h3 := h.hasFDerivAt_len
    rw [← h1] at h3
    have := h3.comp 1 hd
    rwa [h1] at this
  have h4 : HasFDerivAt (fun l => len lt (Ψ l)) (ContinuousLinearMap.id ℝ (Ed lt → ℝ)) 1 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq hl
  have h5 := h2.unique h4
  ext1 d
  have h6 : ∀ e : Ed lt, rate q e.1 (fderiv ℝ Ψ 1 d) = d e := fun e => by
    have := congrArg (fun T : (Ed lt → ℝ) →L[ℝ] (Ed lt → ℝ) => T d e) h5
    simpa using this
  simp only [h1, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.sum_apply, h6, ContinuousLinearMap.proj_apply]

end Crystal.Tail
