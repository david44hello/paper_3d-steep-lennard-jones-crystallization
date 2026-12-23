-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.CellCoordinates
public import Crystal.Cells.OctVolume
public import Crystal.Cells.CellRigid
public import Crystal.Cells.TetVolume

/-! The regular tetrahedron and the regular octahedron with unit edges as models, and the
derivatives of their volumes and diagonals in terms of the edge rates. -/

@[expose] public section
noncomputable section
open Module Metric Set Filter Topology MeasureTheory
namespace Crystal.Tail
open Crystal.Geo (E3)
open Crystal.Cells (tetQ octQ InfRigid)
open scoped InnerProductSpace

/-- The edges of a tetrahedron: pairs of vertices in increasing order. -/
abbrev tetLt (i j : Fin 4) : Prop := i < j
/-- The edges of an octahedron: pairs of vertices on different diagonals. -/
abbrev octLt (i j : Fin 3 × Bool) : Prop := i.1 < j.1

/-- The volume of the hull of a finite family of points. -/
def hullVol {ι : Type*} (p : ι → E3) : ℝ := volume.real (convexHull ℝ (range p))

/-! ### The tetrahedron -/

theorem tetQ_unit : ∀ i j : Fin 4, i ≠ j → dist (tetQ i) (tetQ j) = 1 :=
  fun _ _ h => Cells.dist_tetQ h

theorem tetModel : Model tetLt tetQ where
  unit i j h := tetQ_unit i j (ne_of_lt h)
  rates d := by
    obtain ⟨u, hu⟩ := Cells.tet_rates_surjective (Cells.affineIndependent_of_unit_tet tetQ_unit)
      (fun i j => if h : i < j then d ⟨(i, j), h⟩ else if h : j < i then d ⟨(j, i), h⟩ else 0)
      (fun i j => by
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.not_gt]
        · subst h; simp
        · simp [h, h.not_gt])
    refine ⟨u, fun e => ?_⟩
    rw [hu _ _ (ne_of_lt e.2), dite_eq_left e.2]
  rigid := by
    have h : {e : Fin 4 × Fin 4 | tetLt e.1 e.2 ∨ tetLt e.2 e.1} = {e | e.1 ≠ e.2} := by
      ext e; exact lt_or_lt_iff_ne
    rw [h]; exact Cells.tetQ_rigid
  congr r hr := by
    obtain ⟨g, hg⟩ := Cells.exists_isometry_of_unit_tet tetQ_unit
      (fun i j h => (hr i j).trans (tetQ_unit i j h))
    exact ⟨g.toIsometryEquiv, hg⟩

/-! ### The octahedron -/

theorem octQ_apply (i : Fin 3 × Bool) (k : Fin 3) :
    octQ i k = if k = i.1 then (if i.2 then 1/√2 else -(1/√2)) else 0 := by
  rcases i with ⟨a, b⟩
  cases b <;> by_cases h : k = a <;> simp [octQ, h]

theorem inv_sqrt_two_sq : (1/√2 : ℝ)*(1/√2) = 1/2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem octQ_unit : ∀ i j : Fin 3 × Bool, i.1 ≠ j.1 → dist (octQ i) (octQ j) = 1 := by
  intro i j h
  have h1 : dist (octQ i) (octQ j) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs, octQ_apply]
    have h2 := inv_sqrt_two_sq
    rcases i with ⟨a, b⟩
    rcases j with ⟨a', b'⟩
    simp only at h
    generalize (1/√2 : ℝ) = c at *
    fin_cases a <;> fin_cases a' <;> try exact absurd rfl h
    all_goals cases b <;> cases b' <;> simp [Fin.sum_univ_three] <;> nlinarith
  exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h1

theorem octQ_diag (i : Fin 3) : dist (octQ (i, true)) (octQ (i, false)) = √2 := by
  have h1 : dist (octQ (i, true)) (octQ (i, false)) ^ 2 = 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs, octQ_apply]
    have h2 := inv_sqrt_two_sq
    generalize (1/√2 : ℝ) = c at *
    fin_cases i <;> simp [Fin.sum_univ_three] <;> nlinarith
  rw [← h1, Real.sqrt_sq dist_nonneg]

/-- The model octahedron as centre plus or minus half diagonal. -/
theorem octQ_form : octQ = fun i : Fin 3 × Bool => (0 : E3) + (if i.2 then
    (fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) i.1
    else -(fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) i.1) := by
  funext i
  rw [zero_add, Cells.octQ_eq]

/-- Two families with equal mutual distances differ by an isometry, if the differences of the
first one span space. -/
theorem exists_isometry_of_dist_eq {ι : Type*} {q r : ι → E3} (i₀ : ι)
    (hs : Submodule.span ℝ (range fun i => q i - q i₀) = ⊤)
    (h : ∀ i j, dist (r i) (r j) = dist (q i) (q j)) : ∃ g : E3 ≃ᵢ E3, ∀ i, g (q i) = r i := by
  have key : ∀ p : ι → E3, ∀ i j, ⟪p i - p i₀, p j - p i₀⟫_ℝ
      = (dist (p i) (p i₀) ^ 2 + dist (p j) (p i₀) ^ 2 - dist (p i) (p j) ^ 2) / 2 := by
    intro p i j
    have h1 := norm_sub_sq_real (p i - p i₀) (p j - p i₀)
    rw [sub_sub_sub_cancel_right] at h1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1]
    ring
  obtain ⟨ρ, hρ⟩ := Cells.gram_isometry (fun i => q i - q i₀) (fun i => r i - r i₀)
    (fun i j => by rw [key, key, h, h, h]) hs
  refine ⟨((IsometryEquiv.subRight (q i₀)).trans ρ.toIsometryEquiv).trans
    (IsometryEquiv.addRight (r i₀)), fun i => ?_⟩
  change ρ (q i - q i₀) + r i₀ = r i
  rw [hρ i]
  abel

theorem octQ_span : Submodule.span ℝ (range fun i => octQ i - octQ (0, false)) = ⊤ := by
  have h3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq
  rw [eq_top_iff, ← h3, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hm : ∀ i, octQ i - octQ (0, false) ∈
      Submodule.span ℝ (range fun i => octQ i - octQ (0, false)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have h4 := Submodule.smul_mem _ (1/√2 : ℝ) (sub_mem (hm (k, true)) (hm (k, false)))
  have h5 : octQ (k, true) - octQ (0, false) - (octQ (k, false) - octQ (0, false))
      = octQ (k, true) - octQ (k, false) := by abel
  rw [h5] at h4
  suffices h7 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k
      = (1/√2 : ℝ) • (octQ (k, true) - octQ (k, false)) by
    rw [h7]; exact h4
  ext j
  have h6 := inv_sqrt_two_sq
  simp only [PiLp.smul_apply, PiLp.sub_apply, octQ_apply]
  by_cases hj : j = k
  · subst hj
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ite_true,
      Bool.false_eq_true, ite_false, smul_eq_mul, PiLp.single_apply]
    linarith
  · simp [hj]

theorem octModel : Model octLt octQ where
  unit i j h := octQ_unit i j (ne_of_lt h)
  rates d := by
    obtain ⟨u, hu⟩ := Cells.oct_rates_surjective
      (a := fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) 0
      (fun i => by simp) (fun i j hij => by
        simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, hij])
      (fun i j => if h : i.1 < j.1 then d ⟨(i, j), h⟩ else if h : j.1 < i.1 then d ⟨(j, i), h⟩
        else 0)
      (fun i j => by
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · simp [h, h.not_gt]
        · simp [h]
        · simp [h, h.not_gt])
    refine ⟨u, fun e => ?_⟩
    have h1 := hu e.1.1 e.1.2 (ne_of_lt e.2)
    rw [dite_eq_left e.2] at h1
    rw [← h1, octQ_form]
  rigid := by
    have h : {e : (Fin 3 × Bool) × (Fin 3 × Bool) | octLt e.1 e.2 ∨ octLt e.2 e.1}
        = {e | e.1.1 ≠ e.2.1} := by
      ext e; exact lt_or_lt_iff_ne
    rw [h]; exact Cells.octQ_rigid
  congr r hr := exists_isometry_of_dist_eq (0, false) octQ_span hr

/-! ### Derivatives of volumes and diagonals -/

/-- A sum over edges as a sum over ordered pairs of vertices. -/
theorem sum_edges {ι : Type*} [Fintype ι] (lt : ι → ι → Prop) [DecidableRel lt]
    (f : ι × ι → ℝ) : ∑ e : Ed lt, f e.1 = ∑ i, ∑ j, if lt i j then f (i, j) else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if lt i j then f (i, j) else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun e : ι × ι => lt e.1 e.2) (by simp) f).symm

/-- The determinant of three vectors. -/
def det3 (x y w : E3) : ℝ :=
  x 0*(y 1*w 2 - y 2*w 1) - x 1*(y 0*w 2 - y 2*w 0) + x 2*(y 0*w 1 - y 1*w 0)

theorem det_eq_det3 (x : Fin 3 → E3) :
    Matrix.det (Matrix.of fun i j : Fin 3 => x i j) = det3 (x 0) (x 1) (x 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, det3]
  ring

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contDiff_det3 (T₁ T₂ T₃ : V →L[ℝ] E3) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p => det3 (T₁ p) (T₂ p) (T₃ p) := by
  have h : ∀ (T : V →L[ℝ] E3) (k : Fin 3), ContDiff ℝ n fun p => T p k := fun T k =>
    ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp T).contDiff
  unfold det3
  exact (((h T₁ 0).mul (((h T₂ 1).mul (h T₃ 2)).sub ((h T₂ 2).mul (h T₃ 1)))).sub
    ((h T₁ 1).mul (((h T₂ 0).mul (h T₃ 2)).sub ((h T₂ 2).mul (h T₃ 0))))).add
    ((h T₁ 2).mul (((h T₂ 0).mul (h T₃ 1)).sub ((h T₂ 1).mul (h T₃ 0))))

/-- The derivative of a determinant of three linear functions, given by the product rule. -/
theorem hasFDerivAt_det3 (T₁ T₂ T₃ : V →L[ℝ] E3) (q : V) (D : V →L[ℝ] ℝ)
    (hD : ∀ u, D u = det3 (T₁ u) (T₂ q) (T₃ q) + det3 (T₁ q) (T₂ u) (T₃ q)
      + det3 (T₁ q) (T₂ q) (T₃ u)) :
    HasFDerivAt (fun p => det3 (T₁ p) (T₂ p) (T₃ p)) D q := by
  set g : V → ℝ := fun p => det3 (T₁ p) (T₂ p) (T₃ p) with hg
  have h1 : DifferentiableAt ℝ g q :=
    (contDiff_det3 T₁ T₂ T₃ (n := 1)).contDiffAt.differentiableAt (by norm_num)
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext u
  have h2 : HasDerivAt (fun t : ℝ => q + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add q
  have h3 : HasDerivAt (fun t : ℝ => g (q + t • u)) (fderiv ℝ g q u) 0 := by
    have h4 : HasFDerivAt g (fderiv ℝ g q) (q + (0:ℝ) • u) := by simpa using h1.hasFDerivAt
    exact h4.comp_hasDerivAt 0 h2
  set c₂ : ℝ := det3 (T₁ q) (T₂ u) (T₃ u) + det3 (T₁ u) (T₂ q) (T₃ u) + det3 (T₁ u) (T₂ u) (T₃ q)
  have h5 : (fun t : ℝ => g (q + t • u))
      = fun t => g q + t*D u + t^2*c₂ + t^3*det3 (T₁ u) (T₂ u) (T₃ u) := by
    funext t
    rw [hD]
    simp only [hg, c₂, det3, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h6 : HasDerivAt (fun t : ℝ => g q + t*D u + t^2*c₂ + t^3*det3 (T₁ u) (T₂ u) (T₃ u))
      (D u) 0 := by
    have h7 := ((((hasDerivAt_id (0:ℝ)).mul_const (D u)).const_add (g q)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const c₂)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).mul_const (det3 (T₁ u) (T₂ u) (T₃ u)))
    exact HasDerivAt.congr_deriv h7 (by simp)
  rw [h5] at h3
  exact h3.unique h6

end

/-- The difference of two vertices as a linear function of the framework. -/
def edgeMap {ι : Type*} (i j : ι) : (ι → E3) →L[ℝ] E3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) i
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E3) j

theorem edgeMap_apply {ι : Type*} (i j : ι) (p : ι → E3) : edgeMap i j p = p i - p j := rfl

theorem inner_coord (x y : E3) : ⟪x, y⟫_ℝ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem tetQ_coord (i : Fin 4) (k : Fin 3) : tetQ i k = 1/(2*√2) *
    (!![1, 1, 1; 1, -1, -1; -1, 1, -1; -1, -1, 1] : Matrix (Fin 4) (Fin 3) ℝ) i k := by
  fin_cases i <;> fin_cases k <;> simp [tetQ]

theorem sum_rate_tetQ (u : Fin 4 → E3) : ∑ e : Ed tetLt, rate tetQ e.1 u
    = -(2*√2) * (det3 (u 1 - u 0) (tetQ 2 - tetQ 0) (tetQ 3 - tetQ 0)
      + det3 (tetQ 1 - tetQ 0) (u 2 - u 0) (tetQ 3 - tetQ 0)
      + det3 (tetQ 1 - tetQ 0) (tetQ 2 - tetQ 0) (u 3 - u 0)) := by
  have h1 : (√2 : ℝ)*(1/(2*√2)) = 1/2 := by
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [rate_apply]
  rw [sum_edges tetLt fun e => ⟪tetQ e.1 - tetQ e.2, u e.1 - u e.2⟫_ℝ]
  simp only [inner_coord, det3, PiLp.sub_apply, tetQ_coord]
  generalize (1/(2*√2) : ℝ) = c at *
  generalize (√2 : ℝ) = w at *
  simp [Fin.sum_univ_four, tetLt]
  linear_combination (-8*c)*h1*((u 0 0 + u 0 1 + u 0 2) + (u 1 0 - u 1 1 - u 1 2)
    + (-u 2 0 + u 2 1 - u 2 2) + (-u 3 0 - u 3 1 + u 3 2))

theorem sqrt_two_mul_self : (√2 : ℝ)*√2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem hullVol_tet (p : Fin 4 → E3) :
    hullVol p = |det3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)| / 6 := by
  rw [hullVol, Cells.tet_volume, det_eq_det3]
  rfl

theorem det3_tetQ : det3 (tetQ 1 - tetQ 0) (tetQ 2 - tetQ 0) (tetQ 3 - tetQ 0) = -(√2/2) := by
  have h1 : (1/(2*√2) : ℝ) = √2/4 := by
    have := sqrt_two_mul_self
    field_simp
    nlinarith
  simp only [det3, PiLp.sub_apply, tetQ_coord, h1]
  have h2 := sqrt_two_mul_self
  generalize (√2 : ℝ) = w at *
  simp
  linear_combination (-w/4)*h2

theorem hullVol_tetQ : hullVol tetQ = √2/12 := by
  rw [hullVol_tet, det3_tetQ, abs_neg, abs_of_nonneg (by positivity)]
  ring

/-- Near the model the volume of a tetrahedron is a polynomial in the vertices. -/
theorem hullVol_tet_eventually : (hullVol : (Fin 4 → E3) → ℝ) =ᶠ[𝓝 tetQ]
    fun p => (-(1/6)) * det3 (edgeMap (1 : Fin 4) 0 p) (edgeMap (2 : Fin 4) 0 p) (edgeMap (3 : Fin 4) 0 p) := by
  have h1 : ∀ᶠ p in 𝓝 tetQ, det3 (edgeMap (1 : Fin 4) 0 p) (edgeMap (2 : Fin 4) 0 p) (edgeMap (3 : Fin 4) 0 p) < 0 := by
    have hc : Continuous fun p : Fin 4 → E3 =>
        det3 (edgeMap (1 : Fin 4) 0 p) (edgeMap (2 : Fin 4) 0 p) (edgeMap (3 : Fin 4) 0 p) :=
      (contDiff_det3 (edgeMap (1 : Fin 4) 0) (edgeMap (2 : Fin 4) 0) (edgeMap (3 : Fin 4) 0) (n := 0)).continuous
    have h0 : det3 (edgeMap (1 : Fin 4) 0 tetQ) (edgeMap (2 : Fin 4) 0 tetQ) (edgeMap (3 : Fin 4) 0 tetQ) < 0 := by
      simp only [edgeMap_apply]
      rw [det3_tetQ, neg_lt_zero]
      positivity
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [h1] with p hp
  rw [hullVol_tet]
  simp only [edgeMap_apply] at hp ⊢
  rw [abs_of_neg hp]
  ring

theorem contDiffAt_hullVol_tet {n : WithTop ℕ∞} : ContDiffAt ℝ n hullVol tetQ :=
  (contDiffAt_const.mul (contDiff_det3 _ _ _).contDiffAt).congr_of_eventuallyEq
    hullVol_tet_eventually

/-- The derivative of the volume of a tetrahedron at the model. -/
theorem hasFDerivAt_hullVol_tet :
    HasFDerivAt hullVol ((√2/24) • ∑ e : Ed tetLt, rate tetQ e.1) tetQ := by
  have h1 := hasFDerivAt_det3 (edgeMap (1 : Fin 4) 0) (edgeMap (2 : Fin 4) 0) (edgeMap (3 : Fin 4) 0) tetQ
    ((-(√2/4)) • ∑ e : Ed tetLt, rate tetQ e.1) (fun u => by
      rw [_root_.smul_apply, _root_.sum_apply, sum_rate_tetQ, smul_eq_mul]
      simp only [edgeMap_apply]
      linear_combination (1/2)*sqrt_two_mul_self*(det3 (u 1 - u 0) (tetQ 2 - tetQ 0)
        (tetQ 3 - tetQ 0) + det3 (tetQ 1 - tetQ 0) (u 2 - u 0) (tetQ 3 - tetQ 0)
        + det3 (tetQ 1 - tetQ 0) (tetQ 2 - tetQ 0) (u 3 - u 0)))
  refine ((h1.const_mul (-(1/6))).congr_fderiv ?_).congr_of_eventuallyEq hullVol_tet_eventually
  rw [smul_smul]
  congr 1
  ring

theorem octQ_diag_coord (i k : Fin 3) :
    (octQ (i, true) - octQ (i, false)) k = if k = i then √2 else 0 := by
  have h1 : (1/√2 : ℝ) = √2/2 := by
    have := sqrt_two_mul_self
    field_simp
    nlinarith
  rw [PiLp.sub_apply, octQ_apply, octQ_apply, h1]
  by_cases h : k = i <;> simp [h]

theorem sum_rate_octQ (u : Fin 3 × Bool → E3) : ∑ e : Ed octLt, rate octQ e.1 u
    = 2*√2 * ∑ i, (u (i, true) i - u (i, false) i) := by
  have h1 : (1/√2 : ℝ) = √2/2 := by
    have := sqrt_two_mul_self
    field_simp
    nlinarith
  simp only [rate_apply]
  rw [sum_edges octLt fun e => ⟪octQ e.1 - octQ e.2, u e.1 - u e.2⟫_ℝ]
  simp only [inner_coord, PiLp.sub_apply, octQ_apply, h1]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, octLt]
  ring

/-- The three diagonals of a framework on the vertices of an octahedron. -/
def diags (p : Fin 3 × Bool → E3) (i : Fin 3) : ℝ := dist (p (i, true)) (p (i, false))

theorem diags_octQ (i : Fin 3) : diags octQ i = √2 := octQ_diag i

theorem contDiffAt_diags {n : WithTop ℕ∞} : ContDiffAt ℝ n diags octQ :=
  contDiffAt_pi.mpr fun i => contDiffAt_dist octQ ((i, true), (i, false)) (by
    rw [octQ_diag]; positivity)

/-- The derivative of the sum of the three diagonals at the model. -/
theorem hasFDerivAt_diags : HasFDerivAt (fun p => ∑ i, diags p i)
    ((√2/4) • ∑ e : Ed octLt, rate octQ e.1) octQ := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    hasFDerivAt_dist octQ ((i, true), (i, false)) (by rw [octQ_diag]; positivity)
  refine h1.congr_fderiv ?_
  ext1 u
  rw [_root_.smul_apply, _root_.sum_apply, _root_.sum_apply, sum_rate_octQ, smul_eq_mul]
  simp only [_root_.smul_apply, rate_apply, octQ_diag, inner_coord, octQ_diag_coord, smul_eq_mul]
  have h2 : (√2 : ℝ)⁻¹ = √2/2 := by
    have := sqrt_two_mul_self
    field_simp
    nlinarith
  have h3 := sqrt_two_mul_self
  rw [h2]
  generalize (√2 : ℝ) = w at *
  simp [Fin.sum_univ_three]
  linear_combination

theorem hullVol_oct_eventually : (hullVol : (Fin 3 × Bool → E3) → ℝ) =ᶠ[𝓝 octQ]
    fun p => (1/6) * det3 (edgeMap ((0 : Fin 3), true) ((0 : Fin 3), false) p) (edgeMap ((1 : Fin 3), true) ((1 : Fin 3), false) p)
      (edgeMap ((2 : Fin 3), true) ((2 : Fin 3), false) p) := by
  filter_upwards [closedBall_mem_nhds octQ (show (0:ℝ) < 1/32 by norm_num)] with p hp
  rw [hullVol, Cells.oct_volume fun i => (dist_le_pi_dist p octQ i).trans hp,
    det_eq_det3 fun i => p (i, true) - p (i, false)]
  simp only [edgeMap_apply]
  ring

theorem hullVol_octQ : hullVol octQ = √2/3 := by
  rw [hullVol_oct_eventually.self_of_nhds]
  simp only [edgeMap_apply, det3, octQ_diag_coord]
  have h3 := sqrt_two_mul_self
  generalize (√2 : ℝ) = w at *
  simp
  linear_combination (w/6)*h3

theorem contDiffAt_hullVol_oct {n : WithTop ℕ∞} : ContDiffAt ℝ n hullVol octQ :=
  (contDiffAt_const.mul (contDiff_det3 _ _ _).contDiffAt).congr_of_eventuallyEq
    hullVol_oct_eventually

/-- The derivative of the volume of an octahedron at the model. -/
theorem hasFDerivAt_hullVol_oct :
    HasFDerivAt hullVol ((√2/12) • ∑ e : Ed octLt, rate octQ e.1) octQ := by
  have h1 := hasFDerivAt_det3 (edgeMap ((0 : Fin 3), true) ((0 : Fin 3), false)) (edgeMap ((1 : Fin 3), true) ((1 : Fin 3), false))
    (edgeMap ((2 : Fin 3), true) ((2 : Fin 3), false)) octQ ((√2/2) • ∑ e : Ed octLt, rate octQ e.1) (fun u => by
      rw [_root_.smul_apply, _root_.sum_apply, sum_rate_octQ, smul_eq_mul]
      simp only [edgeMap_apply, det3, octQ_diag_coord]
      have h3 := sqrt_two_mul_self
      generalize (√2 : ℝ) = w at *
      simp [Fin.sum_univ_three]
      linear_combination)
  refine ((h1.const_mul (1/6)).congr_fderiv ?_).congr_of_eventuallyEq hullVol_oct_eventually
  rw [smul_smul]
  congr 1
  ring

end Crystal.Tail
