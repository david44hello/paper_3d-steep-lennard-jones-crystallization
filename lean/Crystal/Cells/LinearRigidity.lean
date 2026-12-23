-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs

/-! A uniform linear estimate near an infinitesimally rigid framework. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-- The skew operators form a linear subspace. -/
def skewSpace : Submodule ℝ (E3 →L[ℝ] E3) where
  carrier := {S | Skew S}
  add_mem' ha hb x := by
    have h1 := ha x
    have h2 := hb x
    simp only [add_apply, inner_add_left, h1, h2, add_zero]
  zero_mem' x := by simp only [zero_apply, inner_zero_left]
  smul_mem' c S h x := by
    have h1 := h x
    simp only [smul_apply, real_inner_smul_left, h1, mul_zero]

theorem mem_skewSpace {S : E3 →L[ℝ] E3} : S ∈ skewSpace ↔ Skew S := Iff.rfl

variable {ι : Type*}

/-- Half the rates of change of the squared edge lengths under a velocity field. -/
def edgeRate (A : Set (ι × ι)) (q : ι → E3) : (ι → E3) →ₗ[ℝ] (A → ℝ) where
  toFun u e := ⟪q e.1.1 - q e.1.2, u e.1.1 - u e.1.2⟫_ℝ
  map_add' u v := by
    funext e
    simp only [Pi.add_apply, inner_sub_right, inner_add_right]
    ring
  map_smul' c u := by
    funext e
    simp only [Pi.smul_apply, inner_sub_right, real_inner_smul_right, RingHom.id_apply,
      smul_eq_mul]
    ring

theorem edgeRate_apply (A : Set (ι × ι)) (q u : ι → E3) (e : A) :
    edgeRate A q u e = ⟪q e.1.1 - q e.1.2, u e.1.1 - u e.1.2⟫_ℝ := rfl

/-- A rigid velocity of the points `m` plus a correction from a fixed subspace. -/
def motionMap (W : Submodule ℝ (ι → E3)) (m : ι → E3) :
    ((skewSpace × E3) × W) →ₗ[ℝ] (ι → E3) where
  toFun x i := (x.1.1 : E3 →L[ℝ] E3) (m i) + x.1.2 + (x.2 : ι → E3) i
  map_add' x y := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_apply, Pi.add_apply]
    abel
  map_smul' c x := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_apply,
      Pi.smul_apply, RingHom.id_apply, smul_add]

theorem motionMap_apply (W : Submodule ℝ (ι → E3)) (m : ι → E3) (x : (skewSpace × E3) × W)
    (i : ι) : motionMap W m x i =
      (x.1.1 : E3 →L[ℝ] E3) (m i) + x.1.2 + (x.2 : ι → E3) i := rfl

/-- A rigid velocity does not change any edge length to first order. -/
theorem edgeRate_rigid {S : E3 →L[ℝ] E3} (hS : Skew S) (t : E3) (m u : ι → E3) (i j : ι) :
    ⟪m i - m j, (S (m i) + t + u i) - (S (m j) + t + u j)⟫_ℝ = ⟪m i - m j, u i - u j⟫_ℝ := by
  have h : (S (m i) + t + u i) - (S (m j) + t + u j) = S (m i - m j) + (u i - u j) := by
    rw [map_sub]; abel
  rw [h, inner_add_right, real_inner_comm, hS, zero_add]

variable [Fintype ι]

/-- Nearby frameworks have nearby motion maps. -/
theorem motionMap_sub_le (W : Submodule ℝ (ι → E3)) {m q : ι → E3} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, dist (m i) (q i) ≤ ε) (x : (skewSpace × E3) × W) :
    ‖motionMap W q x - motionMap W m x‖ ≤ ε * ‖x‖ := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h1 : (motionMap W q x - motionMap W m x) i = (x.1.1 : E3 →L[ℝ] E3) (q i - m i) := by
    rw [Pi.sub_apply, motionMap_apply, motionMap_apply, map_sub]; abel
  have h2 : ‖(x.1.1 : E3 →L[ℝ] E3)‖ ≤ ‖x‖ :=
    (norm_fst_le x.1).trans (norm_fst_le x)
  have h3 : ‖q i - m i‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact h i
  rw [h1]
  calc _ ≤ ‖(x.1.1 : E3 →L[ℝ] E3)‖ * ‖q i - m i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖x‖ * ε := mul_le_mul h2 h3 (norm_nonneg _) hx
    _ = ε * ‖x‖ := mul_comm _ _

/-- A linear map onto a finite-dimensional space stays onto under small perturbations. -/
theorem surjective_of_close {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    ∃ ε > 0, ∀ T' : E →ₗ[ℝ] F, (∀ x, ‖T x - T' x‖ ≤ ε * ‖x‖) → Function.Surjective T' := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  let sc : F →L[ℝ] E := LinearMap.toContinuousLinearMap s
  have hsc : ∀ y, sc y = s y := fun y => rfl
  have hpos : (0 : ℝ) < 2 * (‖sc‖ + 1) := by positivity
  refine ⟨1 / (2 * (‖sc‖ + 1)), by positivity, fun T' h y => ?_⟩
  let P : F →L[ℝ] F := LinearMap.toContinuousLinearMap ((T - T') ∘ₗ s)
  have hP : ∀ z, P z = T (s z) - T' (s z) := fun z => rfl
  have hPn : ‖P‖ < 1 := by
    refine lt_of_le_of_lt (P.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) fun z => ?_)
      (by norm_num)
    rw [hP]
    refine (h (s z)).trans ?_
    have h1 : ‖s z‖ ≤ (‖sc‖ + 1) * ‖z‖ := by
      rw [← hsc]
      refine (sc.le_opNorm z).trans ?_
      nlinarith [norm_nonneg z]
    calc 1 / (2 * (‖sc‖ + 1)) * ‖s z‖ ≤ 1 / (2 * (‖sc‖ + 1)) * ((‖sc‖ + 1) * ‖z‖) := by
          gcongr
      _ = 1 / 2 * ‖z‖ := by field_simp
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hPn
  refine ⟨s ((↑U⁻¹ : F →L[ℝ] F) y), ?_⟩
  have h2 : ((1 : F →L[ℝ] F) - P) ((↑U⁻¹ : F →L[ℝ] F) y) = y := by
    rw [← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
  have h3 : T (s ((↑U⁻¹ : F →L[ℝ] F) y)) = (↑U⁻¹ : F →L[ℝ] F) y := LinearMap.congr_fun hs _
  rw [sub_apply, one_apply_eq_self, hP, h3] at h2
  simpa using h2

/-- Uniform linear rigidity. Near an infinitesimally rigid framework, a velocity field that
changes all edge lengths at a rate at most `ρ` is a rigid velocity up to an error `C * ρ`. -/
theorem linear_rigidity {A : Set (ι × ι)} {q₀ : ι → E3} (hr : InfRigid A q₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ m : ι → E3, (∀ i, dist (m i) (q₀ i) ≤ ε₀) →
      ∀ (u : ι → E3) (ρ : ℝ), 0 ≤ ρ →
      (∀ e ∈ A, |⟪m e.1 - m e.2, u e.1 - u e.2⟫_ℝ| ≤ ρ) →
      ∃ S, Skew S ∧ ∃ t, ∀ i, ‖u i - S (m i) - t‖ ≤ C * ρ := by
  classical
  obtain ⟨W, hW⟩ := (LinearMap.ker (edgeRate A q₀)).exists_isCompl
  -- the edge rates control the complement
  have hker : LinearMap.ker (edgeRate A q₀ ∘ₗ W.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
    have h1 : (w : ι → E3) ∈ LinearMap.ker (edgeRate A q₀) := hw
    exact Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ h1 w.2)
  obtain ⟨K, hK, hKl⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hKpos : (0 : ℝ) < K := hK
  have hbound : ∀ w : W, ‖(w : ι → E3)‖ ≤ K * ‖edgeRate A q₀ (w : ι → E3)‖ := fun w =>
    ZeroHomClass.bound_of_antilipschitz _ hKl w
  -- every velocity field is a rigid one plus a correction
  have hsurj : Function.Surjective (motionMap W q₀) := by
    intro u
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hW.sup_eq_top ▸ Submodule.mem_top : u ∈ LinearMap.ker (edgeRate A q₀) ⊔ W)
    obtain ⟨S, hS, t, ht⟩ := hr k fun e he => congrFun (LinearMap.mem_ker.mp hk) ⟨e, he⟩
    refine ⟨((⟨S, hS⟩, t), ⟨w, hw⟩), ?_⟩
    funext i
    rw [motionMap_apply, Pi.add_apply, ht i]
  obtain ⟨ε₁, hε₁, hclose⟩ := surjective_of_close
    (E := (skewSpace × E3) × W) (F := ι → E3) (motionMap W q₀) hsurj
  refine ⟨min ε₁ (1 / (8 * K)), by positivity, 2 * K, by positivity, ?_⟩
  intro m hm u ρ hρ hu
  have hm1 : ∀ i, dist (m i) (q₀ i) ≤ ε₁ := fun i => (hm i).trans (min_le_left _ _)
  have hm2 : ∀ i, ‖q₀ i - m i‖ ≤ 1 / (8 * K) := fun i => by
    rw [← dist_eq_norm, dist_comm]; exact (hm i).trans (min_le_right _ _)
  obtain ⟨⟨⟨⟨S, hS⟩, t⟩, w⟩, hx⟩ := hclose _ (motionMap_sub_le W hε₁.le hm1) u
  have hui : ∀ i, u i = S (m i) + t + (w : ι → E3) i := fun i => (congrFun hx i).symm
  refine ⟨S, hS, t, fun i => ?_⟩
  have hrate : ‖edgeRate A q₀ (w : ι → E3)‖ ≤ ρ + 1 / (2 * K) * ‖(w : ι → E3)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    have h1 := hu e.1 e.2
    rw [hui, hui, edgeRate_rigid hS] at h1
    have h2 : ‖(q₀ e.1.1 - q₀ e.1.2) - (m e.1.1 - m e.1.2)‖ ≤ 1 / (4 * K) := by
      have h3 : (q₀ e.1.1 - q₀ e.1.2) - (m e.1.1 - m e.1.2)
          = (q₀ e.1.1 - m e.1.1) - (q₀ e.1.2 - m e.1.2) := by abel
      rw [h3]
      refine (norm_sub_le _ _).trans ((add_le_add (hm2 _) (hm2 _)).trans (le_of_eq ?_))
      field_simp; norm_num
    have h4 : ‖(w : ι → E3) e.1.1 - (w : ι → E3) e.1.2‖ ≤ 2 * ‖(w : ι → E3)‖ := by
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_pi_norm (w : ι → E3) e.1.1
      have := norm_le_pi_norm (w : ι → E3) e.1.2
      linarith
    have h5 := abs_real_inner_le_norm ((q₀ e.1.1 - q₀ e.1.2) - (m e.1.1 - m e.1.2))
      ((w : ι → E3) e.1.1 - (w : ι → E3) e.1.2)
    have h6 : ‖(q₀ e.1.1 - q₀ e.1.2) - (m e.1.1 - m e.1.2)‖ *
        ‖(w : ι → E3) e.1.1 - (w : ι → E3) e.1.2‖ ≤ 1 / (4 * K) * (2 * ‖(w : ι → E3)‖) :=
      mul_le_mul h2 h4 (norm_nonneg _) (by positivity)
    have h7 : 1 / (4 * (K : ℝ)) * (2 * ‖(w : ι → E3)‖) = 1 / (2 * K) * ‖(w : ι → E3)‖ := by
      field_simp; norm_num
    rw [inner_sub_left] at h5
    rw [edgeRate_apply, Real.norm_eq_abs]
    rw [abs_le] at h1 h5 ⊢
    constructor <;> linarith [h1.1, h1.2, h5.1, h5.2]
  have hw : ‖(w : ι → E3)‖ ≤ 2 * K * ρ := by
    have h1 := (hbound w).trans (mul_le_mul_of_nonneg_left hrate hKpos.le)
    have h2 : (K : ℝ) * (ρ + 1 / (2 * K) * ‖(w : ι → E3)‖) = K * ρ + ‖(w : ι → E3)‖ / 2 := by
      field_simp
    linarith
  have h8 : u i - S (m i) - t = (w : ι → E3) i := by rw [hui i]; abel
  rw [h8]
  exact (norm_le_pi_norm _ i).trans hw

end Crystal.Cells
