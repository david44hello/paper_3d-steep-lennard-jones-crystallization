-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs

/-! The volume of a tetrahedron is one sixth of the absolute value of a determinant. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3)

namespace TetVol

/-- The hull of a finite family is the set of its weighted means. -/
theorem mem_hull_iff {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ι → E) (z : E) : z ∈ convexHull ℝ (range p) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = z := by
  classical
  constructor
  · intro hz
    have hc : Convex ℝ {z : E | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • p i = z} := by
      rintro _ ⟨v, hv, hv1, rfl⟩ _ ⟨w, hw, hw1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * v i + b * w i, fun i => ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1]; linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    refine convexHull_min ?_ hc hz
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp, by simp⟩
    dsimp only; split_ifs <;> norm_num
  · rintro ⟨w, hw, hw1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hw1
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The corner of the unit cube cut off by the plane through three of its vertices. -/
def corner : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The solid octahedron with vertices on the coordinate axes has volume `4/3 * r ^ 3`. -/
theorem volume_cross {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Fin 3 → ℝ | ∑ i, |x i| ≤ r} = ENNReal.ofReal (4 / 3 * r ^ 3) := by
  have h := volume_sum_rpow_le (Fin 3) (p := 1) le_rfl r
  have h4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h5 : (2 * Real.Gamma (1 + 1)) ^ 3 / Real.Gamma (3 + 1) = 4 / 3 := by
    rw [show (3 : ℝ) + 1 = 4 by norm_num, h4, one_add_one_eq_two, Real.Gamma_two]
    norm_num
  simp only [Real.rpow_one, div_one, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [h, h5, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The sign attached to a Boolean value. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- The eight reflected copies of the corner. -/
def signCorner (s : Fin 3 → Bool) : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ sgn (s i) * x i) ∧ ∑ i, sgn (s i) * x i ≤ 1}

theorem volume_signCorner (s : Fin 3 → Bool) : volume (signCorner s) = volume corner := by
  have hdet : LinearMap.det (Matrix.toLin' (Matrix.diagonal fun i => sgn (s i))) =
      ∏ i, sgn (s i) := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have habs : |∏ i, sgn (s i)| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => by rcases sgn_cases (s i) with h | h <;> simp [h]
  have hne : LinearMap.det (Matrix.toLin' (Matrix.diagonal fun i => sgn (s i))) ≠ 0 := by
    rw [hdet]; intro h; rw [h] at habs; simp at habs
  have hpre : signCorner s = Matrix.toLin' (Matrix.diagonal fun i => sgn (s i)) ⁻¹' corner := by
    ext x
    simp [signCorner, corner, Matrix.mulVec_diagonal]
  rw [hpre, Measure.addHaar_preimage_linearMap _ hne, hdet, abs_inv, habs]
  simp

theorem isClosed_signCorner (s : Fin 3 → Bool) : IsClosed (signCorner s) := by
  have h1 : IsClosed {x : Fin 3 → ℝ | ∀ i, 0 ≤ sgn (s i) * x i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {x : Fin 3 → ℝ | ∑ i, sgn (s i) * x i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

/-- A coordinate plane is a null set. -/
theorem volume_coord_plane (i : Fin 3) : volume {x : Fin 3 → ℝ | x i = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure (Fin 3 → ℝ))
    (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) (fun h => by
      have h1 : (fun _ => 1 : Fin 3 → ℝ) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
        rw [h]; trivial
      simp at h1)
  exact h

theorem volume_corner : volume corner = ENNReal.ofReal (1 / 6) := by
  have hU : {x : Fin 3 → ℝ | ∑ i, |x i| ≤ 1} = ⋃ s : Fin 3 → Bool, signCorner s := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      have h1 : ∀ i, sgn (decide (0 ≤ x i)) * x i = |x i| := by
        intro i
        by_cases h : 0 ≤ x i
        · simp [sgn, h, abs_of_nonneg h]
        · simp [sgn, h, abs_of_neg (not_le.1 h)]
      refine ⟨fun i => decide (0 ≤ x i), fun i => ?_, ?_⟩
      · rw [h1]; exact abs_nonneg _
      · simp only [h1]; exact hx
    · rintro ⟨s, h0, h1⟩
      have h2 : ∀ i, |x i| = sgn (s i) * x i := by
        intro i
        rw [← abs_of_nonneg (h0 i), abs_mul]
        rcases sgn_cases (s i) with h | h <;> simp [h]
      show ∑ i, |x i| ≤ 1
      simp only [h2]; exact h1
  have hdis : Pairwise (Function.onFun (AEDisjoint volume) signCorner) := by
    intro s t hst
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
    refine measure_mono_null ?_ (volume_coord_plane i)
    rintro x ⟨hs, ht⟩
    have h1 := hs.1 i
    have h2 := ht.1 i
    show x i = 0
    cases h3 : s i <;> cases h4 : t i <;> simp_all [sgn] <;> linarith
  have h := volume_cross (zero_le_one' ℝ)
  rw [hU, measure_iUnion₀ hdis fun s => (isClosed_signCorner s).measurableSet.nullMeasurableSet,
    tsum_fintype] at h
  simp only [volume_signCorner, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul] at h
  have hne : volume corner ≠ ⊤ := by
    intro htop
    rw [htop] at h
    norm_num at h
  have h8 : 8 * (volume corner).toReal = 4 / 3 := by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
    norm_num at this
    exact this
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  linarith

end TetVol

open TetVol in
/-- The volume of the hull of four points is one sixth of the absolute value of the determinant
of the three edge vectors at the first point. -/
theorem tet_volume (p : Fin 4 → E3) : volume.real (convexHull ℝ (range p))
    = |Matrix.det (Matrix.of fun i j : Fin 3 => (p i.succ - p 0) j)| / 6 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 => (p i.succ - p 0) j with hM
  have hset : convexHull ℝ (range p) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      ((fun y => y + (fun k => p 0 k)) '' (Matrix.toLin' M.transpose '' corner)) := by
    ext z
    rw [mem_hull_iff, mem_preimage, image_image]
    constructor
    · rintro ⟨w, hw, hw1, rfl⟩
      rw [Fin.sum_univ_succ] at hw1
      refine ⟨fun i => w i.succ, ⟨fun i => hw _, by linarith [hw 0]⟩, ?_⟩
      ext k
      have h0 : w 0 = 1 - ∑ i : Fin 3, w i.succ := by linarith
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM,
        Matrix.of_apply, PiLp.sub_apply, MeasurableEquiv.coe_toLp_symm, Pi.add_apply]
      simp only [Fin.sum_univ_succ (n := 3), h0, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three]
      ring
    · rintro ⟨x, ⟨hx, hx1⟩, hz⟩
      refine ⟨Fin.cons (1 - ∑ i, x i) x, fun i => ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hx1
        · simpa using hx i
      · rw [Fin.sum_univ_succ]; simp
      · ext k
        have hk := congrFun hz k
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM,
          Matrix.of_apply, PiLp.sub_apply, MeasurableEquiv.coe_toLp_symm, Pi.add_apply] at hk
        rw [← hk]
        simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, WithLp.ofLp_add,
          WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul]
        simp only [Fin.sum_univ_three]
        ring
  rw [measureReal_def, hset,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,
    image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', Matrix.det_transpose, volume_corner,
    ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  ring

end Crystal.Cells
