-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.IdealCells
public import Crystal.Cells.ShareLipschitz
public import Crystal.Cells.VoronoiCells

/-! The volumes of the cells of a stacking with arbitrary bond lengths. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

/-! ### Regular cells -/

/-- An affine isometry does not change the volume of a hull. -/
theorem vol_of_model {ι : Type*} {S : Finset E3} {p : ι → E3} {g : E3 ≃ᵃⁱ[ℝ] E3}
    (h : (S : Set E3) = range fun i => g (p i)) :
    vol S = volume.real (convexHull ℝ (range p)) := by
  have h1 : (range fun i => g (p i)) = g '' range p := by rw [← range_comp]; rfl
  have h2 : convexHull ℝ (g '' range p) = g '' convexHull ℝ (range p) :=
    (g.toAffineEquiv.toAffineMap.image_convexHull _).symm
  have h3 : g '' convexHull ℝ (range p)
      = (fun y => g 0 + y) '' (g.linearIsometryEquiv '' convexHull ℝ (range p)) := by
    rw [image_image]
    refine image_congr fun y _ => ?_
    have := g.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_comm]
  unfold vol
  rw [h, h1, h2, h3, measureReal_def, measureReal_def, image_add_left, measure_preimage_add,
    LinearIsometryEquiv.image_eq_preimage_symm,
    g.linearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
      g.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding]

/-- The volume of the regular tetrahedron with unit edges. -/
theorem vol_unit_tet {S : Finset E3} (hS : Cells.IsTet S) : vol S = √2/12 := by
  obtain ⟨g, hg⟩ := hS.exists_model
  have h2 : √2 * √2 = (2:ℝ) := mul_self_sqrt (by norm_num)
  rw [vol_of_model hg, Cells.Share.volume_tet, Cells.Share.tc]
  field_simp
  linarith

/-- The volume of the regular octahedron with unit edges. -/
theorem vol_unit_oct {S : Finset E3} {c : E3} (hS : Cells.IsOctAt c S) : vol S = √2/3 := by
  obtain ⟨g, -, hg⟩ := hS.exists_model
  have h2 : √2 * √2 = (2:ℝ) := mul_self_sqrt (by norm_num)
  have h3 : Cells.Share.oc^3 = √2/4 := by
    rw [pow_succ, Cells.Share.oc_sq, Cells.Share.oc]
    field_simp
    linarith
  rw [vol_of_model hg, Cells.Share.volume_oct, h3]
  ring

/-! ### Cells of the unit stacking -/

variable {a : ℤ → ℤ}

theorem dist_unit_contact {i k : Ix} (h : q3 a i k = 3) :
    dist (bar a (1,1) i) (bar a (1,1) k) = 1 := by
  have h1 := bar_dist_sq_one a i k
  rw [h] at h1
  norm_num at h1
  rcases h1 with h1 | h1
  · exact h1
  · linarith [dist_nonneg (x := bar a (1,1) i) (y := bar a (1,1) k)]

theorem dist_unit_partner {i k : Ix} (h : q3 a i k = 6) :
    dist (bar a (1,1) i) (bar a (1,1) k) = √2 := by
  have h1 := bar_dist_sq_one a i k
  rw [h] at h1
  norm_num at h1
  rw [← h1, sqrt_sq dist_nonneg]

theorem bar_one_injective (ha : IsWord a) : Function.Injective (bar a (1,1)) := by
  intro i k h
  have h1 := bar_dist_sq_one a i k
  rw [h, dist_self] at h1
  have h2 : (q3 a i k : ℝ) = 0 := by linarith
  exact (q3_eq_zero_iff ha).1 (by exact_mod_cast h2)

/-- The sites of an ideal tetrahedron form a regular tetrahedron. -/
theorem unit_tet (ha : IsWord a) {T : Finset Ix} (hT : idTet a T) :
    Cells.IsTet (T.image (bar a (1,1))) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (bar_one_injective ha), hT.1], ?_⟩
  intro x hx y hy hne
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact dist_unit_contact (hT.2 k hk k' hk' fun h => hne (by rw [h]))

/-- The sites of an ideal octahedron form a regular octahedron. -/
theorem unit_oct (ha : IsWord a) {T : Finset Ix} (hT : idOct a T) :
    ∃ c, Cells.IsOctAt c (T.image (bar a (1,1))) := by
  have hinj := bar_one_injective ha
  have hex : ∀ k ∈ T, ∃ k' ∈ T, k' ≠ k ∧ q3 a k k' ≠ 3 ∧ ∀ l ∈ T, l ≠ k → q3 a k l ≠ 3 → l = k' := by
    intro k hk
    obtain ⟨k', ⟨h1, h2, h3⟩, h4⟩ := hT.2 k hk
    exact ⟨k', h1, h2, h3, fun l h5 h6 h7 => h4 l ⟨h5, h6, h7⟩⟩
  choose! p hpT hpne hpq hpu using hex
  let g := Function.invFun (bar a (1,1))
  have hg : ∀ k, g (bar a (1,1) k) = k := Function.leftInverse_invFun hinj
  refine Cells.isOct_of_pairs (by rw [Finset.card_image_of_injective _ hinj, hT.1])
    (P := fun x => bar a (1,1) (p (g x))) fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  simp only [hg]
  refine ⟨Finset.mem_image_of_mem _ (hpT k hk), ?_, ?_, ?_⟩
  · rw [← hpu (p k) (hpT k hk) k hk (hpne k hk).symm (by rw [q3_comm]; exact hpq k hk)]
  · exact dist_unit_partner (((ideal_oct ha k).2 T hT hk).2.2 k hk (p k) (hpT k hk)
      (hpne k hk).symm (hpq k hk)).1
  · intro y hy h1 h2
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    refine dist_unit_contact ?_
    by_contra h3
    exact h2 (by rw [hpu k hk l hl (fun h => h1 (by rw [h])) h3])

/-! ### Change of the bond lengths -/

/-- The linear map from the unit stacking to the stacking with bond lengths `z`. -/
def stretch (z : ℝ × ℝ) : E3 →ₗ[ℝ] E3 :=
  Matrix.toLpLin 2 2 (Matrix.diagonal ![z.1, z.1, hcpH z*√(3/2)])

theorem stretch_bar (a : ℤ → ℤ) (z : ℝ × ℝ) (i : Ix) :
    stretch z (bar a (1,1) i) = bar a z i := by
  have h1 : hcpH (1,1) = √(2/3) := by unfold hcpH; norm_num
  have h2 : √(3/2) * √(2/3) = (1:ℝ) := by rw [← sqrt_mul (by norm_num)]; norm_num
  ext j
  unfold stretch bar
  rw [h1]
  generalize √(3/2) = r at h2 ⊢
  generalize √(2/3) = r' at h2 ⊢
  fin_cases j
  · simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal]
    linear_combination (hcpH z*i.2.2)*h2

theorem det_stretch (z : ℝ × ℝ) : LinearMap.det (stretch z) = z.1^2*(hcpH z*√(3/2)) := by
  unfold stretch
  rw [LinearMap.det_toLpLin, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The volumes of all cells change by the same factor. -/
theorem vol_bar (a : ℤ → ℤ) (z : ℝ × ℝ) (T : Finset Ix) :
    vol (T.image (bar a z)) = z.1^2*(hcpH z*√(3/2)) * vol (T.image (bar a (1,1))) := by
  have h1 : ((T.image (bar a z) : Finset E3) : Set E3)
      = stretch z '' ((T.image (bar a (1,1)) : Finset E3) : Set E3) := by
    rw [Finset.coe_image, Finset.coe_image, image_image]
    exact image_congr fun i _ => (stretch_bar a z i).symm
  have h2 : 0 ≤ z.1^2*(hcpH z*√(3/2)) := by unfold hcpH; positivity
  unfold vol
  rw [h1, ← LinearMap.image_convexHull, measureReal_def, Measure.addHaar_image_linearMap,
    det_stretch, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg h2,
    measureReal_def]

/-- The volume of a tetrahedron in the stacking with bond lengths `z`. -/
theorem vol_tet (ha : IsWord a) (z : ℝ × ℝ) {T : Finset Ix} (hT : idTet a T) :
    vol (T.image (bar a z)) = z.1^2*(hcpH z*√(3/2)) * (√2/12) := by
  rw [vol_bar, vol_unit_tet (unit_tet ha hT)]

/-- The volume of an octahedron in the stacking with bond lengths `z`. -/
theorem vol_oct (ha : IsWord a) (z : ℝ × ℝ) {T : Finset Ix} (hT : idOct a T) :
    vol (T.image (bar a z)) = z.1^2*(hcpH z*√(3/2)) * (√2/3) := by
  obtain ⟨c, hc⟩ := unit_oct ha hT
  rw [vol_bar, vol_unit_oct hc]

/-- Two tetrahedra and one octahedron have the volume of one site. -/
theorem hcpVol_eq (z : ℝ × ℝ) : hcpVol z = z.1^2*(hcpH z*√(3/2)) * (√2/2) := by
  have h : √(3/2) * √2 = √3 := by rw [← sqrt_mul (by norm_num)]; norm_num
  unfold hcpVol
  linear_combination -(z.1^2*hcpH z/2)*h

end Crystal.Regular
