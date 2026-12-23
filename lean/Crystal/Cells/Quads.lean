-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.FacePairs
public import Crystal.Cells.FaceToFace
public import Crystal.Cells.NoHoles

/-! The simplices that tile the cells of a layer sequence, and the simplex on the other side of
each facet. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Bar)
open scoped InnerProductSpace
open Function (update)

/-! ### Triple products -/

/-- The determinant of three vectors. -/
def triple (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem inner_eq_coords (a b : E3) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The squared determinant is the Gram determinant. -/
theorem triple_sq (a b c : E3) : triple a b c ^ 2 = ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ
    + 2 * ⟪a, b⟫_ℝ * ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ - ⟪a, a⟫_ℝ * ⟪b, c⟫_ℝ ^ 2 - ⟪b, b⟫_ℝ * ⟪a, c⟫_ℝ ^ 2
    - ⟪c, c⟫_ℝ * ⟪a, b⟫_ℝ ^ 2 := by
  simp only [inner_eq_coords, triple]
  ring

/-- The determinant is at most the product of the lengths. -/
theorem abs_triple_le (a b c : E3) : |triple a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have ha : ‖a‖ ^ 2 = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  have hb : ‖b‖ ^ 2 = b 0 * b 0 + b 1 * b 1 + b 2 * b 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  have hc : ‖c‖ ^ 2 = c 0 * c 0 + c 1 * c 1 + c 2 * c 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  set p := b 1 * c 2 - b 2 * c 1 with hp
  set q := b 2 * c 0 - b 0 * c 2 with hq
  set s := b 0 * c 1 - b 1 * c 0 with hs
  have h1 : triple a b c ^ 2 ≤ ‖a‖ ^ 2 * (p ^ 2 + q ^ 2 + s ^ 2) := by
    have e : triple a b c = a 0 * p + a 1 * q + a 2 * s := rfl
    rw [e, ha]
    nlinarith [sq_nonneg (a 0 * q - a 1 * p), sq_nonneg (a 0 * s - a 2 * p),
      sq_nonneg (a 1 * s - a 2 * q)]
  have h2 : p ^ 2 + q ^ 2 + s ^ 2 ≤ ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
    rw [hb, hc, hp, hq, hs]
    nlinarith [sq_nonneg (b 0 * c 0 + b 1 * c 1 + b 2 * c 2)]
  calc triple a b c ^ 2 ≤ ‖a‖ ^ 2 * (p ^ 2 + q ^ 2 + s ^ 2) := h1
    _ ≤ ‖a‖ ^ 2 * (‖b‖ ^ 2 * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (‖a‖ * ‖b‖ * ‖c‖) ^ 2 := by ring

/-- The determinant of three vectors of length at most `√2` changes by at most `13/100` if each
vector changes by at most `2/100`. -/
theorem abs_triple_sub_le {a b c a' b' c' : E3} (ha : ‖a‖ ≤ √2) (hb : ‖b‖ ≤ √2) (hc : ‖c‖ ≤ √2)
    (ha' : ‖a' - a‖ ≤ 2 / 100) (hb' : ‖b' - b‖ ≤ 2 / 100) (hc' : ‖c' - c‖ ≤ 2 / 100) :
    |triple a' b' c' - triple a b c| ≤ 13 / 100 := by
  have h2 : (√2 : ℝ) ≤ 142 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have e : triple a' b' c' - triple a b c
      = triple (a' - a) b' c' + triple a (b' - b) c' + triple a b (c' - c) := by
    simp only [triple, PiLp.sub_apply]; ring
  have hB : ‖b'‖ ≤ 144 / 100 := by
    have h := norm_add_le (b' - b) b
    rw [sub_add_cancel] at h; linarith
  have hC : ‖c'‖ ≤ 144 / 100 := by
    have h := norm_add_le (c' - c) c
    rw [sub_add_cancel] at h; linarith
  have key : ∀ x y z : E3, ∀ α β γ : ℝ, ‖x‖ ≤ α → ‖y‖ ≤ β → ‖z‖ ≤ γ →
      |triple x y z| ≤ α * β * γ := by
    intro x y z α β γ hx hy hz
    have hα := (norm_nonneg x).trans hx
    have hβ := (norm_nonneg y).trans hy
    exact (abs_triple_le x y z).trans (mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hα) hz
      (norm_nonneg _) (mul_nonneg hα hβ))
  have h3 := key _ _ _ _ _ _ ha' hB hC
  have h4 := key _ _ _ _ _ _ (ha.trans h2) hb' hC
  have h5 := key _ _ _ _ _ _ (ha.trans h2) (hb.trans h2) hc'
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-! ### The signed volume of a simplex -/

/-- Six times the signed volume of the simplex with vertices `T`. -/
def vol6 (T : Fin 4 → E3) : ℝ := triple (T 1 - T 0) (T 2 - T 0) (T 3 - T 0)

/-- Inner products of edge vectors in terms of squared distances. -/
theorem inner_sub_eq_dist (o a b : E3) :
    ⟪a - o, b - o⟫_ℝ = (dist o a ^ 2 + dist o b ^ 2 - dist a b ^ 2) / 2 := by
  have h := norm_sub_sq_real (a - o) (b - o)
  rw [sub_sub_sub_cancel_right] at h
  rw [dist_comm o a, dist_comm o b, dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
  ring

/-- The squared volume in terms of the squared edge lengths. -/
theorem vol6_sq (T : Fin 4 → E3) {d : Fin 4 → Fin 4 → ℝ}
    (hd : ∀ i j, i < j → dist (T i) (T j) ^ 2 = d i j) :
    vol6 T ^ 2 = d 0 1 * d 0 2 * d 0 3
      + 2 * ((d 0 1 + d 0 2 - d 1 2) / 2) * ((d 0 1 + d 0 3 - d 1 3) / 2)
        * ((d 0 2 + d 0 3 - d 2 3) / 2)
      - d 0 1 * ((d 0 2 + d 0 3 - d 2 3) / 2) ^ 2 - d 0 2 * ((d 0 1 + d 0 3 - d 1 3) / 2) ^ 2
      - d 0 3 * ((d 0 1 + d 0 2 - d 1 2) / 2) ^ 2 := by
  rw [vol6, triple_sq]
  simp only [inner_sub_eq_dist, dist_self]
  rw [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide),
    hd 1 3 (by decide), hd 2 3 (by decide)]
  ring

/-- With three vertices fixed, the signed volume is an affine function of the fourth one. -/
theorem vol6_affine (T : Fin 4 → E3) (k : Fin 4) :
    ∃ (n : E3) (c : ℝ), ∀ z, vol6 (update T k z) = ⟪n, z⟫_ℝ + c := by
  let f : E3 → ℝ := fun z => vol6 (update T k z)
  refine ⟨!₂[f (EuclideanSpace.single 0 1) - f 0, f (EuclideanSpace.single 1 1) - f 0,
    f (EuclideanSpace.single 2 1) - f 0], f 0, fun z => ?_⟩
  rw [inner_eq_coords]
  fin_cases k <;> simp [f, vol6, triple, Function.update] <;> ring

/-- A simplex with two equal vertices has volume zero. -/
theorem vol6_update_eq_zero (T : Fin 4 → E3) {k j : Fin 4} (h : j ≠ k) :
    vol6 (update T k (T j)) = 0 := by
  fin_cases k <;> fin_cases j <;> first
    | exact absurd rfl h
    | (simp [vol6, triple, Function.update]; try ring)

/-- A simplex with nonzero volume has affinely independent vertices. -/
theorem affineIndependent_of_vol6 {T : Fin 4 → E3} (h : vol6 T ≠ 0) : AffineIndependent ℝ T := by
  rw [affineIndependent_four_iff]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (T i.succ - T 0) j
  have hdet : M.det = vol6 T := by
    have e0 : ∀ j, M 0 j = (T 1 - T 0) j := fun _ => rfl
    have e1 : ∀ j, M 1 j = (T 2 - T 0) j := fun _ => rfl
    have e2 : ∀ j, M 2 j = (T 3 - T 0) j := fun _ => rfl
    rw [Matrix.det_fin_three, vol6, triple]
    simp only [e0, e1, e2]
    ring
  have h1 : LinearIndependent ℝ fun i => M i :=
    Matrix.linearIndependent_rows_of_det_ne_zero (hdet.trans_ne h)
  exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap h1

open Cover in
/-- An affine function is the weighted mean of its values at the vertices of a simplex. -/
theorem affine_eq_sum (b : AffineBasis (Fin 4) ℝ E3) (n : E3) (c : ℝ) (z : E3) :
    ⟪n, z⟫_ℝ + c = ∑ i, b.coord i z * (⟪n, b i⟫_ℝ + c) := by
  conv_lhs => rw [← b.linear_combination_coord_eq_self z]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, b.sum_coord_apply_eq_one, one_mul,
    inner_sum, real_inner_smul_right]

/-- An affine function that vanishes at all vertices except the `k`-th one is a multiple of the
`k`-th coordinate. -/
theorem affine_eq_coord (b : AffineBasis (Fin 4) ℝ E3) {n : E3} {c : ℝ} {k : Fin 4}
    (h : ∀ j, j ≠ k → ⟪n, b j⟫_ℝ + c = 0) (z : E3) :
    ⟪n, z⟫_ℝ + c = b.coord k z * (⟪n, b k⟫_ℝ + c) := by
  rw [affine_eq_sum b, Finset.sum_eq_single k (fun j _ hj => by rw [h j hj, mul_zero]) (by simp)]

/-- A point with negative `k`-th coordinate lies on the other side of the facet opposite to the
`k`-th vertex. -/
theorem sOppSide_of_coord_neg (b : AffineBasis (Fin 4) ℝ E3) {k : Fin 4} {y : E3}
    (h : b.coord k y < 0) : (affineSpan ℝ (b '' {k}ᶜ)).SOppSide (b k) y := by
  have h0 : ∀ p ∈ affineSpan ℝ (b '' {k}ᶜ), b.coord k p = 0 := by
    intro p hp
    refine affineSpan_induction (p := fun p => b.coord k p = 0) hp ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩
      exact b.coord_apply_ne fun h => hj h.symm
    · intro c u v w hu hv hw
      rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, hu, hv, hw]
      simp
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · set c := b.coord k y with hc
    have ht : 0 < 1 - c := by linarith
    have hw : Wbtw ℝ (b k) (AffineMap.lineMap (b k) y (1 / (1 - c))) y := by
      refine ⟨1 / (1 - c), ⟨by positivity, ?_⟩, rfl⟩
      rw [div_le_one ht]; linarith
    refine hw.wOppSide₁₃ ?_
    set p := AffineMap.lineMap (b k) y (1 / (1 - c)) with hp
    have hp0 : b.coord k p = 0 := by
      rw [hp, AffineMap.apply_lineMap, b.coord_apply_eq, ← hc, AffineMap.lineMap_apply_ring']
      field_simp
      ring
    have h2 := affineCombination_mem_affineSpan_image (k := ℝ) (s := Finset.univ)
      (w := fun i => b.coord i p) (b.sum_coord_apply_eq_one p) (s' := {k}ᶜ)
      (fun i _ hi => by
        rw [mem_compl_iff, not_not, mem_singleton_iff] at hi
        rw [hi]; exact hp0) b
    rwa [b.affineCombination_coord_eq_self] at h2
  · have h2 := h0 _ h1
    rw [b.coord_apply_eq] at h2
    exact one_ne_zero h2
  · exact h.ne (h0 _ h1)

open Cover in
/-- If exchanging the `k`-th vertex for `y` changes the orientation, then `y` lies on the other side
of the opposite facet. -/
theorem sOppSide_of_vol6 {T : Fin 4 → E3} {k : Fin 4} {y : E3}
    (h : vol6 T * vol6 (update T k y) < 0) : (affineSpan ℝ (T '' {k}ᶜ)).SOppSide (T k) y := by
  have hT : vol6 T ≠ 0 := left_ne_zero_of_mul h.ne
  have hI := affineIndependent_of_vol6 hT
  obtain ⟨n, c, hn⟩ := vol6_affine T k
  have h1 := affine_eq_coord (tetBasis T hI) (n := n) (c := c) (k := k)
    (fun j hj => by rw [tetBasis_coe, ← hn, vol6_update_eq_zero T hj]) y
  rw [tetBasis_coe, ← hn, ← hn, Function.update_eq_self] at h1
  refine sOppSide_of_coord_neg (tetBasis T hI) ?_
  rw [h1] at h
  by_contra! h2
  nlinarith [mul_nonneg h2 (sq_nonneg (vol6 T))]

open Cover in
/-- An affine function that vanishes on a facet and has opposite signs at the two apices shows that
the two simplices have opposite orientations. -/
theorem vol6_opposite {T : Fin 4 → E3} {k : Fin 4} {y : E3} (hT : vol6 T ≠ 0) {n : E3} {c : ℝ}
    (h0 : ∀ j, j ≠ k → ⟪n, T j⟫_ℝ + c = 0) (h1 : (⟪n, T k⟫_ℝ + c) * (⟪n, y⟫_ℝ + c) < 0) :
    vol6 T * vol6 (update T k y) < 0 := by
  have hI := affineIndependent_of_vol6 hT
  obtain ⟨n', c', hn⟩ := vol6_affine T k
  have h2 := affine_eq_coord (tetBasis T hI) (n := n') (c := c') (k := k)
    (fun j hj => by rw [tetBasis_coe, ← hn, vol6_update_eq_zero T hj]) y
  have h3 := affine_eq_coord (tetBasis T hI) (k := k) h0 y
  rw [tetBasis_coe, ← hn, ← hn, Function.update_eq_self] at h2
  rw [tetBasis_coe] at h3
  rw [h3] at h1
  have h4 : (tetBasis T hI).coord k y < 0 := by
    by_contra! h
    nlinarith [mul_nonneg h (sq_nonneg (⟪n, T k⟫_ℝ + c))]
  rw [h2]
  have h5 : 0 < vol6 T ^ 2 := by positivity
  nlinarith [mul_pos (neg_pos.mpr h4) h5]

/-! ### The simplices of a cell -/

/-- Four vertices of a cell that span a simplex of the triangulation: either all distances are one,
or two of the vertices are opposite in an octahedron and all other distances are one. -/
def Quad (C : Finset E3) (T : Fin 4 → E3) : Prop := (∀ i, T i ∈ C) ∧
  ((∀ i j, i ≠ j → dist (T i) (T j) = 1) ∨ ∃ c, IsOctAt c C ∧ ∃ a b, a ≠ b ∧
    T a + T b = (2 : ℝ) • c ∧
    ∀ i j, i ≠ j → (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → dist (T i) (T j) = 1)

/-- The squared length of a diagonal. -/
theorem sq_dist_diagonal {C : Finset E3} {c x y : E3} (hC : IsOctAt c C) (hx : x ∈ C)
    (h : x + y = (2 : ℝ) • c) : dist x y ^ 2 = 2 := by
  have e : y = (2 : ℝ) • c - x := by rw [← h, add_sub_cancel_left]
  rw [e]; exact hC.dist_opposite hx

/-- The vertices of a simplex are different. -/
theorem Quad.injective {C : Finset E3} {T : Fin 4 → E3} (h : Quad C T) :
    Function.Injective T := by
  intro i j hij
  by_contra hne
  have h0 : dist (T i) (T j) = 0 := by rw [hij, dist_self]
  rcases h.2 with h1 | ⟨c, hC, a, b, hab, hs, h1⟩
  · rw [h1 i j hne] at h0; exact one_ne_zero h0
  · by_cases h2 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h2
      have h3 := sq_dist_diagonal hC (h.1 i) hs
      rw [h0] at h3; norm_num at h3
    by_cases h4 : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := h4
      have h3 := sq_dist_diagonal hC (h.1 i) ((add_comm _ _).trans hs)
      rw [h0] at h3; norm_num at h3
    rw [h1 i j hne (by tauto) (by tauto)] at h0
    exact one_ne_zero h0

/-- All simplices have the same volume. -/
theorem Quad.vol6_sq {C : Finset E3} {T : Fin 4 → E3} (h : Quad C T) : vol6 T ^ 2 = 1 / 2 := by
  rcases h.2 with h1 | ⟨c, hC, a, b, hab, hs, h1⟩
  · rw [Crystal.Cells.vol6_sq T (d := fun _ _ => 1) fun i j hij => by rw [h1 i j hij.ne, one_pow]]
    norm_num
  · rw [Crystal.Cells.vol6_sq T
      (d := fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 else 1) fun i j hij => by
        by_cases h2 : i = a ∧ j = b
        · obtain ⟨rfl, rfl⟩ := h2
          rw [sq_dist_diagonal hC (h.1 i) hs]; simp
        by_cases h4 : i = b ∧ j = a
        · obtain ⟨rfl, rfl⟩ := h4
          rw [sq_dist_diagonal hC (h.1 i) ((add_comm _ _).trans hs)]; simp
        rw [h1 i j hij.ne (by tauto) (by tauto), one_pow]
        simp only [h2, h4, or_self, ite_false]]
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | norm_num

theorem Quad.vol6_ne_zero {C : Finset E3} {T : Fin 4 → E3} (h : Quad C T) : vol6 T ≠ 0 := by
  intro h0
  have h1 := h.vol6_sq
  rw [h0] at h1
  norm_num at h1

/-- The orientation of a simplex persists when its vertices move by at most `1/100`. -/
theorem Quad.vol6_mul_pos {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) {T : Fin 4 → E3}
    (h : Quad C T) {φ : E3 → E3} (hφ : ∀ x ∈ C, dist (φ x) x ≤ 1 / 100) :
    0 < vol6 T * vol6 (φ ∘ T) := by
  have hlen : ∀ i j, ‖T i - T j‖ ≤ √2 := by
    intro i j
    rw [← dist_eq_norm]
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    obtain ⟨c, r, hc⟩ := exists_isCircum hC
    have h3 := dist_triangle_right (T i) (T j) c
    have h4 : ∀ i, dist (T i) c ≤ √2 / 2 := fun i => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hc.rad _ (h.1 i), div_pow, Real.sq_sqrt (by norm_num)]
      linarith [hc.le]
    linarith [h4 i, h4 j]
  have hmove : ∀ i j, ‖(φ (T i) - φ (T j)) - (T i - T j)‖ ≤ 2 / 100 := by
    intro i j
    have e : (φ (T i) - φ (T j)) - (T i - T j) = (φ (T i) - T i) - (φ (T j) - T j) := by abel
    have h1 := hφ _ (h.1 i)
    have h2 := hφ _ (h.1 j)
    rw [dist_eq_norm] at h1 h2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h1 : |vol6 (φ ∘ T) - vol6 T| ≤ 13 / 100 :=
    abs_triple_sub_le (hlen 1 0) (hlen 2 0) (hlen 3 0) (hmove 1 0) (hmove 2 0) (hmove 3 0)
  have h2 := h.vol6_sq
  have h3 : |vol6 T| ≤ 1 := by
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [h2]; norm_num
  have h4 : |vol6 T * (vol6 (φ ∘ T) - vol6 T)| ≤ 1 * (13 / 100) := by
    rw [abs_mul]
    exact mul_le_mul h3 h1 (abs_nonneg _) zero_le_one
  have h5 := neg_le_of_abs_le h4
  nlinarith

/-! ### The simplex behind a facet -/

/-- Exchanging one vertex gives a simplex with all distances one. -/
theorem quad_update_tet {C : Finset E3} {T : Fin 4 → E3} {k : Fin 4} {y : E3}
    (hT : ∀ j, j ≠ k → T j ∈ C) (hd : ∀ i j, i ≠ k → j ≠ k → i ≠ j → dist (T i) (T j) = 1)
    (hy : y ∈ C) (hyd : ∀ j, j ≠ k → dist y (T j) = 1) : Quad C (update T k y) := by
  refine ⟨fun i => ?_, Or.inl fun i j hij => ?_⟩
  · by_cases hi : i = k
    · rw [hi, Function.update_self]; exact hy
    · rw [Function.update_of_ne hi]; exact hT i hi
  · by_cases hi : i = k
    · have hj : j ≠ k := fun h => hij (hi.trans h.symm)
      rw [hi, Function.update_self, Function.update_of_ne hj]; exact hyd j hj
    · by_cases hj : j = k
      · rw [hj, Function.update_self, Function.update_of_ne hi, dist_comm]; exact hyd i hi
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hd i j hi hj hij

/-- Exchanging one vertex of a triangle with side one for the point opposite to another vertex. -/
theorem quad_update_oct {C : Finset E3} {c : E3} (hC : IsOctAt c C) {T : Fin 4 → E3} {k l : Fin 4}
    (hlk : l ≠ k) (hT : ∀ j, j ≠ k → T j ∈ C)
    (hd : ∀ i j, i ≠ k → j ≠ k → i ≠ j → dist (T i) (T j) = 1) :
    Quad C (update T k ((2 : ℝ) • c - T l)) := by
  obtain ⟨-, hy, -⟩ := hC.2 _ (hT l hlk)
  have e : (2 : ℝ) • c - ((2 : ℝ) • c - T l) = T l := sub_sub_cancel _ _
  have hyd : ∀ j, j ≠ k → j ≠ l → dist ((2 : ℝ) • c - T l) (T j) = 1 := by
    intro j hj hjl
    refine (hC.2 _ hy).2.2 _ (hT j hj) (fun h => ?_) fun h => ?_
    · have h1 := hC.dist_opposite (hT l hlk)
      rw [← h, hd l j hlk hj hjl.symm] at h1
      norm_num at h1
    · rw [e] at h
      have h1 := hd l j hlk hj hjl.symm
      rw [h, dist_self] at h1
      exact zero_ne_one h1
  refine ⟨fun i => ?_, Or.inr ⟨c, hC, l, k, hlk, ?_, fun i j hij h1 h2 => ?_⟩⟩
  · by_cases hi : i = k
    · rw [hi, Function.update_self]; exact hy
    · rw [Function.update_of_ne hi]; exact hT i hi
  · rw [Function.update_self, Function.update_of_ne hlk, add_sub_cancel]
  · by_cases hi : i = k
    · have hj : j ≠ k := fun h => hij (hi.trans h.symm)
      rw [hi, Function.update_self, Function.update_of_ne hj]
      exact hyd j hj (by tauto)
    · by_cases hj : j = k
      · rw [hj, Function.update_self, Function.update_of_ne hi, dist_comm]
        exact hyd i hi (by tauto)
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hd i j hi hj hij

/-- Two different cells do not share four vertices. -/
theorem not_forall_mem_both {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C C' : Finset E3}
    (hC : C ∈ cells B) (hC' : C' ∈ cells B) (hne : C ≠ C') {T : Fin 4 → E3}
    (hT : Function.Injective T) (h : ∀ i, T i ∈ C ∧ T i ∈ C') : False := by
  have h1 := common_face_ncard hB hC hC' hne
  have h2 : (range T).ncard = 4 := by
    rw [← image_univ, ncard_image_of_injective _ hT, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have h3 : range T ⊆ (C : Set E3) ∩ C' := by
    rintro _ ⟨i, rfl⟩; exact h i
  have h4 := ncard_le_ncard h3 (C.finite_toSet.inter_of_left _)
  omega

/-- Behind a facet with sides one there is a simplex of the other cell at this facet. -/
theorem exists_exchange_outer {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {C : Finset E3}
    (hC : C ∈ cells (Bar σ)) {T : Fin 4 → E3} (hT : Quad C T) {k : Fin 4}
    (hd : ∀ i j, i ≠ k → j ≠ k → i ≠ j → dist (T i) (T j) = 1) :
    ∃ y, ∃ C' ∈ cells (Bar σ), Quad C' (update T k y) ∧ vol6 T * vol6 (update T k y) < 0 := by
  classical
  have hB := one_le_dist_of_site hσ
  set f : Finset E3 := (Finset.univ.erase k).image T with hf
  have hmem : ∀ j, j ≠ k → T j ∈ f := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have hf' : ∀ x ∈ f, ∃ j, j ≠ k ∧ T j = x := fun x hx => by
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hx
    exact ⟨j, (Finset.mem_erase.mp hj).1, h⟩
  have hcard : f.card = 3 := by
    rw [hf, Finset.card_image_of_injective _ hT.injective, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hfd : (f : Set E3).Pairwise (dist · · = 1) := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := hf' x hx
    obtain ⟨j, hj, rfl⟩ := hf' y hy
    exact hd i j hi hj fun h => hxy (by rw [h])
  obtain ⟨C', hC', hne, hfC'⟩ := exists_other_cell hσ hC
    (fun x hx => by obtain ⟨j, -, rfl⟩ := hf' x hx; exact hT.1 j) hcard hfd
  have hTC' : ∀ j, j ≠ k → T j ∈ C' := fun j hj => hfC' (hmem j hj)
  -- a further vertex of the other cell completes the facet
  obtain ⟨y, hyC', hQ⟩ : ∃ y ∈ C', Quad C' (update T k y) := by
    rcases hC'.2 with h | ⟨c, h⟩
    · obtain ⟨y, hy, hyf⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := f) (t := C')
        (by rw [hcard, h.1]; norm_num)
      exact ⟨y, hy, quad_update_tet hTC' hd hy fun j hj =>
        h.2 hy (hTC' j hj) fun h1 => hyf (h1 ▸ hmem j hj)⟩
    · obtain ⟨l, hl⟩ : ∃ l : Fin 4, l ≠ k := exists_ne k
      exact ⟨_, (h.2 _ (hTC' l hl)).2.1, quad_update_oct h hl hTC' hd⟩
  refine ⟨y, C', hC', hQ, ?_⟩
  -- the separating function of the two cells has opposite signs at the two apices
  have hTk : T k ∉ C' := fun h => not_forall_mem_both hB hC hC' hne.symm hT.injective fun i =>
    ⟨hT.1 i, by
      by_cases hi : i = k
      · rw [hi]; exact h
      · exact hTC' i hi⟩
  have hyC : y ∉ C := fun h => not_forall_mem_both hB hC hC' hne.symm hQ.injective fun i =>
    ⟨by
      by_cases hi : i = k
      · rw [hi, Function.update_self]; exact h
      · rw [Function.update_of_ne hi]; exact hT.1 i, hQ.1 i⟩
  obtain ⟨c₁, c₂, r₁, r₂, -, -, h1, h2, h3, -⟩ := face_separation hB hC hC' hne.symm
  have e : ∀ x, ⟪(2 : ℝ) • (c₂ - c₁), x⟫_ℝ + (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ + r₂)
      = powerDiff c₁ c₂ r₁ r₂ x := fun x => by rw [powerDiff_eq, real_inner_comm]
  refine vol6_opposite hT.vol6_ne_zero (n := (2 : ℝ) • (c₂ - c₁))
    (c := ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ + r₂) (fun j hj => ?_) ?_
  · rw [e]; exact h1 _ (hT.1 j) (hTC' j hj)
  · rw [e, e]
    have h4 := h2 _ (hT.1 k) hTk
    have h5 := h3 y hyC' hyC
    nlinarith

/-- Behind a facet that contains a diagonal of an octahedron there is a simplex of the same
octahedron. -/
theorem exists_exchange_inner {C : Finset E3} {c : E3} (hC : IsOctAt c C) {T : Fin 4 → E3}
    (hT : Quad C T) {a b k : Fin 4} (hab : a ≠ b) (hs : T a + T b = (2 : ℝ) • c)
    (hd : ∀ i j, i ≠ j → (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → dist (T i) (T j) = 1) (hka : k ≠ a)
    (hkb : k ≠ b) :
    ∃ y, Quad C (update T k y) ∧ vol6 T * vol6 (update T k y) < 0 := by
  obtain ⟨-, hy, -⟩ := hC.2 _ (hT.1 k)
  have hkd : ∀ j, j ≠ k → dist (T k) (T j) = 1 := fun j hj =>
    hd k j hj.symm (Or.inl hka) (Or.inl hkb)
  have hyd : ∀ j, j ≠ k → dist ((2 : ℝ) • c - T k) (T j) = 1 := by
    intro j hj
    refine (hC.2 _ hy).2.2 _ (hT.1 j) (fun h => ?_) fun h => ?_
    · have h1 := hC.dist_opposite (hT.1 k)
      rw [← h, hkd j hj] at h1
      norm_num at h1
    · rw [sub_sub_cancel] at h
      have h1 := hkd j hj
      rw [h, dist_self] at h1
      exact zero_ne_one h1
  refine ⟨(2 : ℝ) • c - T k, ⟨fun i => ?_, Or.inr ⟨c, hC, a, b, hab, ?_, fun i j hij h1 h2 => ?_⟩⟩,
    ?_⟩
  · by_cases hi : i = k
    · rw [hi, Function.update_self]; exact hy
    · rw [Function.update_of_ne hi]; exact hT.1 i
  · rw [Function.update_of_ne hka.symm, Function.update_of_ne hkb.symm, hs]
  · by_cases hi : i = k
    · have hj : j ≠ k := fun h => hij (hi.trans h.symm)
      rw [hi, Function.update_self, Function.update_of_ne hj]; exact hyd j hj
    · by_cases hj : j = k
      · rw [hj, Function.update_self, Function.update_of_ne hi, dist_comm]; exact hyd i hi
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hd i j hij h1 h2
  · obtain ⟨n, d, hn⟩ := vol6_affine T k
    have h1 := vol6_update_eq_zero T hka.symm
    have h2 := vol6_update_eq_zero T hkb.symm
    have h3 := hn (T k)
    rw [Function.update_eq_self] at h3
    rw [hn] at h1 h2 ⊢
    rw [← hs, inner_sub_right, inner_add_right]
    have h4 : 0 < vol6 T ^ 2 := by
      have := hT.vol6_ne_zero
      positivity
    have e : ⟪n, T a⟫_ℝ + ⟪n, T b⟫_ℝ - ⟪n, T k⟫_ℝ + d = -vol6 T := by linarith
    rw [e]
    nlinarith

/-- Behind every facet of a simplex there is a simplex with the opposite orientation. -/
theorem exists_exchange {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {C : Finset E3}
    (hC : C ∈ cells (Bar σ)) {T : Fin 4 → E3} (hT : Quad C T) (k : Fin 4) :
    ∃ y, ∃ C' ∈ cells (Bar σ), Quad C' (update T k y) ∧ vol6 T * vol6 (update T k y) < 0 := by
  rcases hT.2 with h | ⟨c, hO, a, b, hab, hs, hd⟩
  · exact exists_exchange_outer hσ hC hT fun i j _ _ hij => h i j hij
  by_cases hka : k = a
  · subst hka
    exact exists_exchange_outer hσ hC hT fun i j hi hj hij => hd i j hij (Or.inl hi) (Or.inr hj)
  by_cases hkb : k = b
  · subst hkb
    exact exists_exchange_outer hσ hC hT fun i j hi hj hij => hd i j hij (Or.inr hj) (Or.inl hi)
  obtain ⟨y, h1, h2⟩ := exists_exchange_inner hO hT hab hs hd hka hkb
  exact ⟨y, C, hC, h1, h2⟩

end Crystal.Cells
