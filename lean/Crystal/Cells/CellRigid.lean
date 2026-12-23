-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs
public import Crystal.Cells.InnerProducts

/-! Regular tetrahedra and octahedra are infinitesimally rigid, their edge rates can be prescribed
freely, and each of them is an isometric image of the model cell. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-! ### Linear algebra with three independent vectors -/

/-- Three independent vectors form a basis of space. -/
theorem exists_basis {b : Fin 3 → E3} (hb : LinearIndependent ℝ b) :
    ∃ B : Basis (Fin 3) ℝ E3, ∀ i, B i = b i :=
  ⟨basisOfLinearIndependentOfCardEqFinrank hb (by simp), fun i => by simp⟩

/-- The inner products with three independent vectors can be prescribed. -/
theorem exists_inner_eq {b : Fin 3 → E3} (hb : LinearIndependent ℝ b) (g : Fin 3 → ℝ) :
    ∃ v : E3, ∀ i, ⟪b i, v⟫_ℝ = g i := by
  obtain ⟨B, hB⟩ := exists_basis hb
  let L : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.constr ℝ g)
  refine ⟨(InnerProductSpace.toDual ℝ E3).symm L, fun i => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change B.constr ℝ g (b i) = g i
  rw [← hB, Basis.constr_basis]

/-- A vector orthogonal to three independent vectors is zero. -/
theorem eq_zero_of_inner_eq_zero {b : Fin 3 → E3} (hb : LinearIndependent ℝ b) {v : E3}
    (h : ∀ i, ⟪b i, v⟫_ℝ = 0) : v = 0 := by
  obtain ⟨B, hB⟩ := exists_basis hb
  have h1 : ⟪v, v⟫_ℝ = 0 := by
    nth_rewrite 1 [← B.sum_repr v]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [hB, real_inner_smul_left, h, mul_zero]
  exact inner_self_eq_zero.mp h1

/-- The images of three independent vectors under an operator can be prescribed. -/
theorem exists_operator {b : Fin 3 → E3} (hb : LinearIndependent ℝ b) (s : Fin 3 → E3) :
    ∃ S : E3 →L[ℝ] E3, ∀ i, S (b i) = s i := by
  obtain ⟨B, hB⟩ := exists_basis hb
  refine ⟨LinearMap.toContinuousLinearMap (B.constr ℝ s), fun i => ?_⟩
  change B.constr ℝ s (b i) = s i
  rw [← hB, Basis.constr_basis]

/-- An operator is skew if it is antisymmetric on three independent vectors. -/
theorem skew_of_independent {b : Fin 3 → E3} (hb : LinearIndependent ℝ b) {S : E3 →L[ℝ] E3}
    (h : ∀ i j, ⟪S (b i), b j⟫_ℝ + ⟪S (b j), b i⟫_ℝ = 0) : Skew S := by
  obtain ⟨B, hB⟩ := exists_basis hb
  intro x
  have hx : x = ∑ i, B.repr x i • b i := by
    simp only [← hB]
    exact (B.sum_repr x).symm
  rw [hx]
  simp only [Fin.sum_univ_three, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (B.repr x 0) ^ 2 / 2 * h 0 0 + (B.repr x 1) ^ 2 / 2 * h 1 1
    + (B.repr x 2) ^ 2 / 2 * h 2 2 + B.repr x 0 * B.repr x 1 * h 0 1
    + B.repr x 0 * B.repr x 2 * h 0 2 + B.repr x 1 * B.repr x 2 * h 1 2

/-- Four points are affinely independent exactly if three difference vectors are independent. -/
theorem affineIndependent_four_iff {q : Fin 4 → E3} :
    AffineIndependent ℝ q ↔ LinearIndependent ℝ (fun j : Fin 3 => q j.succ - q 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
  refine (linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 4)) ?_).symm
  funext i
  fin_cases i <;> rfl

/-! ### The tetrahedron -/

/-- A nondegenerate tetrahedron is infinitesimally rigid. -/
theorem tet_rigid {q : Fin 4 → E3} (h : AffineIndependent ℝ q) :
    InfRigid {e : Fin 4 × Fin 4 | e.1 ≠ e.2} q := by
  have hb := affineIndependent_four_iff.mp h
  intro u hu
  obtain ⟨S, hS⟩ := exists_operator hb fun j => u j.succ - u 0
  refine ⟨S, skew_of_independent hb fun i j => ?_, u 0 - S (q 0), fun i => ?_⟩
  · have h0 : ∀ j : Fin 3, ⟪q j.succ - q 0, u j.succ - u 0⟫_ℝ = 0 := fun j =>
      hu (j.succ, 0) (Fin.succ_ne_zero j)
    have h1 : ⟪q i.succ - q j.succ, u i.succ - u j.succ⟫_ℝ = 0 := by
      by_cases hij : i = j
      · rw [hij, sub_self, inner_zero_left]
      · exact hu (i.succ, j.succ) fun h2 => hij (Fin.succ_injective _ h2)
    have h2 := h0 i
    have h3 := h0 j
    have h4 : ⟪q i.succ - q j.succ, u i.succ - u j.succ⟫_ℝ
        = ⟪(q i.succ - q 0) - (q j.succ - q 0), (u i.succ - u 0) - (u j.succ - u 0)⟫_ℝ := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    rw [h4, inner_sub_left, inner_sub_right (q i.succ - q 0) (u i.succ - u 0),
      inner_sub_right (q j.succ - q 0) (u i.succ - u 0), h2, h3] at h1
    rw [hS, hS, real_inner_comm, real_inner_comm (q i.succ - q 0)]
    linarith
  · refine Fin.cases ?_ (fun j => ?_) i
    · abel
    · have h1 := hS j
      rw [map_sub, sub_eq_iff_eq_add] at h1
      rw [h1]; abel

/-- The edge rates of a nondegenerate tetrahedron can be prescribed freely. -/
theorem tet_rates_surjective {q : Fin 4 → E3} (h : AffineIndependent ℝ q)
    (d : Fin 4 → Fin 4 → ℝ) (hd : ∀ i j, d i j = d j i) :
    ∃ u : Fin 4 → E3, ∀ i j, i ≠ j → ⟪q i - q j, u i - u j⟫_ℝ = d i j := by
  have hb := affineIndependent_four_iff.mp h
  have hv : ∀ j : Fin 3, ∃ v : E3, ∀ i : Fin 3, ⟪q i.succ - q 0, v⟫_ℝ
      = if i = j then d 0 j.succ else (d 0 i.succ + d 0 j.succ - d i.succ j.succ) / 2 :=
    fun j => exists_inner_eq hb _
  choose v hv using hv
  have h0 : ∀ j : Fin 3, ⟪q j.succ - q 0, v j⟫_ℝ = d 0 j.succ := fun j => by rw [hv, ite_eq_left rfl]
  refine ⟨Fin.cons 0 v, ?_⟩
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      rw [Fin.cons_zero, Fin.cons_succ, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub, h0]
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_succ, sub_zero, h0, hd]
    | succ j =>
      have hne : i ≠ j := fun h2 => hij (congrArg Fin.succ h2)
      rw [Fin.cons_succ, Fin.cons_succ, ← sub_sub_sub_cancel_right (q i.succ) (q j.succ) (q 0),
        inner_sub_left, inner_sub_right _ (v i), inner_sub_right _ (v i), h0, h0, hv, hv,
        ite_eq_right hne,
        ite_eq_right hne.symm, hd j.succ i.succ]
      ring

/-! ### The octahedron -/

/-- Three nonzero pairwise orthogonal vectors are independent. -/
theorem independent_of_orthogonal {a : Fin 3 → E3} (h0 : ∀ i, a i ≠ 0)
    (ho : Pairwise fun i j => ⟪a i, a j⟫_ℝ = 0) : LinearIndependent ℝ a :=
  linearIndependent_of_ne_zero_of_inner_eq_zero h0 ho

/-- An octahedron with orthogonal diagonals is infinitesimally rigid for its twelve edges. -/
theorem oct_rigid {a : Fin 3 → E3} (c : E3) (h0 : ∀ i, a i ≠ 0)
    (ho : Pairwise fun i j => ⟪a i, a j⟫_ℝ = 0) :
    InfRigid {e : (Fin 3 × Bool) × (Fin 3 × Bool) | e.1.1 ≠ e.2.1}
      (fun i => c + (if i.2 then a i.1 else -a i.1)) := by
  have hb := independent_of_orthogonal h0 ho
  intro u hu
  -- the four sign cases of an edge direction
  have hpp : ∀ i j, i ≠ j → ⟪a i, u (i, true)⟫_ℝ - ⟪a i, u (j, true)⟫_ℝ
      - ⟪a j, u (i, true)⟫_ℝ + ⟪a j, u (j, true)⟫_ℝ = 0 := by
    intro i j hij
    have h1 := hu ((i, true), (j, true)) hij
    simp only [ite_true, add_sub_add_left_eq_sub, inner_sub_left, inner_sub_right] at h1
    linarith
  have hpm : ∀ i j, i ≠ j → ⟪a i, u (i, true)⟫_ℝ - ⟪a i, u (j, false)⟫_ℝ
      + ⟪a j, u (i, true)⟫_ℝ - ⟪a j, u (j, false)⟫_ℝ = 0 := by
    intro i j hij
    have h1 := hu ((i, true), (j, false)) hij
    simp only [ite_true, Bool.false_eq_true, ite_false, add_sub_add_left_eq_sub, inner_sub_left,
      inner_sub_right, inner_neg_left] at h1
    linarith
  have hmm : ∀ i j, i ≠ j → -⟪a i, u (i, false)⟫_ℝ + ⟪a i, u (j, false)⟫_ℝ
      + ⟪a j, u (i, false)⟫_ℝ - ⟪a j, u (j, false)⟫_ℝ = 0 := by
    intro i j hij
    have h1 := hu ((i, false), (j, false)) hij
    simp only [Bool.false_eq_true, ite_false, add_sub_add_left_eq_sub, inner_sub_left,
      inner_sub_right, inner_neg_left] at h1
    linarith
  obtain ⟨S, hS⟩ := exists_operator hb fun i => (1 / 2 : ℝ) • (u (i, true) - u (i, false))
  -- the midpoints of the three diagonals move with one velocity
  have hadj : ∀ i j, i ≠ j → ⟪a i, (u (i, true) + u (i, false)) - (u (j, true) + u (j, false))⟫_ℝ
      = 0 := by
    intro i j hij
    simp only [inner_sub_right, inner_add_right]
    linarith [hpp i j hij, hpm i j hij, hmm i j hij, hpm j i hij.symm]
  have hmid : ∀ i j, (u (i, true) + u (i, false)) - (u (j, true) + u (j, false)) = 0 := by
    intro i j
    by_cases hij : i = j
    · rw [hij, sub_self]
    refine eq_zero_of_inner_eq_zero hb fun k => ?_
    by_cases hki : k = i
    · rw [hki]; exact hadj i j hij
    by_cases hkj : k = j
    · have h1 := hadj j i (Ne.symm hij)
      rw [hkj, ← neg_sub, inner_neg_right, h1, neg_zero]
    · have h1 := hadj k i hki
      have h2 := hadj k j hkj
      have h3 : (u (i, true) + u (i, false)) - (u (j, true) + u (j, false))
          = ((u (k, true) + u (k, false)) - (u (j, true) + u (j, false)))
            - ((u (k, true) + u (k, false)) - (u (i, true) + u (i, false))) := by abel
      rw [h3, inner_sub_right, h1, h2, sub_zero]
  -- the half diagonals change by a skew operator
  have hsum : ∀ i j, i ≠ j → ⟪a i, u (i, true) - u (i, false)⟫_ℝ
      + ⟪a j, u (j, true) - u (j, false)⟫_ℝ = 0 := by
    intro i j hij
    simp only [inner_sub_right]
    linarith [hpp i j hij, hpm i j hij, hmm i j hij, hpm j i hij.symm]
  have hself : ∀ i, ⟪a i, u (i, true) - u (i, false)⟫_ℝ = 0 := by
    intro i
    have h1 := hsum 0 1 (by decide)
    have h2 := hsum 0 2 (by decide)
    have h3 := hsum 1 2 (by decide)
    fin_cases i
    · change ⟪a 0, u (0, true) - u (0, false)⟫_ℝ = 0; linarith
    · change ⟪a 1, u (1, true) - u (1, false)⟫_ℝ = 0; linarith
    · change ⟪a 2, u (2, true) - u (2, false)⟫_ℝ = 0; linarith
  have hcross : ∀ i j, ⟪a i, u (j, true) - u (j, false)⟫_ℝ
      + ⟪a j, u (i, true) - u (i, false)⟫_ℝ = 0 := by
    intro i j
    by_cases hij : i = j
    · rw [hij, hself, add_zero]
    simp only [inner_sub_right]
    linarith [hpp i j hij, hpm i j hij, hmm i j hij, hpm j i (Ne.symm hij)]
  refine ⟨S, skew_of_independent hb fun i j => ?_,
    (1 / 2 : ℝ) • (u (0, true) + u (0, false)) - S c, ?_⟩
  · rw [hS, hS, real_inner_smul_left, real_inner_smul_left, real_inner_comm,
      real_inner_comm (a i)]
    linarith [hcross i j]
  · rintro ⟨i, s⟩
    have h1 := sub_eq_zero.mp (hmid 0 i)
    rw [h1]
    cases s
    · simp only [Bool.false_eq_true, ite_false, map_add, map_neg, hS]
      module
    · simp only [ite_true, map_add, hS]
      module

/-- The rates of the twelve edges of an octahedron with orthogonal diagonals can be prescribed
freely. -/
theorem oct_rates_surjective {a : Fin 3 → E3} (c : E3) (h0 : ∀ i, a i ≠ 0)
    (ho : Pairwise fun i j => ⟪a i, a j⟫_ℝ = 0)
    (d : Fin 3 × Bool → Fin 3 × Bool → ℝ) (hd : ∀ i j, d i j = d j i) :
    ∃ u : Fin 3 × Bool → E3, ∀ i j : Fin 3 × Bool, i.1 ≠ j.1 →
      ⟪(c + (if i.2 then a i.1 else -a i.1)) - (c + (if j.2 then a j.1 else -a j.1)),
        u i - u j⟫_ℝ = d i j := by
  have hb := independent_of_orthogonal h0 ho
  -- the sign averages of the prescribed values
  let s : Fin 3 → Fin 3 → ℝ := fun i j =>
    (d (i, true) (j, true) + d (i, true) (j, false) + d (i, false) (j, true)
      + d (i, false) (j, false)) / 4
  let α : Fin 3 → Fin 3 → ℝ := fun i j =>
    (d (i, true) (j, true) + d (i, true) (j, false) - d (i, false) (j, true)
      - d (i, false) (j, false)) / 4
  let β : Fin 3 → Fin 3 → ℝ := fun i j =>
    (d (i, true) (j, true) - d (i, true) (j, false) - d (i, false) (j, true)
      + d (i, false) (j, false)) / 4
  let γ : Fin 3 → ℝ := ![(s 0 1 + s 0 2 - s 1 2) / 2, (s 0 1 + s 1 2 - s 0 2) / 2,
    (s 0 2 + s 1 2 - s 0 1) / 2]
  have hU : ∀ j : Fin 3, ∃ v : E3, ∀ i, ⟪a i, v⟫_ℝ = if i = j then 0 else -α i j :=
    fun j => exists_inner_eq hb _
  have hV : ∀ j : Fin 3, ∃ v : E3, ∀ i, ⟪a i, v⟫_ℝ = if i = j then γ j else -β i j / 2 :=
    fun j => exists_inner_eq hb _
  choose U hU using hU
  choose V hV using hV
  have hγ : ∀ i j, i ≠ j → γ i + γ j = s i j := by
    have hs : ∀ i j, s i j = s j i := by
      intro i j
      simp only [s, hd (j, true), hd (j, false)]
      ring
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · change (s 0 1 + s 0 2 - s 1 2) / 2 + (s 0 1 + s 1 2 - s 0 2) / 2 = s 0 1; ring
    · change (s 0 1 + s 0 2 - s 1 2) / 2 + (s 0 2 + s 1 2 - s 0 1) / 2 = s 0 2; ring
    · change (s 0 1 + s 1 2 - s 0 2) / 2 + (s 0 1 + s 0 2 - s 1 2) / 2 = s 1 0
      rw [hs 1 0]; ring
    · change (s 0 1 + s 1 2 - s 0 2) / 2 + (s 0 2 + s 1 2 - s 0 1) / 2 = s 1 2; ring
    · change (s 0 2 + s 1 2 - s 0 1) / 2 + (s 0 1 + s 0 2 - s 1 2) / 2 = s 2 0
      rw [hs 2 0]; ring
    · change (s 0 2 + s 1 2 - s 0 1) / 2 + (s 0 1 + s 1 2 - s 0 2) / 2 = s 2 1
      rw [hs 2 1]; ring
  refine ⟨fun i => U i.1 + (if i.2 then V i.1 else -V i.1), ?_⟩
  rintro ⟨i, σ⟩ ⟨j, τ⟩ hij
  replace hij : i ≠ j := hij
  have h1 := hγ i j hij
  have e1 := hU i i
  have e2 := hU i j
  have e3 := hU j i
  have e4 := hU j j
  have e5 := hV i i
  have e6 := hV i j
  have e7 := hV j i
  have e8 := hV j j
  rw [ite_eq_left rfl] at e1 e4 e5 e8
  rw [ite_eq_right hij] at e3 e7
  rw [ite_eq_right hij.symm] at e2 e6
  simp only [s] at h1
  simp only [α, β, hd (j, true), hd (j, false)] at e2 e6
  simp only [α, β] at e3 e7
  cases σ <;> cases τ <;>
    simp only [ite_true, Bool.false_eq_true, ite_false, add_sub_add_left_eq_sub, inner_sub_left,
      inner_sub_right, inner_add_right, inner_neg_left, inner_neg_right, e1, e2, e3, e4, e5, e6,
      e7, e8] <;>
    linarith

/-! ### The model cells -/

/-- Four points at mutual distances one have the inner products of the regular tetrahedron. -/
theorem inner_of_unit_tet {v : Fin 4 → E3} (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1)
    (i j : Fin 3) : ⟪v i.succ - v 0, v j.succ - v 0⟫_ℝ = if i = j then 1 else 1 / 2 := by
  have h1 : ∀ j : Fin 3, ⟪v j.succ - v 0, v j.succ - v 0⟫_ℝ = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hv _ _ (Fin.succ_ne_zero j), one_pow]
  split_ifs with hij
  · rw [hij, h1]
  · have h2 : ‖(v i.succ - v 0) - (v j.succ - v 0)‖ = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm,
        hv _ _ fun h3 => hij (Fin.succ_injective _ h3)]
    have h3 := norm_sub_sq_real (v i.succ - v 0) (v j.succ - v 0)
    rw [h2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, h1] at h3
    linarith

/-- Four points at mutual distances one are affinely independent. -/
theorem affineIndependent_of_unit_tet {v : Fin 4 → E3}
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) : AffineIndependent ℝ v := by
  rw [affineIndependent_four_iff, Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ j : Fin 3, ∑ i, g i * (if j = i then 1 else 1 / 2) = 0 := by
    intro j
    have h2 := congrArg (fun x => ⟪v j.succ - v 0, x⟫_ℝ) hg
    simpa only [inner_sum, real_inner_smul_right, inner_of_unit_tet hv, inner_zero_right] using h2
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 2
  simp [Fin.sum_univ_three] at h2 h3 h4
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith

/-- The vertices of the model tetrahedron have mutual distance one. -/
theorem dist_tetQ {i j : Fin 4} (hij : i ≠ j) : dist (tetQ i) (tetQ j) = 1 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : dist (tetQ i) (tetQ j) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [tetQ, Fin.sum_univ_three, Real.dist_eq, sq_abs]
      field_simp
      nlinarith [h3]
  exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h1

/-- The model tetrahedron is infinitesimally rigid. -/
theorem tetQ_rigid : InfRigid {e : Fin 4 × Fin 4 | e.1 ≠ e.2} tetQ :=
  tet_rigid (affineIndependent_of_unit_tet fun _ _ h => dist_tetQ h)

/-- Two families of four points at mutual distances one differ by an isometry of space. -/
theorem exists_isometry_of_unit_tet {v w : Fin 4 → E3}
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) (hw : ∀ i j, i ≠ j → dist (w i) (w j) = 1) :
    ∃ g : E3 ≃ᵃⁱ[ℝ] E3, ∀ i, g (v i) = w i := by
  have hb := affineIndependent_four_iff.mp (affineIndependent_of_unit_tet hv)
  obtain ⟨B, hB⟩ := exists_basis hb
  obtain ⟨ρ, hρ⟩ := gram_isometry (fun j : Fin 3 => v j.succ - v 0)
    (fun j : Fin 3 => w j.succ - w 0)
    (fun i j => by rw [inner_of_unit_tet hv, inner_of_unit_tet hw])
    (by rw [← B.span_eq]; congr 2; funext i; exact (hB i).symm)
  refine ⟨AffineIsometryEquiv.mk' (fun x => ρ (x - v 0) + w 0) ρ (v 0) fun x => ?_, fun i => ?_⟩
  · simp
  · rw [AffineIsometryEquiv.coe_mk']
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [hρ j]; abel

/-- The vertices of a regular tetrahedron can be numbered. -/
theorem IsTet.exists_labels {C : Finset E3} (hC : IsTet C) : ∃ v : Fin 4 → E3,
    Function.Injective v ∧ (C : Set E3) = range v ∧ ∀ i j, i ≠ j → dist (v i) (v j) = 1 := by
  let e := C.equivFinOfCardEq hC.1
  have hinj : Function.Injective fun i => (e.symm i : E3) :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨fun i => e.symm i, hinj, ?_, fun i j hij => ?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
  · exact hC.2 (e.symm i).2 (e.symm j).2 fun h => hij (hinj h)

/-- Every regular tetrahedron with unit edges is an isometric image of the model tetrahedron. -/
theorem IsTet.exists_model {C : Finset E3} (hC : IsTet C) :
    ∃ g : E3 ≃ᵃⁱ[ℝ] E3, (C : Set E3) = range fun i => g (tetQ i) := by
  obtain ⟨v, -, hrange, hv⟩ := hC.exists_labels
  obtain ⟨g, hg⟩ := exists_isometry_of_unit_tet (fun _ _ h => dist_tetQ h) hv
  exact ⟨g, by rw [hrange]; congr 1; funext i; exact (hg i).symm⟩

/-- The model octahedron in the form centre plus or minus half diagonal. -/
theorem octQ_eq (i : Fin 3 × Bool) : octQ i = if i.2 then (1 / √2 : ℝ) • EuclideanSpace.single i.1 1
    else -((1 / √2 : ℝ) • (EuclideanSpace.single i.1 1 : E3)) := by
  rw [octQ]
  split_ifs
  · rfl
  · rw [neg_smul]

/-- The model octahedron is infinitesimally rigid for its twelve edges. -/
theorem octQ_rigid : InfRigid {e : (Fin 3 × Bool) × (Fin 3 × Bool) | e.1.1 ≠ e.2.1} octQ := by
  have h1 := oct_rigid (a := fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) 0
    (fun i => by simp) (fun i j hij => by
      simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, hij])
  have h2 : (fun i : Fin 3 × Bool => (0 : E3) + (if i.2 then
      (fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) i.1
      else -(fun i => (1 / √2 : ℝ) • (EuclideanSpace.single i 1 : E3)) i.1)) = octQ := by
    funext i
    rw [zero_add, octQ_eq]
  rwa [h2] at h1

/-- The half diagonals of a regular octahedron can be numbered. They are pairwise orthogonal and
have squared length one half. -/
theorem IsOctAt.exists_labels {c : E3} {C : Finset E3} (hC : IsOctAt c C) : ∃ a : Fin 3 → E3,
    (∀ i j, ⟪a i, a j⟫_ℝ = if i = j then 1 / 2 else 0) ∧
    (C : Set E3) = range fun i : Fin 3 × Bool => c + (if i.2 then a i.1 else -a i.1) := by
  classical
  obtain ⟨hcard, hC⟩ := hC
  have hsqrt : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hself : ∀ x ∈ C, ⟪x - c, x - c⟫_ℝ = 1 / 2 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, (hC x hx).1, hsqrt]
  have hopp : ∀ x ∈ C, (2 : ℝ) • c - x ≠ x := by
    intro x hx h
    have h1 : x - c = 0 := by
      have h2 : (2 : ℝ) • (x - c) = x - ((2 : ℝ) • c - x) := by module
      rw [h, sub_self] at h2
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h3 := hself x hx
    rw [h1, inner_zero_left] at h3
    norm_num at h3
  have hinv : ∀ x : E3, (2 : ℝ) • c - ((2 : ℝ) • c - x) = x := fun x => sub_sub_cancel _ _
  have horth : ∀ x ∈ C, ∀ y ∈ C, y ≠ x → y ≠ (2 : ℝ) • c - x → ⟪x - c, y - c⟫_ℝ = 0 := by
    intro x hx y hy h1 h2
    have h3 : ‖(x - c) - (y - c)‖ = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, (hC x hx).2.2 y hy h1 h2]
    have h4 := norm_sub_sq_real (x - c) (y - c)
    rw [h3, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hself x hx,
      hself y hy] at h4
    linarith
  -- choose one end of each diagonal
  obtain ⟨x₀, h₀⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  let C₁ := (C.erase x₀).erase ((2 : ℝ) • c - x₀)
  have hC₁ : C₁.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hopp x₀ h₀, (hC x₀ h₀).2.1⟩),
      Finset.card_erase_of_mem h₀, hcard]
  obtain ⟨x₁, h₁⟩ : C₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h₁a, h₁⟩ := Finset.mem_erase.mp h₁
  obtain ⟨h₁b, h₁⟩ := Finset.mem_erase.mp h₁
  let C₂ := (C₁.erase x₁).erase ((2 : ℝ) • c - x₁)
  have hC₂ : C₂.card = 2 := by
    have h1 : x₁ ∈ C₁ := Finset.mem_erase.mpr ⟨h₁a, Finset.mem_erase.mpr ⟨h₁b, h₁⟩⟩
    have h2 : (2 : ℝ) • c - x₁ ∈ C₁ := by
      refine Finset.mem_erase.mpr ⟨fun h => h₁b ?_, Finset.mem_erase.mpr ⟨fun h => h₁a ?_,
        (hC x₁ h₁).2.1⟩⟩
      · exact sub_right_injective h
      · rw [← h, hinv]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hopp x₁ h₁, h2⟩),
      Finset.card_erase_of_mem h1, hC₁]
  obtain ⟨x₂, h₂⟩ : C₂.Nonempty := Finset.card_pos.mp (by omega)
  have h₂' := h₂
  obtain ⟨h₂a, h₂⟩ := Finset.mem_erase.mp h₂
  obtain ⟨h₂b, h₂⟩ := Finset.mem_erase.mp h₂
  obtain ⟨h₂c, h₂⟩ := Finset.mem_erase.mp h₂
  obtain ⟨h₂d, h₂⟩ := Finset.mem_erase.mp h₂
  have hC₃ : (C₂.erase x₂).erase ((2 : ℝ) • c - x₂) = ∅ := by
    have h2 : (2 : ℝ) • c - x₂ ∈ C₂ := by
      refine Finset.mem_erase.mpr ⟨fun h => h₂b ?_, Finset.mem_erase.mpr ⟨fun h => h₂a ?_,
        Finset.mem_erase.mpr ⟨fun h => h₂d ?_, Finset.mem_erase.mpr ⟨fun h => h₂c ?_,
        (hC x₂ h₂).2.1⟩⟩⟩⟩
      · exact sub_right_injective h
      · rw [← h, hinv]
      · exact sub_right_injective h
      · rw [← h, hinv]
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hopp x₂ h₂, h2⟩),
      Finset.card_erase_of_mem h₂', hC₂]
  have hall : ∀ x ∈ C, x = x₀ ∨ x = (2 : ℝ) • c - x₀ ∨ x = x₁ ∨ x = (2 : ℝ) • c - x₁ ∨ x = x₂ ∨
      x = (2 : ℝ) • c - x₂ := by
    intro x hx
    by_contra! h
    obtain ⟨n0, n1, n2, n3, n4, n5⟩ := h
    have h1 : x ∈ (C₂.erase x₂).erase ((2 : ℝ) • c - x₂) := by
      simp only [C₁, C₂, Finset.mem_erase]
      exact ⟨n5, n4, n3, n2, n1, n0, hx⟩
    rw [hC₃] at h1
    exact absurd h1 (Finset.notMem_empty x)
  have h01 := horth x₀ h₀ x₁ h₁ h₁b h₁a
  have h02 := horth x₀ h₀ x₂ h₂ h₂d h₂c
  have h12 := horth x₁ h₁ x₂ h₂ h₂b h₂a
  refine ⟨![x₀ - c, x₁ - c, x₂ - c], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, hself x₀ h₀, hself x₁ h₁, hself x₂ h₂,
      real_inner_comm (x₀ - c) (x₁ - c), real_inner_comm (x₀ - c) (x₂ - c),
      real_inner_comm (x₁ - c) (x₂ - c), -inner_self_eq_norm_sq_to_K]
  · have hneg : ∀ x : E3, c + -(x - c) = (2 : ℝ) • c - x := fun x => by module
    ext x
    constructor
    · intro hx
      rcases hall x hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, true), add_sub_cancel _ _⟩
      · exact ⟨(0, false), hneg _⟩
      · exact ⟨(1, true), add_sub_cancel _ _⟩
      · exact ⟨(1, false), hneg _⟩
      · exact ⟨(2, true), add_sub_cancel _ _⟩
      · exact ⟨(2, false), hneg _⟩
    · rintro ⟨⟨i, s⟩, rfl⟩
      have key : ∀ y ∈ C, c + (if s then y - c else -(y - c)) ∈ C := by
        intro y hy
        cases s
        · simp only [Bool.false_eq_true, ite_false, hneg]
          exact (hC y hy).2.1
        · simpa only [ite_true, add_sub_cancel] using hy
      fin_cases i
      · exact key x₀ h₀
      · exact key x₁ h₁
      · exact key x₂ h₂

/-- Every regular octahedron with unit edges is an isometric image of the model octahedron, and
the isometry carries the origin to its centre. -/
theorem IsOctAt.exists_model {c : E3} {C : Finset E3} (hC : IsOctAt c C) :
    ∃ g : E3 ≃ᵃⁱ[ℝ] E3, g 0 = c ∧ (C : Set E3) = range fun i => g (octQ i) := by
  obtain ⟨a, ha, hrange⟩ := hC.exists_labels
  have hs : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  obtain ⟨ρ, hρ⟩ := gram_isometry (fun i : Fin 3 => (EuclideanSpace.single i 1 : E3))
    (fun i => √2 • a i) (fun i j => by
      rw [real_inner_smul_left, real_inner_smul_right, ha, ← mul_assoc, hs,
        EuclideanSpace.inner_single_left]
      by_cases hij : i = j <;> simp [hij])
    (by
      have h3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq
      rw [← h3]; congr 2; funext i; simp)
  refine ⟨AffineIsometryEquiv.mk' (fun x => ρ x + c) ρ 0 fun x => by simp, by simp, ?_⟩
  rw [hrange]
  congr 1
  funext i
  have h4 : ρ ((1 / √2 : ℝ) • EuclideanSpace.single i.1 1) = a i.1 := by
    rw [map_smul, hρ i.1, smul_smul, one_div, inv_mul_cancel₀ h2, one_smul]
  rw [AffineIsometryEquiv.coe_mk', octQ_eq, add_comm]
  split_ifs
  · rw [h4]
  · rw [map_neg, h4]

end Crystal.Cells
