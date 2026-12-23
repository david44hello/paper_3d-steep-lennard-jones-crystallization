-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs

/-! Distances between the sites of a close-packed layer sequence, in integer coordinates. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos N Site Bar eps up dn Hex Cap Star)

/-! ### The coordinate map -/

/-- The coordinate map is additive. -/
theorem pos_add (P Q : Z3) : pos (P + Q) = pos P + pos Q := by
  ext i
  fin_cases i <;> simp [pos] <;> ring

/-- The coordinate map respects differences. -/
theorem pos_sub (P Q : Z3) : pos (P - Q) = pos P - pos Q := by
  rw [eq_sub_iff_add_eq, ← pos_add, sub_add_cancel]

/-- The squared length of a site vector is its integer form divided by nine. -/
theorem norm_pos_sq (P : Z3) : ‖pos P‖ ^ 2 = N P / 9 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : (√(2 / 3) : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change ((P.1 + P.2.1 / 2 : ℝ) / 3) ^ 2 + (√3 / 6 * P.2.1) ^ 2 + (√(2 / 3) * P.2.2) ^ 2 = _
  rw [mul_pow, mul_pow, div_pow (√3), h3, h23]
  simp only [N]
  push_cast
  ring

/-- The squared distance of two sites in integer coordinates. -/
theorem dist_pos_sq (P Q : Z3) : dist (pos P) (pos Q) ^ 2 = N (P - Q) / 9 := by
  rw [dist_eq_norm, ← pos_sub, norm_pos_sq]

/-- Two sites have distance one exactly if the integer form of the difference is nine. -/
theorem dist_pos_eq_one_iff {P Q : Z3} : dist (pos P) (pos Q) = 1 ↔ N (P - Q) = 9 := by
  rw [← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, dist_pos_sq,
    div_eq_one_iff_eq (by norm_num)]
  exact_mod_cast Iff.rfl

/-- Four times the integer form is a sum of three squares with weights. -/
theorem four_mul_N (P : Z3) : 4 * N P = 3 * P.1 ^ 2 + (P.1 + 2 * P.2.1) ^ 2 + 24 * P.2.2 ^ 2 := by
  simp only [N]; ring

theorem N_nonneg (P : Z3) : 0 ≤ N P := by
  have h := four_mul_N P
  nlinarith [sq_nonneg P.1, sq_nonneg (P.1 + 2 * P.2.1), sq_nonneg P.2.2]

/-- The integer form vanishes only at the origin. -/
theorem N_eq_zero {P : Z3} (h : N P = 0) : P = 0 := by
  have h1 := four_mul_N P
  rw [h] at h1
  have h2 := sq_nonneg P.1
  have h3 := sq_nonneg (P.1 + 2 * P.2.1)
  have h4 := sq_nonneg P.2.2
  have h5 : P.1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by omega)
  have h6 : P.1 + 2 * P.2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by omega)
  have h7 : P.2.2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by omega)
  exact Prod.ext h5 (Prod.ext (by change P.2.1 = 0; omega) h7)

theorem N_neg (P : Z3) : N (-P) = N P := by
  simp only [N, Prod.fst_neg, Prod.snd_neg]; ring

theorem N_sub_comm (P Q : Z3) : N (P - Q) = N (Q - P) := by
  rw [← N_neg, neg_sub]

/-- Different coordinates give different points. -/
theorem pos_injective : Function.Injective pos := by
  intro P Q h
  have h1 := dist_pos_sq P Q
  rw [h, dist_self] at h1
  have h2 : (N (P - Q) : ℝ) = 0 := by linarith
  exact sub_eq_zero.mp (N_eq_zero (by exact_mod_cast h2))

/-! ### Differences of sites -/

/-- The letter of the next layer. -/
theorem letter_up {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) (i : ℤ) :
    σ (i + 1) = σ i + (eps σ i : ZMod 3) := by
  have key : ∀ a b : ZMod 3, a ≠ b → b ≠ a + 1 → b = a + ((-1 : ℤ) : ZMod 3) := by decide
  rw [eps]
  split_ifs with h
  · rw [h]; norm_num
  · exact key _ _ (hσ i) h

/-- The letter of the previous layer. -/
theorem letter_down {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) (i : ℤ) :
    σ (i - 1) = σ i + ((-eps σ (i - 1) : ℤ) : ZMod 3) := by
  have h := letter_up hσ (i - 1)
  rw [sub_add_cancel] at h
  rw [h]; push_cast; ring

theorem eps_cases (σ : ℤ → ZMod 3) (i : ℤ) : eps σ i = 1 ∨ eps σ i = -1 := by
  rw [eps]; split_ifs <;> simp

theorem up_cases (σ : ℤ → ZMod 3) (P : Z3) : up σ P = 1 ∨ up σ P = -1 := eps_cases σ _

theorem dn_cases (σ : ℤ → ZMod 3) (P : Z3) : dn σ P = 1 ∨ dn σ P = -1 := by
  rcases eps_cases σ (P.2.2 - 1) with h | h <;> simp [dn, h]

/-- The differences to the sites in the same layer and in the two neighbouring layers, for a site
with upper step `ε` and lower step `ε'`. -/
def IsStep (ε ε' : ℤ) (D : Z3) : Prop :=
  (D.2.2 = 0 ∧ 3 ∣ D.1 ∧ 3 ∣ D.2.1) ∨ (D.2.2 = 1 ∧ 3 ∣ D.1 - ε ∧ 3 ∣ D.2.1 - ε) ∨
    (D.2.2 = -1 ∧ 3 ∣ D.1 - ε' ∧ 3 ∣ D.2.1 - ε')

instance (ε ε' : ℤ) : DecidablePred (IsStep ε ε') := fun _ => by unfold IsStep; infer_instance

/-- An integer residue condition in terms of divisibility. -/
theorem cast_eq_add_iff {p a e : ℤ} {s : ZMod 3} (hp : (p : ZMod 3) = s) :
    ((p + a : ℤ) : ZMod 3) = s + (e : ZMod 3) ↔ 3 ∣ a - e := by
  rw [Int.cast_add, hp, add_right_inj, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num

/-- Steps from a site lead to sites. -/
theorem site_add {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {P D : Z3} (hP : P ∈ Site σ)
    (hD : IsStep (up σ P) (dn σ P) D) : P + D ∈ Site σ := by
  obtain ⟨h1, h2⟩ := hP
  rcases hD with ⟨h, h3, h4⟩ | ⟨h, h3, h4⟩ | ⟨h, h3, h4⟩
  · have h5 : P.2.2 + D.2.2 = P.2.2 := by rw [h, add_zero]
    have h6 : σ P.2.2 = σ P.2.2 + ((0 : ℤ) : ZMod 3) := by simp
    change ((P.1 + D.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2) ∧
      ((P.2.1 + D.2.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2)
    rw [h5]
    exact ⟨h6 ▸ (cast_eq_add_iff h1).mpr (by simpa using h3),
      h6 ▸ (cast_eq_add_iff h2).mpr (by simpa using h4)⟩
  · change ((P.1 + D.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2) ∧
      ((P.2.1 + D.2.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2)
    rw [h, letter_up hσ]
    exact ⟨(cast_eq_add_iff h1).mpr h3, (cast_eq_add_iff h2).mpr h4⟩
  · change ((P.1 + D.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2) ∧
      ((P.2.1 + D.2.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2)
    rw [h, ← sub_eq_add_neg, letter_down hσ]
    exact ⟨(cast_eq_add_iff h1).mpr h3, (cast_eq_add_iff h2).mpr h4⟩

/-- The difference of two sites in the same layer or in neighbouring layers is a step. -/
theorem step_of_site {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {P Q : Z3} (hP : P ∈ Site σ)
    (hQ : Q ∈ Site σ) (h : (Q - P).2.2 = 0 ∨ (Q - P).2.2 = 1 ∨ (Q - P).2.2 = -1) :
    IsStep (up σ P) (dn σ P) (Q - P) := by
  obtain ⟨D, rfl⟩ : ∃ D, Q = P + D := ⟨Q - P, (add_sub_cancel P Q).symm⟩
  rw [add_sub_cancel_left] at h ⊢
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨h3, h4⟩ := hQ
  change ((P.1 + D.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2) at h3
  change ((P.2.1 + D.2.1 : ℤ) : ZMod 3) = σ (P.2.2 + D.2.2) at h4
  rcases h with h | h | h
  · have h6 : σ P.2.2 = σ P.2.2 + ((0 : ℤ) : ZMod 3) := by simp
    rw [h, add_zero, h6] at h3 h4
    refine Or.inl ⟨h, ?_, ?_⟩
    · simpa using (cast_eq_add_iff h1).mp h3
    · simpa using (cast_eq_add_iff h2).mp h4
  · rw [h, letter_up hσ] at h3 h4
    exact Or.inr (Or.inl ⟨h, (cast_eq_add_iff h1).mp h3, (cast_eq_add_iff h2).mp h4⟩)
  · rw [h, ← sub_eq_add_neg, letter_down hσ] at h3 h4
    exact Or.inr (Or.inr ⟨h, (cast_eq_add_iff h1).mp h3, (cast_eq_add_iff h2).mp h4⟩)

/-- For steps the integer form is a multiple of nine. -/
theorem nine_dvd_N {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {D : Z3}
    (hD : IsStep ε ε' D) : 9 ∣ N D := by
  have key : ∀ e m n k : ℤ, e ^ 2 = 1 → k ^ 2 = 1 →
      N (3 * m + e, 3 * n + e, k) = 9 * (m ^ 2 + m * n + n ^ 2 + e * (m + n) + 1) := by
    intro e m n k he hk
    simp only [N]
    linear_combination 3 * he + 6 * hk
  have hsq : ∀ e : ℤ, e = 1 ∨ e = -1 → e ^ 2 = 1 := by rintro e (rfl | rfl) <;> norm_num
  obtain ⟨a, b, k⟩ := D
  rcases hD with ⟨h, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨h, ⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨h, ⟨m, hm⟩, ⟨n, hn⟩⟩
  · change k = 0 at h
    change a = 3 * m at hm
    change b = 3 * n at hn
    exact ⟨m ^ 2 + m * n + n ^ 2, by rw [h, hm, hn]; simp only [N]; ring⟩
  · change k = 1 at h
    change a - ε = 3 * m at hm
    change b - ε = 3 * n at hn
    rw [sub_eq_iff_eq_add] at hm hn
    exact ⟨_, by rw [h, hm, hn]; exact key ε m n 1 (hsq ε hε) (by norm_num)⟩
  · change k = -1 at h
    change a - ε' = 3 * m at hm
    change b - ε' = 3 * n at hn
    rw [sub_eq_iff_eq_add] at hm hn
    exact ⟨_, by rw [h, hm, hn]; exact key ε' m n (-1) (hsq ε' hε') (by norm_num)⟩

/-- The integer form of a difference of sites is 0, 9, 18 or at least 24. -/
theorem N_site_cases {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {P Q : Z3} (hP : P ∈ Site σ)
    (hQ : Q ∈ Site σ) : N (Q - P) = 0 ∨ N (Q - P) = 9 ∨ N (Q - P) = 18 ∨ 24 ≤ N (Q - P) := by
  by_cases h : (Q - P).2.2 = 0 ∨ (Q - P).2.2 = 1 ∨ (Q - P).2.2 = -1
  · have h1 := nine_dvd_N (up_cases σ P) (dn_cases σ P) (step_of_site hσ hP hQ h)
    have h2 := N_nonneg (Q - P)
    omega
  · refine Or.inr (Or.inr (Or.inr ?_))
    have h1 := four_mul_N (Q - P)
    have h2 : 4 ≤ (Q - P).2.2 ^ 2 := by
      push Not at h
      have h3 : 2 ≤ (Q - P).2.2 ∨ (Q - P).2.2 ≤ -2 := by omega
      rcases h3 with h3 | h3 <;> nlinarith
    nlinarith [sq_nonneg (Q - P).1, sq_nonneg ((Q - P).1 + 2 * (Q - P).2.1)]

/-- Different sites have distance at least one. -/
theorem one_le_dist_of_site {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) :
    (Bar σ).Pairwise (1 ≤ dist · ·) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
  have h1 : N (P - Q) ≠ 0 := fun h => hne (congrArg pos (sub_eq_zero.mp (N_eq_zero h)))
  have h2 : 9 ≤ N (P - Q) := by have := N_site_cases hσ hQ hP; omega
  have h3 : (9 : ℝ) ≤ N (P - Q) := by exact_mod_cast h2
  refine (sq_le_sq₀ zero_le_one dist_nonneg).mp ?_
  rw [dist_pos_sq]
  linarith

/-- Two different sites have distance one, the square root of two, or at least the square root of
eight thirds. -/
theorem dist_site_cases {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {x y : E3}
    (hx : x ∈ Bar σ) (hy : y ∈ Bar σ) (hne : x ≠ y) :
    dist x y = 1 ∨ dist x y = √2 ∨ √(8 / 3) ≤ dist x y := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  have h1 : N (P - Q) ≠ 0 := fun h => hne (congrArg pos (sub_eq_zero.mp (N_eq_zero h)))
  have h2 := dist_pos_sq P Q
  rcases (N_site_cases hσ hQ hP).resolve_left h1 with h | h | h
  · exact Or.inl (dist_pos_eq_one_iff.mpr h)
  · refine Or.inr (Or.inl ?_)
    rw [h] at h2
    rw [← Real.sqrt_sq (dist_nonneg (x := pos P) (y := pos Q)), h2]
    norm_num
  · refine Or.inr (Or.inr (Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩))
    have h3 : (24 : ℝ) ≤ N (P - Q) := by exact_mod_cast h
    rw [h2]
    linarith

/-! ### The twelve contacts -/

/-- A small box contains all vectors with integer form nine. -/
theorem box_of_N_eq_nine {D : Z3} (h : N D = 9) : D.1 ∈ Finset.Icc (-3 : ℤ) 3 ∧
    D.2.1 ∈ Finset.Icc (-3 : ℤ) 3 ∧ D.2.2 ∈ Finset.Icc (-1 : ℤ) 1 := by
  have h1 := four_mul_N D
  have h1' : 4 * N D = 3 * D.2.1 ^ 2 + (D.2.1 + 2 * D.1) ^ 2 + 24 * D.2.2 ^ 2 := by
    simp only [N]; ring
  have h2 := sq_nonneg (D.1 + 2 * D.2.1)
  have h3 := sq_nonneg (D.2.1 + 2 * D.1)
  have h4 := sq_nonneg D.2.2
  have h5 := sq_nonneg D.1
  have h6 := sq_nonneg D.2.1
  simp only [Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Among the vectors in the box, the steps with integer form nine are the star. -/
theorem star_of_box {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ a ∈ Finset.Icc (-3 : ℤ) 3, ∀ b ∈ Finset.Icc (-3 : ℤ) 3, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      IsStep ε ε' (a, b, k) → N (a, b, k) = 9 → (a, b, k) ∈ Star ε ε' := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- Members of the star are steps with integer form nine. -/
theorem star_spec {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ D ∈ Star ε ε', IsStep ε ε' D ∧ N D = 9 := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- The contacts of a site are exactly the members of its star. -/
theorem contact_iff_star {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {P D : Z3}
    (hP : P ∈ Site σ) : P + D ∈ Site σ ∧ N D = 9 ↔ D ∈ Star (up σ P) (dn σ P) := by
  constructor
  · rintro ⟨hQ, hN⟩
    obtain ⟨h1, h2, h3⟩ := box_of_N_eq_nine hN
    have h4 : D.2.2 = 0 ∨ D.2.2 = 1 ∨ D.2.2 = -1 := by
      rw [Finset.mem_Icc] at h3; omega
    have h5 := step_of_site hσ hP hQ (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at h5
    exact star_of_box (up_cases σ P) (dn_cases σ P) _ h1 _ h2 _ h3 h5 hN
  · intro hD
    obtain ⟨h1, h2⟩ := star_spec (up_cases σ P) (dn_cases σ P) D hD
    exact ⟨site_add hσ hP h1, h2⟩

end Crystal.Cells
