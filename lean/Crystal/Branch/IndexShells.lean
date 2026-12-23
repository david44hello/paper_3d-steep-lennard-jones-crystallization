-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! The index set of the two pure crystals, its first two shells, and its squared distances. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-! ### Integer form of the squared norm -/

/-- Three times the squared norm in the unit crystal, as an integer. -/
def nn3 (q : Cr) (i : Ix) : ℤ :=
  3*(i.1^2 + i.1*i.2.1 + i.2.1^2) + 3*off q i.2.2*(i.1+i.2.1) + off q i.2.2^2 + 2*i.2.2^2

theorem nn_eq_nn3 (q : Cr) (i : Ix) : nn q i = (nn3 q i : ℝ)/3 := by
  unfold nn nn3
  push_cast
  ring

/-- In the cubic crystal the integer form is three times a positive definite integral form. -/
theorem nn3_F (m n j : ℤ) : nn3 .F (m,n,j) = 3*(m^2+n^2+j^2+m*n+m*j+n*j) := by
  simp only [nn3, off]
  ring

theorem nn3_H_even {m n j : ℤ} (hj : Even j) : nn3 .H (m,n,j) = 3*(m^2+m*n+n^2) + 2*j^2 := by
  simp only [nn3, off, ite_eq_left hj]
  ring

theorem nn3_H_odd {m n j : ℤ} (hj : ¬ Even j) :
    nn3 .H (m,n,j) = 3*(m^2+m*n+n^2+m+n) + 1 + 2*j^2 := by
  simp only [nn3, off, ite_eq_right hj]
  ring

theorem int_sq_pos_of_ne {k : ℤ} (hk : k ≠ 0) : 1 ≤ k^2 := by
  have := sq_pos_of_ne_zero hk
  omega

/-- The hexagonal form is nonnegative, and at least one away from the origin. -/
theorem hexForm_nonneg (m n : ℤ) : 0 ≤ m^2+m*n+n^2 := by
  nlinarith [sq_nonneg (m+n), sq_nonneg m, sq_nonneg n]

theorem hexForm_pos {m n : ℤ} (h : ¬ (m = 0 ∧ n = 0)) : 1 ≤ m^2+m*n+n^2 := by
  have h1 : 0 < m^2 + n^2 := by
    by_cases hm : m = 0
    · have hn : n ≠ 0 := fun hn ↦ h ⟨hm, hn⟩
      have := int_sq_pos_of_ne hn
      nlinarith [sq_nonneg m]
    · have := int_sq_pos_of_ne hm
      nlinarith [sq_nonneg n]
  have h2 : 0 < 2*(m^2+m*n+n^2) := by nlinarith [sq_nonneg (m+n)]
  omega

/-- The shifted hexagonal form of an odd layer is nonnegative. -/
theorem hexForm_shift_nonneg (m n : ℤ) : 0 ≤ m^2+m*n+n^2+m+n := by
  have h2 : -1 ≤ 2*(m^2+m*n+n^2+m+n) := by
    nlinarith [sq_nonneg (m+n+1), sq_nonneg m, sq_nonneg n]
  omega

/-- The possible values of the integer form: `0` at the origin, `3` and `6` on the first two
shells, and at least `8` elsewhere. -/
theorem nn3_cases (q : Cr) (i : Ix) :
    i = 0 ∧ nn3 q i = 0 ∨ i ≠ 0 ∧ (nn3 q i = 3 ∨ nn3 q i = 6 ∨ 8 ≤ nn3 q i) := by
  obtain ⟨m, n, j⟩ := i
  by_cases h0 : ((m, n, j) : Ix) = 0
  · left
    refine ⟨h0, ?_⟩
    rw [h0]
    cases q <;> simp [nn3, off]
  · right
    refine ⟨h0, ?_⟩
    have h0' : ¬ (m = 0 ∧ n = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h0 rfl
    cases q with
    | F =>
      rw [nn3_F]
      have h1 : 0 < m^2+n^2+j^2 := by
        rcases not_and_or.1 h0' with h | h
        · nlinarith [int_sq_pos_of_ne h, sq_nonneg n, sq_nonneg j]
        · rcases not_and_or.1 h with h | h
          · nlinarith [int_sq_pos_of_ne h, sq_nonneg m, sq_nonneg j]
          · nlinarith [int_sq_pos_of_ne h, sq_nonneg m, sq_nonneg n]
      have h2 : 0 < 2*(m^2+n^2+j^2+m*n+m*j+n*j) := by nlinarith [sq_nonneg (m+n+j)]
      omega
    | H =>
      by_cases hj : Even j
      · rw [nn3_H_even hj]
        by_cases hj0 : j = 0
        · have h1 : ¬ (m = 0 ∧ n = 0) := fun h ↦ h0' ⟨h.1, h.2, hj0⟩
          have := hexForm_pos h1
          rw [hj0]
          omega
        · obtain ⟨r, hr⟩ := hj
          have hr0 : r ≠ 0 := by rintro rfl; exact hj0 (by simpa using hr)
          have h1 := int_sq_pos_of_ne hr0
          have h2 := hexForm_nonneg m n
          have h3 : j^2 = 4*r^2 := by rw [hr]; ring
          omega
      · rw [nn3_H_odd hj]
        have h2 := hexForm_shift_nonneg m n
        have hj0 : j ≠ 0 := by rintro rfl; exact hj (by decide)
        by_cases h1 : j^2 = 1
        · omega
        · have h3 : 9 ≤ j^2 := by
            obtain ⟨r, hr⟩ := Int.not_even_iff_odd.1 hj
            have hr0 : r ≠ 0 := by rintro rfl; exact h1 (by rw [hr]; norm_num)
            have hr1 : r ≠ -1 := by rintro rfl; exact h1 (by rw [hr]; norm_num)
            have h4 : 2 ≤ r^2+r := by
              rcases lt_or_gt_of_ne hr0 with h | h
              · have : r ≤ -2 := by omega
                nlinarith
              · nlinarith
            have h5 : j^2 = 4*(r^2+r)+1 := by rw [hr]; ring
            omega
          omega

/-! ### Bounds for the squared norm -/

theorem nn_zero (q : Cr) : nn q 0 = 0 := by
  rcases nn3_cases q 0 with h | h
  · rw [nn_eq_nn3, h.2]; simp
  · exact absurd rfl h.1

/-- Every index other than the origin has squared norm at least one. -/
theorem one_le_nn {q : Cr} {i : Ix} (hi : i ≠ 0) : 1 ≤ nn q i := by
  have h : 3 ≤ nn3 q i := by
    rcases nn3_cases q i with h | ⟨-, h | h | h⟩
    · exact absurd h.1 hi
    all_goals omega
  have h' : (3:ℝ) ≤ nn3 q i := by exact_mod_cast h
  rw [nn_eq_nn3]
  linarith

/-- The indices of squared norm at least one are exactly those other than the origin. -/
theorem one_le_nn_iff {q : Cr} {i : Ix} : 1 ≤ nn q i ↔ i ≠ 0 := by
  refine ⟨?_, one_le_nn⟩
  rintro h rfl
  rw [nn_zero] at h
  linarith

theorem nn_nonneg (q : Cr) (i : Ix) : 0 ≤ nn q i := by
  by_cases hi : i = 0
  · rw [hi, nn_zero]
  · linarith [one_le_nn (q := q) hi]

/-- The squared layer number is at most the squared norm times `3/2`. -/
theorem layer_sq_le (q : Cr) (i : Ix) : (i.2.2:ℝ)^2 ≤ 3/2*nn q i := by
  unfold nn
  nlinarith [sq_nonneg ((i.1:ℝ)+off q i.2.2/3 + ((i.2.1:ℝ)+off q i.2.2/3)),
    sq_nonneg ((i.1:ℝ)+off q i.2.2/3), sq_nonneg ((i.2.1:ℝ)+off q i.2.2/3)]

/-- The squared norm controls the three integer coordinates. -/
theorem nn3_lower (q : Cr) (i : Ix) : 2*(i.1^2+i.2.1^2+i.2.2^2) ≤ 3*nn3 q i := by
  obtain ⟨m, n, j⟩ := i
  cases q with
  | F =>
    rw [nn3_F]
    nlinarith [sq_nonneg (m+n+j), sq_nonneg m, sq_nonneg n, sq_nonneg j]
  | H =>
    by_cases hj : Even j
    · rw [nn3_H_even hj]
      nlinarith [sq_nonneg (m+n), sq_nonneg m, sq_nonneg n, sq_nonneg j]
    · rw [nn3_H_odd hj]
      have hj0 : j ≠ 0 := by rintro rfl; exact hj (by decide)
      have h1 := int_sq_pos_of_ne hj0
      simp only
      nlinarith [sq_nonneg (m-n), sq_nonneg (23*(m+n)+18)]

theorem nn_lower (q : Cr) (i : Ix) :
    2/9*((i.1:ℝ)^2+(i.2.1:ℝ)^2+(i.2.2:ℝ)^2) ≤ nn q i := by
  have h : (2:ℝ)*((i.1:ℝ)^2+(i.2.1:ℝ)^2+(i.2.2:ℝ)^2) ≤ 3*nn3 q i := by
    exact_mod_cast nn3_lower q i
  rw [nn_eq_nn3]
  linarith

/-! ### The first two shells -/

/-- The indices with all coordinates between `-3` and `3`. -/
def cube : Finset Ix := Finset.Icc (-3) 3 ×ˢ (Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3)

/-- The first shell: squared norm one. -/
def sh1 (q : Cr) : Finset Ix := cube.filter fun i ↦ nn3 q i = 3

/-- The second shell: squared norm two. -/
def sh2 (q : Cr) : Finset Ix := cube.filter fun i ↦ nn3 q i = 6

theorem mem_cube_of_nn3 {q : Cr} {i : Ix} (h : nn3 q i ≤ 6) : i ∈ cube := by
  have h1 := nn3_lower q i
  have key (k : ℤ) (hk : k^2 ≤ 9) : k ∈ Finset.Icc (-3:ℤ) 3 := by
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  simp only [cube, Finset.mem_product]
  exact ⟨key _ (by nlinarith [sq_nonneg i.2.1, sq_nonneg i.2.2]),
    key _ (by nlinarith [sq_nonneg i.1, sq_nonneg i.2.2]),
    key _ (by nlinarith [sq_nonneg i.1, sq_nonneg i.2.1])⟩

theorem mem_sh1 {q : Cr} {i : Ix} : i ∈ sh1 q ↔ nn q i = 1 := by
  have e : nn q i = 1 ↔ nn3 q i = 3 := by
    rw [nn_eq_nn3, div_eq_iff (by norm_num)]
    norm_num
    norm_cast
  rw [e, sh1, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_cube_of_nn3 (q := q) (by omega), h⟩⟩

theorem mem_sh2 {q : Cr} {i : Ix} : i ∈ sh2 q ↔ nn q i = 2 := by
  have e : nn q i = 2 ↔ nn3 q i = 6 := by
    rw [nn_eq_nn3, div_eq_iff (by norm_num)]
    norm_num
    norm_cast
  rw [e, sh2, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_cube_of_nn3 (q := q) (by omega), h⟩⟩

theorem disjoint_sh (q : Cr) : Disjoint (sh1 q) (sh2 q) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_sh1] at h1
  rw [mem_sh2, h1] at h2
  norm_num at h2

/-- Every index other than the origin lies on the first shell, on the second shell, or has squared
norm at least `8/3`. -/
theorem nn_shell {q : Cr} {i : Ix} (hi : i ≠ 0) : i ∈ sh1 q ∨ i ∈ sh2 q ∨ 8/3 ≤ nn q i := by
  rw [mem_sh1, mem_sh2, nn_eq_nn3]
  rcases nn3_cases q i with h | ⟨-, h | h | h⟩
  · exact absurd h.1 hi
  · left; rw [h]; norm_num
  · right; left; rw [h]; norm_num
  · right; right
    have h' : (8:ℝ) ≤ nn3 q i := by exact_mod_cast h
    linarith

/-- The first shell lies in the layers `-1`, `0`, `1`. -/
theorem sh1_layer (q : Cr) : ∀ i ∈ sh1 q, i.2.2 = 0 ∨ i.2.2^2 = 1 := by
  cases q <;> decide +kernel

/-- The second shell lies in the two adjacent layers. -/
theorem sh2_layer (q : Cr) : ∀ i ∈ sh2 q, i.2.2^2 = 1 := by
  cases q <;> decide +kernel

/-- Six points of the first shell lie in the layer of the origin. -/
theorem sh1_card_zero (q : Cr) : ((sh1 q).filter fun i ↦ i.2.2 = 0).card = 6 := by
  cases q <;> decide +kernel

/-- Six points of the first shell lie in the two adjacent layers. -/
theorem sh1_card_one (q : Cr) : ((sh1 q).filter fun i ↦ i.2.2^2 = 1).card = 6 := by
  cases q <;> decide +kernel

/-- The second shell has six points. -/
theorem sh2_card (q : Cr) : (sh2 q).card = 6 := by
  cases q <;> decide +kernel

/-- The sum over the first shell of a function of the squared layer number. -/
theorem sum_sh1 (q : Cr) (f : ℝ → ℝ) : ∑ i ∈ sh1 q, f ((i.2.2:ℝ)^2) = 6*f 0 + 6*f 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (sh1 q) fun i ↦ i.2.2 = 0]
  have h1 : ∑ i ∈ (sh1 q).filter (fun i ↦ i.2.2 = 0), f ((i.2.2:ℝ)^2) = 6*f 0 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f 0), Finset.sum_const, sh1_card_zero]
    · simp
    · intro i hi
      rw [(Finset.mem_filter.1 hi).2]
      norm_num
  have h2 : (sh1 q).filter (fun i ↦ ¬ i.2.2 = 0) = (sh1 q).filter fun i ↦ i.2.2^2 = 1 := by
    apply Finset.filter_congr
    intro i hi
    rcases sh1_layer q i hi with h | h
    · simp [h]
    · refine ⟨fun _ ↦ h, fun _ h0 ↦ ?_⟩
      rw [h0] at h
      norm_num at h
  have h3 : ∑ i ∈ (sh1 q).filter (fun i ↦ i.2.2^2 = 1), f ((i.2.2:ℝ)^2) = 6*f 1 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ f 1), Finset.sum_const, sh1_card_one]
    · simp
    · intro i hi
      have : ((i.2.2:ℝ))^2 = 1 := by exact_mod_cast (Finset.mem_filter.1 hi).2
      rw [this]
  rw [h1, h2, h3]

/-- The sum over the second shell of a function of the squared layer number. -/
theorem sum_sh2 (q : Cr) (f : ℝ → ℝ) : ∑ i ∈ sh2 q, f ((i.2.2:ℝ)^2) = 6*f 1 := by
  rw [Finset.sum_congr rfl (g := fun _ ↦ f 1), Finset.sum_const, sh2_card]
  · simp
  · intro i hi
    have : ((i.2.2:ℝ))^2 = 1 := by exact_mod_cast sh2_layer q i hi
    rw [this]

/-! ### Splitting off a shell -/

/-- A sum over a set that is the disjoint union of a finite set and a second set. -/
theorem tsum_split {p r : Ix → Prop} {t : Finset Ix} (h : ∀ i, p i ↔ i ∈ t ∨ r i)
    (hd : ∀ i ∈ t, ¬ r i) {g : Ix → ℝ} (hg : Summable fun i : {i // p i} ↦ g i) :
    ∑' i : {i // p i}, g i = ∑ i ∈ t, g i + ∑' i : {i // r i}, g i := by
  have e : {i | p i} = (t : Set Ix) ∪ {i | r i} := by
    ext i
    simpa using h i
  have hd' : Disjoint (t : Set Ix) {i | r i} := by
    rw [Set.disjoint_left]
    exact fun i hi ↦ hd i hi
  have hr : Summable (g ∘ ((↑) : {i | r i} → Ix)) := by
    have := hg.comp_injective (i := fun x : {i | r i} ↦ (⟨x.1, (h x.1).2 (Or.inr x.2)⟩ : {i // p i}))
      (fun x y hxy ↦ Subtype.ext (congrArg (fun w : {i // p i} ↦ w.1) hxy))
    exact this
  have h1 : ∑' i : {i // p i}, g i = ∑' i : ({i | p i} : Set Ix), g i := rfl
  rw [h1, e, Summable.tsum_union_disjoint hd' (t.summable g) hr]
  congr 1
  exact Finset.tsum_subtype t g

/-- Splitting off the first shell. -/
theorem tsum_sh1 {q : Cr} {g : Ix → ℝ} (hg : Summable fun i : {i : Ix // 1 ≤ nn q i} ↦ g i) :
    ∑' i : {i : Ix // 1 ≤ nn q i}, g i =
      ∑ i ∈ sh1 q, g i + ∑' i : {i : Ix // 2 ≤ nn q i}, g i := by
  refine tsum_split (fun i ↦ ?_) (fun i hi ↦ ?_) hg
  · constructor
    · intro h
      rcases nn_shell (q := q) (one_le_nn_iff.1 h) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mem_sh2.1 h1).ge
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact (mem_sh1.1 h).ge
      · linarith
  · rw [mem_sh1.1 hi]
    norm_num

/-- Splitting off the second shell. -/
theorem tsum_sh2 {q : Cr} {g : Ix → ℝ} (hg : Summable fun i : {i : Ix // 2 ≤ nn q i} ↦ g i) :
    ∑' i : {i : Ix // 2 ≤ nn q i}, g i =
      ∑ i ∈ sh2 q, g i + ∑' i : {i : Ix // 8/3 ≤ nn q i}, g i := by
  refine tsum_split (fun i ↦ ?_) (fun i hi ↦ ?_) hg
  · constructor
    · intro h
      rcases nn_shell (q := q) (one_le_nn_iff.1 (by linarith : (1:ℝ) ≤ nn q i)) with h1 | h1 | h1
      · rw [mem_sh1.1 h1] at h
        norm_num at h
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h | h)
      · exact (mem_sh2.1 h).ge
      · linarith
  · rw [mem_sh2.1 hi]
    norm_num

/-- The sum over all indices other than the origin is the sum over squared norm at least one. -/
theorem tsum_ne_zero (q : Cr) (g : Ix → ℝ) :
    ∑' i : {i : Ix // i ≠ 0}, g i = ∑' i : {i : Ix // 1 ≤ nn q i}, g i :=
  (Equiv.subtypeEquivRight fun i ↦ (one_le_nn_iff (q := q) (i := i)).symm).tsum_eq
    fun i : {i : Ix // 1 ≤ nn q i} ↦ g i

/-! ### Squared distances of the deformed crystals -/

/-- The squared distance of a point of the deformed crystal is linear in the squared
parameters. -/
theorem norm_pt_sq {z : ℝ × ℝ} (hz : z.1^2 ≤ 3*z.2^2) (q : Cr) (i : Ix) :
    ‖pt q z i‖^2 = sqd q i z := by
  have h3 : √3^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have h1 : hcpH z^2 = z.2^2 - z.1^2/3 := sq_sqrt (by linarith)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [pt, norm_eq_abs, sq_abs, sqd, nn]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (i.2.2:ℝ)^2*h1
    + z.1^2*(1/2*(i.2.1:ℝ)+1/6*off q i.2.2)^2*h3

/-- Near the unit crystal every squared distance changes by a small multiple of itself. -/
theorem sq_near {q : Cr} {i : Ix} {z : ℝ × ℝ} {δ : ℝ} (hδ : δ ≤ 1/4) (hz : ‖z - (1,1)‖ ≤ δ) :
    |sqd q i z - nn q i| ≤ 5*nn q i*δ := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hz
  have h1 : |z.1-1| ≤ δ := (norm_fst_le (z - (1,1))).trans hz
  have h2 : |z.2-1| ≤ δ := (norm_snd_le (z - (1,1))).trans hz
  have key (x : ℝ) (hx : |x-1| ≤ δ) : |x^2-1| ≤ 9/4*δ := by
    have e : x^2-1 = (x-1)*(x+1) := by ring
    have h3 : |x+1| ≤ 9/4 := by
      rw [abs_le] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    rw [e, abs_mul]
    calc |x-1| * |x+1| ≤ δ*(9/4) := by gcongr
      _ = _ := by ring
  have h3 := layer_sq_le q i
  have h4 := nn_nonneg q i
  have h5 : 0 ≤ (i.2.2:ℝ)^2 := sq_nonneg _
  have h6 : |nn q i - (i.2.2:ℝ)^2| + (i.2.2:ℝ)^2 ≤ 2*nn q i := by
    rcases abs_cases (nn q i - (i.2.2:ℝ)^2) with h | h <;> linarith [h.1]
  have e : sqd q i z - nn q i =
      (nn q i - (i.2.2:ℝ)^2)*(z.1^2-1) + (i.2.2:ℝ)^2*(z.2^2-1) := by
    unfold sqd
    ring
  rw [e]
  calc _ ≤ |nn q i - (i.2.2:ℝ)^2| * |z.1^2-1| + (i.2.2:ℝ)^2 * |z.2^2-1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h5]
    _ ≤ |nn q i - (i.2.2:ℝ)^2| * (9/4*δ) + (i.2.2:ℝ)^2 * (9/4*δ) := by
        gcongr
        · exact key _ h1
        · exact key _ h2
    _ = (|nn q i - (i.2.2:ℝ)^2| + (i.2.2:ℝ)^2)*(9/4*δ) := by ring
    _ ≤ 2*nn q i*(9/4*δ) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg h4 h0]

/-! ### Summability -/

theorem summable_one_add_sq : Summable fun m : ℤ ↦ (1+(m:ℝ)^2)^(-(2/3):ℝ) := by
  have h := Real.summable_abs_int_rpow (b := 4/3) (by norm_num)
  refine h.of_norm_bounded_eventually ?_
  have hf : {m : ℤ | m ≠ 0} ∈ (cofinite : Filter ℤ) := by
    rw [mem_cofinite]
    simp
  filter_upwards [hf] with m hm
  have hm0 : 0 < |(m:ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [norm_of_nonneg (rpow_nonneg (by positivity) _)]
  have e : |(m:ℝ)|^(-(4/3):ℝ) = (|(m:ℝ)|^2)^(-(2/3):ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hm0.le]
    norm_num
  rw [e, sq_abs]
  have : 0 < (m:ℝ)^2 := by rw [← sq_abs]; positivity
  exact rpow_le_rpow_of_nonpos this (by linarith) (by norm_num)

/-- The inverse fourth powers of the distances in the unit crystal are summable. -/
theorem summable_nn (q : Cr) : Summable fun i : Ix ↦ (nn q i)⁻¹^2 := by
  have h1 := summable_one_add_sq
  have h0 : 0 ≤ fun m : ℤ ↦ (1+(m:ℝ)^2)^(-(2/3):ℝ) := fun m ↦ rpow_nonneg (by positivity) _
  have h2 := h1.mul_of_nonneg h1 h0 h0
  have h3 := h1.mul_of_nonneg h2 h0 (fun x ↦ mul_nonneg (h0 x.1) (h0 x.2))
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (h3.mul_left 81)
  obtain ⟨m, n, j⟩ := i
  by_cases hi : ((m, n, j) : Ix) = 0
  · rw [hi, nn_zero]
    simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg (by positivity) _)
      (mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg (by positivity) _)))
  · have g1 := nn_lower q (m, n, j)
    have g2 := one_le_nn (q := q) hi
    simp only at g1 ⊢
    set S := (m:ℝ)^2+(n:ℝ)^2+(j:ℝ)^2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hS1 : 1 ≤ S := by
      have : (0:ℤ) < m^2+n^2+j^2 := by
        by_contra hc
        have a1 : m^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
        have a2 : n^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
        have a3 : j^2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
        rw [sq_eq_zero_iff] at a1 a2 a3
        exact hi (by rw [a1, a2, a3]; rfl)
      rw [hS]
      exact_mod_cast this
    have g3 : 1/9*(1+S) ≤ nn q (m, n, j) := by linarith
    have g4 : (nn q (m, n, j))⁻¹^2 ≤ 81*((1+S)^2)⁻¹ := by
      have : (nn q (m, n, j))⁻¹ ≤ (1/9*(1+S))⁻¹ := inv_anti₀ (by positivity) g3
      calc (nn q (m, n, j))⁻¹^2 ≤ (1/9*(1+S))⁻¹^2 := by gcongr
        _ = _ := by field_simp; norm_num
    refine g4.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have g5 : ((1+S)^2)⁻¹ = ((1+S)^3)^(-(2/3):ℝ) := by
      rw [← rpow_natCast (1+S) 3, ← rpow_mul (by positivity), ← rpow_natCast (1+S) 2,
        ← rpow_neg (by positivity)]
      norm_num
    have g6 : (1+(m:ℝ)^2)*((1+(n:ℝ)^2)*(1+(j:ℝ)^2)) ≤ (1+S)^3 := by
      have b1 : 1+(m:ℝ)^2 ≤ 1+S := by rw [hS]; nlinarith [sq_nonneg (n:ℝ), sq_nonneg (j:ℝ)]
      have b2 : 1+(n:ℝ)^2 ≤ 1+S := by rw [hS]; nlinarith [sq_nonneg (m:ℝ), sq_nonneg (j:ℝ)]
      have b3 : 1+(j:ℝ)^2 ≤ 1+S := by rw [hS]; nlinarith [sq_nonneg (n:ℝ), sq_nonneg (m:ℝ)]
      calc _ ≤ (1+S)*((1+S)*(1+S)) := by gcongr
        _ = _ := by ring
    rw [g5]
    refine (rpow_le_rpow_of_nonpos (by positivity) g6 (by norm_num)).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity)]

end Crystal.Branch
