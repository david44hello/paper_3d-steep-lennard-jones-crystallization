-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Symmetry

/-! Coefficients that express the first variation of a long distance through those of the contacts,
chosen symmetrically under the space group. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {r N : ℕ} {K : ℝ} {x y : Ix} {b b' : Ix → Ix → ℝ}

/-- The array `b` is supported on the contacts of the ball of radius `r` around `x`, represents the
first variation of the distance from `x` to `y`, and has absolute sum at most `K`. -/
structure Feas (q : Cr) (z : ℝ × ℝ) (r : ℕ) (K : ℝ) (x y : Ix) (b : Ix → Ix → ℝ) : Prop where
  supp : ∀ k l, (k, l) ∉ EP q x r → b k l = 0
  rep : ∀ u : Ix → E3, Lin q z u x y = ∑ e ∈ EP q x r, b e.1 e.2 * Lin q z u e.1 e.2
  l1 : ∑ e ∈ EP q x r, |b e.1 e.2| ≤ K

/-- The sum of the squares of the coefficients. -/
def energy (q : Cr) (r : ℕ) (x : Ix) (b : Ix → Ix → ℝ) : ℝ := ∑ e ∈ EP q x r, b e.1 e.2 ^ 2

/-- A feasible array of least energy. -/
def LeastFeas (q : Cr) (z : ℝ × ℝ) (r : ℕ) (K : ℝ) (x y : Ix) (b : Ix → Ix → ℝ) : Prop :=
  Feas q z r K x y b ∧ ∀ b', Feas q z r K x y b' → energy q r x b ≤ energy q r x b'

/-- The coefficients of a feasible array are bounded. -/
theorem Feas.abs_le (h : Feas q z r K x y b) (k l : Ix) : |b k l| ≤ K := by
  by_cases hkl : (k, l) ∈ EP q x r
  · exact (Finset.single_le_sum (f := fun e : Ix × Ix => |b e.1 e.2|)
      (fun _ _ => abs_nonneg _) hkl).trans h.l1
  · rw [h.supp k l hkl, abs_zero]
    exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h.l1

/-- The feasible arrays form a compact set for the topology of pointwise convergence. -/
theorem isCompact_feas (q : Cr) (z : ℝ × ℝ) (r : ℕ) (K : ℝ) (x y : Ix) :
    IsCompact {b | Feas q z r K x y b} := by
  have hbox : IsCompact (univ.pi fun _ : Ix => univ.pi fun _ : Ix => Icc (-K) K) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun b hb k _ l _ => abs_le.mp (Feas.abs_le hb k l)
  have e : {b | Feas q z r K x y b}
      = (⋂ k, ⋂ l, ⋂ _ : (k, l) ∉ EP q x r, {b : Ix → Ix → ℝ | b k l = 0})
        ∩ (⋂ u : Ix → E3, {b | Lin q z u x y = ∑ e ∈ EP q x r, b e.1 e.2 * Lin q z u e.1 e.2})
        ∩ {b | ∑ e ∈ EP q x r, |b e.1 e.2| ≤ K} := by
    ext b
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.supp, h.rep⟩, h.l1⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine ((isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun u => ?_)).inter ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const

/-- If there is a feasible array, there is one of least energy. -/
theorem exists_leastFeas (h : ∃ b, Feas q z r K x y b) : ∃ b, LeastFeas q z r K x y b := by
  obtain ⟨b, hb, hmin⟩ := (isCompact_feas q z r K x y).exists_isMinOn h
    (f := energy q r x) (by unfold energy; fun_prop)
  exact ⟨b, hb, fun b' hb' => hmin hb'⟩

/-- The mean of two feasible arrays is feasible. -/
theorem Feas.mean (h : Feas q z r K x y b) (h' : Feas q z r K x y b') :
    Feas q z r K x y fun k l => (b k l + b' k l) / 2 := by
  refine ⟨fun k l hkl => by rw [h.supp k l hkl, h'.supp k l hkl]; norm_num, fun u => ?_, ?_⟩
  · have e : ∀ e : Ix × Ix, (b e.1 e.2 + b' e.1 e.2) / 2 * Lin q z u e.1 e.2
        = (b e.1 e.2 * Lin q z u e.1 e.2 + b' e.1 e.2 * Lin q z u e.1 e.2) / 2 := fun e => by ring
    simp only [e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← h.rep, ← h'.rep]
    ring
  · have e : ∀ e ∈ EP q x r, |(b e.1 e.2 + b' e.1 e.2) / 2|
        ≤ (|b e.1 e.2| + |b' e.1 e.2|) / 2 := fun e _ => by
      rw [abs_div, abs_two]
      linarith [abs_add_le (b e.1 e.2) (b' e.1 e.2)]
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [h.l1, h'.l1]

/-- The feasible array of least energy is unique. -/
theorem LeastFeas.unique (h : LeastFeas q z r K x y b) (h' : LeastFeas q z r K x y b') : b = b' := by
  have h1 := h.2 _ h'.1
  have h2 := h'.2 _ h.1
  have h3 := h.2 _ (h.1.mean h'.1)
  have e : energy q r x (fun k l => (b k l + b' k l) / 2)
      = energy q r x b / 2 + energy q r x b' / 2
        - (∑ e ∈ EP q x r, (b e.1 e.2 - b' e.1 e.2) ^ 2) / 4 := by
    simp only [energy, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ e ∈ EP q x r, (b e.1 e.2 - b' e.1 e.2) ^ 2 ≤ 0 := by linarith
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    (le_antisymm h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  funext k l
  by_cases hkl : (k, l) ∈ EP q x r
  · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h5 _ hkl))
  · rw [h.1.supp k l hkl, h'.1.supp k l hkl]

/-! ### Symmetries of the feasible arrays -/

/-- Sums over ordered contacts may be computed with the two labels exchanged. -/
theorem sum_swap (q : Cr) (x : Ix) (r : ℕ) (f : Ix → Ix → ℝ) :
    ∑ e ∈ EP q x r, f e.2 e.1 = ∑ e ∈ EP q x r, f e.1 e.2 :=
  Finset.sum_equiv (Equiv.prodComm Ix Ix) (fun _ => swap_mem_EP.symm) fun _ _ => rfl

/-- Sums over ordered contacts are carried along by the space group. -/
theorem sum_sym {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) (x : Ix) (r : ℕ) (f : Ix → Ix → ℝ) :
    ∑ e ∈ EP q x r, f (π e.1) (π e.2) = ∑ e ∈ EP q (π x) r, f e.1 e.2 :=
  Finset.sum_equiv (Equiv.prodCongr π π) (fun _ => (mem_EP_sym hπ).symm) fun _ _ => rfl

theorem Feas.swap (h : Feas q z r K x y b) : Feas q z r K x y fun k l => b l k := by
  refine ⟨fun k l hkl => h.supp l k (mt swap_mem_EP.mp hkl), fun u => ?_, ?_⟩
  · rw [h.rep u]
    refine (sum_swap q x r fun k l => b k l * Lin q z u k l).symm.trans ?_
    exact Finset.sum_congr rfl fun e _ => by rw [Lin_comm q z u e.2 e.1]
  · exact (sum_swap q x r fun k l => |b k l|).trans_le h.l1

theorem LeastFeas.swap (h : LeastFeas q z r K x y b) : LeastFeas q z r K x y fun k l => b l k :=
  ⟨h.1.swap, fun b' hb' => (sum_swap q x r fun k l => b k l ^ 2).trans_le (h.2 b' hb')⟩

/-- A feasible array for the images of two labels gives one for the labels. -/
theorem Feas.pull (hz : Adz q (1 / 1000) z) {π : Equiv.Perm Ix} (hπ : π ∈ Sym q)
    (h : Feas q z r K (π x) (π y) b) : Feas q z r K x y fun k l => b (π k) (π l) := by
  refine ⟨fun k l hkl => h.supp _ _ (mt (mem_EP_sym hπ).mp hkl), fun u => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Lin_transport hz hπ u
    rw [← hv x y, h.rep v, ← sum_sym hπ x r fun k l => b k l * Lin q z v k l]
    exact Finset.sum_congr rfl fun e _ => by rw [hv]
  · exact (sum_sym hπ x r fun k l => |b k l|).trans_le h.l1

theorem LeastFeas.pull (hz : Adz q (1 / 1000) z) {π : Equiv.Perm Ix} (hπ : π ∈ Sym q)
    (h : LeastFeas q z r K (π x) (π y) b) : LeastFeas q z r K x y fun k l => b (π k) (π l) := by
  refine ⟨h.1.pull hz hπ, fun b' hb' => ?_⟩
  have hi : ∀ k, π⁻¹ (π k) = k := π.symm_apply_apply
  have hb1 : Feas q z r K (π⁻¹ (π x)) (π⁻¹ (π y)) b' := by rwa [hi, hi]
  have h1 := h.2 _ (hb1.pull hz (inv_mem hπ))
  have h2 := sum_sym (inv_mem hπ) (π x) r fun k l => b' k l ^ 2
  rw [hi] at h2
  exact (sum_sym hπ x r fun k l => b k l ^ 2).trans_le (h1.trans h2.le)

/-- If the first variation of every distance inside a graph ball has a feasible array, the arrays
can be chosen symmetric in the two labels of a contact and invariant under the space group. -/
theorem coefficients (hz : Adz q (1 / 1000) z)
    (h : ∀ x y, y ≠ x → y ∈ B q x N → ∃ b, Feas q z r K x y b) :
    ∃ β : Ix → Ix → Ix → Ix → ℝ,
      (∀ x y, y ≠ x → y ∈ B q x N → Feas q z r K x y (β x y)) ∧
      (∀ x y, ¬(y ≠ x ∧ y ∈ B q x N) → β x y = 0) ∧
      (∀ x y k l, β x y k l = β x y l k) ∧
      ∀ π ∈ Sym q, ∀ x y k l, β (π x) (π y) (π k) (π l) = β x y k l := by
  have hex : ∀ x y, ∃ b, (y ≠ x ∧ y ∈ B q x N → LeastFeas q z r K x y b) ∧
      (¬(y ≠ x ∧ y ∈ B q x N) → b = 0) := fun x y => by
    by_cases hxy : y ≠ x ∧ y ∈ B q x N
    · obtain ⟨b, hb⟩ := exists_leastFeas (h x y hxy.1 hxy.2)
      exact ⟨b, fun _ => hb, fun hn => absurd hxy hn⟩
    · exact ⟨0, fun hn => absurd hn hxy, fun _ => rfl⟩
  choose β h1 h2 using hex
  refine ⟨β, fun x y hne hy => (h1 x y ⟨hne, hy⟩).1, h2, fun x y k l => ?_,
    fun π hπ x y k l => ?_⟩
  · by_cases hxy : y ≠ x ∧ y ∈ B q x N
    · exact congrFun (congrFun ((h1 x y hxy).unique (h1 x y hxy).swap) k) l
    · rw [h2 x y hxy]; rfl
  · have hiff : (π y ≠ π x ∧ π y ∈ B q (π x) N) ↔ (y ≠ x ∧ y ∈ B q x N) := by
      rw [mem_B_sym hπ, π.injective.ne_iff]
    by_cases hxy : y ≠ x ∧ y ∈ B q x N
    · exact congrFun (congrFun
        (((h1 _ _ (hiff.mpr hxy)).pull hz hπ).unique (h1 x y hxy)) k) l
    · rw [h2 x y hxy, h2 _ _ (mt hiff.mp hxy)]; rfl

end Crystal.Paths
