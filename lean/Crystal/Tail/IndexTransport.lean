-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.ContactOrbits

/-! Exchange of roots and labels: for an invariant function of two labels, the sum over the second
label with the first one fixed equals the sum over the first label with the second one fixed. The
coefficients of one root are thus summed by the total coefficients of the contacts of `0`. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {m : ℕ} {K : ℝ} {a : Ix → Ix → Ix → ℝ} {k l k' l' x : Ix}

/-! ### Graph balls -/

/-- Graph balls are symmetric. -/
theorem mem_B_comm : k ∈ B q x m ↔ x ∈ B q k m := by
  have key : ∀ n (x k : Ix), k ∈ B q x n → x ∈ B q k n := by
    intro n
    induction n with
    | zero => intro x k h; rw [mem_B_zero] at h ⊢; exact h.symm
    | succ n ih =>
      intro x k h
      obtain ⟨j, hj, hk⟩ := mem_B_succ.mp h
      have h1 : j ∈ B q k 1 := mem_B_one.mpr (mem_star_comm.mp hk)
      have h2 := B_subset h1 n (ih x j hj)
      rwa [add_comm] at h2
  exact ⟨key m x k, key m k x⟩

/-! ### The exchange -/

/-- The label that is mapped to `0` when `k` is mapped to `0` from `0`. -/
def antipode (q : Cr) (k : Ix) : Ix := toZero q k 0

theorem antipode_antipode (q : Cr) (k : Ix) : antipode q (antipode q k) = k := by
  unfold antipode toZero
  by_cases h : q = .H ∧ Odd k.2.2
  · have h' : q = .H ∧ Odd (-k.2.2) := ⟨h.1, h.2.neg⟩
    simp [h, h']
  · have h' : ¬ (q = .H ∧ Odd (-k.2.2)) := by rwa [odd_neg]
    simp [h]

theorem antipode_mem_B (h : k ∈ B q 0 m) : antipode q k ∈ B q 0 m := by
  have h1 := (mem_B_sym (Tr_subset q (toZero_mem q k)) (n := m)).mpr (mem_B_comm.mp h)
  rwa [toZero_self] at h1

/-- For a function of two labels that is invariant under `Tr q`, the sums over a graph ball of `0`
with the first and with the second label at `0` agree. -/
theorem index_transport {M : Type*} [AddCommMonoid M] {u : Ix → Ix → M}
    (hu : ∀ π ∈ Tr q, ∀ x k, u (π x) (π k) = u x k) :
    ∑ k ∈ B q 0 m, u 0 k = ∑ x ∈ B q 0 m, u x 0 := by
  refine Finset.sum_nbij' (antipode q) (antipode q) (fun k hk => antipode_mem_B hk)
    (fun k hk => antipode_mem_B hk) (fun k _ => antipode_antipode q k)
    (fun k _ => antipode_antipode q k) fun k _ => ?_
  rw [← hu _ (toZero_mem q k) 0 k, toZero_self, antipode]

/-! ### Total coefficients -/

theorem Coef.eq_zero (ha : Coef q m K a) (h : ¬ (k ∈ B q x m ∧ l ∈ B q x m)) : a x k l = 0 :=
  ha.supp x k l fun h' => h (mem_EP.mp h').1

/-- The total coefficient may be summed over any finite set of roots that contains a graph ball
of one end. -/
theorem Coef.alph_eq_sum (ha : Coef q m K a) {T : Finset Ix} (hT : B q k m ⊆ T) :
    alph q m a k l = ∑ x ∈ T, a x k l :=
  Finset.sum_subset hT fun _ _ hx => ha.eq_zero fun h => hx (mem_B_comm.mp h.1)

/-- Total coefficients are symmetric. -/
theorem Coef.alph_comm (ha : Coef q m K a) (k l : Ix) : alph q m a k l = alph q m a l k := by
  rw [ha.alph_eq_sum (T := B q k m ∪ B q l m) Finset.subset_union_left,
    ha.alph_eq_sum (T := B q k m ∪ B q l m) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun x _ => ha.symm x k l

/-- Total coefficients are invariant under the space group. -/
theorem Coef.alph_sym (ha : Coef q m K a) {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) (k l : Ix) :
    alph q m a (π k) (π l) = alph q m a k l :=
  (Finset.sum_equiv π (fun _ => (mem_B_sym hπ).symm) fun x _ => (ha.equi π hπ x k l).symm).symm

/-- Total coefficients vanish except on contacts. -/
theorem Coef.alph_eq_zero (ha : Coef q m K a) (h : dsq3 q k l ≠ 3) : alph q m a k l = 0 :=
  Finset.sum_eq_zero fun x _ => ha.supp x k l fun h' => h (mem_EP.mp h').2

/-- The total coefficient is the same for all contacts of the cubic crystal, and for all contacts
of one class of the hexagonal crystal. -/
theorem Coef.alph_const (ha : Coef q m K a) (h : dsq3 q k l = 3) (h' : dsq3 q k' l' = 3)
    (hc : q = .H → (k.2.2 = l.2.2 ↔ k'.2.2 = l'.2.2)) :
    alph q m a k l = alph q m a k' l' :=
  orbit_const ha.alph_comm (fun _ hπ => ha.alph_sym hπ) h h' hc

/-! ### Sums over one root -/

/-- The contacts of a label. -/
def nbrs (q : Cr) (k : Ix) : Finset Ix := (star q k).filter (dsq3 q k · = 3)

theorem mem_nbrs : l ∈ nbrs q k ↔ dsq3 q k l = 3 := by
  simp only [nbrs, Finset.mem_filter, mem_star, and_iff_right_iff_imp]
  exact fun h => h.le

/-- The coefficients of the root `0`, weighted by an invariant function of the contacts, add up to
the total coefficients of the twelve contacts of `0` with the same weights. -/
theorem Coef.sum_root (ha : Coef q m K a) {w : Ix → Ix → ℝ}
    (hw : ∀ π ∈ Tr q, ∀ k l, w (π k) (π l) = w k l) :
    ∑ e ∈ EP q 0 m, a 0 e.1 e.2 * w e.1 e.2 = ∑ l ∈ nbrs q 0, alph q m a 0 l * w 0 l := by
  have h1 : ∑ e ∈ EP q 0 m, a 0 e.1 e.2 * w e.1 e.2
      = ∑ k ∈ B q 0 m, ∑ l ∈ nbrs q k, a 0 k l * w k l := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun e _ _ => (⟨e.1, e.2⟩ : (_ : Ix) × Ix)) ?_ ?_ ?_ ?_
    · intro e he _
      obtain ⟨⟨h2, -⟩, h3⟩ := mem_EP.mp he
      exact Finset.mem_sigma.mpr ⟨h2, mem_nbrs.mpr h3⟩
    · intro e _ _ e' _ _ h
      simpa [Prod.ext_iff] using h
    · rintro ⟨k, l⟩ _ h
      refine ⟨(k, l), ?_, h, rfl⟩
      by_contra h2
      exact h (by simp only [ha.supp 0 k l h2, zero_mul])
    · intro e _ _; rfl
  have h2 : ∀ π ∈ Tr q, ∀ x k, ∑ l ∈ nbrs q (π k), a (π x) (π k) l * w (π k) l
      = ∑ l ∈ nbrs q k, a x k l * w k l := by
    intro π hπ x k
    have hs := Tr_subset q hπ
    refine (Finset.sum_equiv π (fun l => ?_) fun l _ => ?_).symm
    · rw [mem_nbrs, mem_nbrs, dsq3_sym hs]
    · rw [ha.equi π hs, hw π hπ]
  rw [h1, index_transport (u := fun x k => ∑ l ∈ nbrs q k, a x k l * w k l) h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [alph, Finset.sum_mul]

theorem nbrs_zero (q : Cr) : nbrs q 0 = nearBox.filter (dsq3 q 0 · = 3) := by
  ext l
  rw [mem_nbrs, Finset.mem_filter]
  exact ⟨fun h => ⟨mem_nearBox_of_contact h, h⟩, fun h => h.2⟩

theorem card_nbrs_cubic : (nbrs .F 0).card = 12 := by rw [nbrs_zero]; decide +kernel
theorem card_nbrs_layer : ((nbrs .H 0).filter fun l => (0:ℤ) = l.2.2).card = 6 := by
  rw [nbrs_zero]; decide +kernel
theorem card_nbrs_slope : ((nbrs .H 0).filter fun l => ¬ (0:ℤ) = l.2.2).card = 6 := by
  rw [nbrs_zero]; decide +kernel

/-- In the cubic crystal the coefficients of one root add up to twelve times the total coefficient
of a contact. -/
theorem Coef.sum_cubic (ha : Coef .F m K a) (h : dsq3 .F k l = 3) :
    ∑ e ∈ EP .F 0 m, a 0 e.1 e.2 = 12 * alph .F m a k l := by
  have h1 := ha.sum_root (w := fun _ _ => 1) fun _ _ _ _ => rfl
  simp only [mul_one] at h1
  rw [h1, Finset.sum_congr rfl fun l' hl' =>
    ha.alph_const (mem_nbrs.mp hl') h fun hq => by simp at hq]
  rw [Finset.sum_const, card_nbrs_cubic, nsmul_eq_mul]
  norm_num

/-- In the hexagonal crystal, with the weight `ζ.1` for the contacts inside the layers and `ζ.2`
for those between them, the coefficients of one root add up to six times the weighted total
coefficients of one contact of each class. -/
theorem Coef.sum_hex (ha : Coef .H m K a) (ζ : ℝ × ℝ) (h : dsq3 .H k l = 3)
    (hl : k.2.2 = l.2.2) (h' : dsq3 .H k' l' = 3) (hl' : k'.2.2 ≠ l'.2.2) :
    ∑ e ∈ EP .H 0 m, a 0 e.1 e.2 * (if e.1.2.2 = e.2.2.2 then ζ.1 else ζ.2)
      = 6 * alph .H m a k l * ζ.1 + 6 * alph .H m a k' l' * ζ.2 := by
  rw [ha.sum_root (w := fun k l => if k.2.2 = l.2.2 then ζ.1 else ζ.2)
    fun π hπ k l => by simp only [Tr_layer hπ]]
  refine (Finset.sum_filter_add_sum_filter_not (nbrs .H 0) (fun l => (0:ℤ) = l.2.2)
    (fun l₁ => alph .H m a 0 l₁ * (if (0 : Ix).2.2 = l₁.2.2 then ζ.1 else ζ.2))).symm.trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_congr rfl (g := fun _ => alph .H m a k l * ζ.1) fun l₁ h₁ => ?_]
    · rw [Finset.sum_const, card_nbrs_layer, nsmul_eq_mul]; push_cast; ring
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h₁
      have h4 : ((0 : Ix).2.2 = l₁.2.2) := h3
      rw [ha.alph_const (mem_nbrs.mp h2) h fun _ => iff_of_true h4 hl]
      simp only [h4, ite_true]
  · rw [Finset.sum_congr rfl (g := fun _ => alph .H m a k' l' * ζ.2) fun l₁ h₁ => ?_]
    · rw [Finset.sum_const, card_nbrs_slope, nsmul_eq_mul]; push_cast; ring
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h₁
      have h4 : ¬ ((0 : Ix).2.2 = l₁.2.2) := h3
      rw [ha.alph_const (mem_nbrs.mp h2) h' fun _ => iff_of_false h4 hl']
      simp only [h4, ite_false]

end Crystal.Tail
