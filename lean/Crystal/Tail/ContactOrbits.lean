-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Symmetry
public import Crystal.Tail.Defs
public import Crystal.Cells.InnerProducts

/-! The space group acts transitively on the contacts of the cubic crystal, and on each of the two
classes of contacts of the hexagonal crystal. -/

@[expose] public section
noncomputable section
open Set
open scoped InnerProductSpace
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {k l k' l' : Ix}

/-! ### A criterion for the space group -/

/-- The labels span space for all admissible spacings. -/
theorem pt_span (q : Cr) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1 ^ 2 < 3 * z.2 ^ 2) :
    Submodule.span ℝ (range fun i => pt q z i - pt q z 0) = ⊤ := by
  have hh : 0 < hcpH z := Real.sqrt_pos.mpr (by linarith)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq
  rw [eq_top_iff, ← hb, Submodule.span_le]
  have ho : off q 1 = 1 := by cases q <;> simp [off]
  have ho0 : off q 0 = 0 := by cases q <;> simp [off]
  set S := Submodule.span ℝ (range fun i => pt q z i - pt q z 0)
  have hm : ∀ i, pt q z i - pt q z 0 ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  have e0 : (EuclideanSpace.single 0 1 : E3) ∈ S := by
    have h : (EuclideanSpace.single 0 1 : E3) = z.1⁻¹ • (pt q z (1, 0, 0) - pt q z 0) := by
      ext j
      fin_cases j <;> simp [pt, ho0, h1.ne']
    rw [h]; exact S.smul_mem _ (hm _)
  have e1 : (EuclideanSpace.single 1 1 : E3) ∈ S := by
    have h : (EuclideanSpace.single 1 1 : E3) = (z.1*(√3/2))⁻¹ • ((pt q z (0, 1, 0) - pt q z 0)
        - (z.1/2) • (EuclideanSpace.single 0 1 : E3)) := by
      ext j
      fin_cases j <;> simp [pt, ho0]
      · right; ring
      · field_simp
    rw [h]; exact S.smul_mem _ (S.sub_mem (hm _) (S.smul_mem _ e0))
  have e2 : (EuclideanSpace.single 2 1 : E3) ∈ S := by
    have h : (EuclideanSpace.single 2 1 : E3) = (hcpH z)⁻¹ • ((pt q z (0, 0, 1) - pt q z 0)
        - (z.1/2) • (EuclideanSpace.single 0 1 : E3)
        - (z.1*(√3/6)) • (EuclideanSpace.single 1 1 : E3)) := by
      ext j
      fin_cases j <;> simp [pt, ho0, ho, hh.ne']
      · ring
    rw [h]
    exact S.smul_mem _ (S.sub_mem (S.sub_mem (hm _) (S.smul_mem _ e0)) (S.smul_mem _ e1))
  rintro _ ⟨j, rfl⟩
  have : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j = (EuclideanSpace.single j 1 : E3) := by
    simp
  rw [this]
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- A permutation of the labels that preserves the integer form belongs to the space group. In the
hexagonal crystal it must also preserve the number of layers between two labels. -/
theorem mem_Sym_of_dsq3 {π : Equiv.Perm Ix} (h : ∀ i k, dsq3 q (π i) (π k) = dsq3 q i k)
    (hj : q = .H → ∀ i k, ((π k).2.2 - (π i).2.2) ^ 2 = (k.2.2 - i.2.2) ^ 2) : π ∈ Sym q := by
  intro z h1 h2 h3
  have hd : ∀ i k, dist (pt q z (π i)) (pt q z (π k)) = dist (pt q z i) (pt q z k) := fun i k => by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_pt_of_le h2.le, dist_sq_pt_of_le h2.le, h]
    cases q with
    | F => rw [h3 rfl]; ring
    | H =>
      have h4 : (((π k).2.2 : ℝ) - (π i).2.2) ^ 2 = ((k.2.2 : ℝ) - i.2.2) ^ 2 := by
        exact_mod_cast hj rfl i k
      rw [h4]
  -- equal inner products of the differences give an isometry
  have key : ∀ p : Ix → E3, ∀ i j, ⟪p i - p 0, p j - p 0⟫_ℝ
      = (dist (p i) (p 0) ^ 2 + dist (p j) (p 0) ^ 2 - dist (p i) (p j) ^ 2) / 2 := by
    intro p i j
    have h1 := norm_sub_sq_real (p i - p 0) (p j - p 0)
    rw [sub_sub_sub_cancel_right] at h1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1]
    ring
  obtain ⟨ρ, hρ⟩ := Cells.gram_isometry (fun i => pt q z i - pt q z 0)
    (fun i => pt q z (π i) - pt q z (π 0))
    (fun i j => by
      rw [key (pt q z), key (fun i => pt q z (π i)), hd, hd, hd]) (pt_span q h1 h2)
  refine ⟨((IsometryEquiv.subRight (pt q z 0)).trans ρ.toIsometryEquiv).trans
    (IsometryEquiv.addRight (pt q z (π 0))), fun i => ?_⟩
  change ρ (pt q z i - pt q z 0) + pt q z (π 0) = pt q z (π i)
  rw [hρ i]
  abel

/-! ### Elements of the space group -/

/-- The translation of the labels by a vector. -/
def shift (s : Ix) : Equiv.Perm Ix := Equiv.addLeft s

@[simp] theorem shift_apply (s i : Ix) : shift s i = s + i := rfl

/-- The half turn combined with a translation by `c` layers. -/
def flipBy (a b c : ℤ) : Equiv.Perm Ix where
  toFun i := (a - i.1, b - i.2.1, i.2.2 + c)
  invFun i := (a - i.1, b - i.2.1, i.2.2 - c)
  left_inv i := by simp
  right_inv i := by simp

@[simp] theorem flipBy_apply (a b c : ℤ) (i : Ix) :
    flipBy a b c i = (a - i.1, b - i.2.1, i.2.2 + c) := rfl

/-- The reflection that exchanges the two planar generators. -/
def mirA : Equiv.Perm Ix where
  toFun i := (i.2.1, i.1, i.2.2)
  invFun i := (i.2.1, i.1, i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reflection along the first planar generator. -/
def mirB (q : Cr) : Equiv.Perm Ix where
  toFun i := (-i.1 - i.2.1 - off q i.2.2, i.2.1, i.2.2)
  invFun i := (-i.1 - i.2.1 - off q i.2.2, i.2.1, i.2.2)
  left_inv i := by ext <;> simp; ring
  right_inv i := by ext <;> simp; ring

/-- The reflection in a layer. -/
def mirC : Equiv.Perm Ix where
  toFun i := (i.1, i.2.1, -i.2.2)
  invFun i := (i.1, i.2.1, -i.2.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The exchange of the second and the third generator. -/
def mirD : Equiv.Perm Ix where
  toFun i := (i.1, i.2.2, i.2.1)
  invFun i := (i.1, i.2.2, i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The translations by an even number of layers, and all translations of the cubic crystal,
belong to the space group. -/
theorem shift_mem {s : Ix} (hs : q = .H → Even s.2.2) : shift s ∈ Sym q := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun _ i k => ?_
  · cases q with
    | F => simp only [shift_apply, dsq3, off, Prod.fst_add, Prod.snd_add]; ring
    | H => exact dsq3_shift _ (hs rfl) i k
  · simp only [shift_apply, Prod.snd_add]; ring

theorem off_add_odd {c : ℤ} (hc : Odd c) (j : ℤ) : off .H (j + c) = 1 - off .H j := by
  have hc' : ¬ Even c := Int.not_even_iff_odd.mpr hc
  simp only [off, Int.even_add, hc', iff_false]
  split_ifs <;> simp_all

theorem flipBy_mem (a b : ℤ) {c : ℤ} (hc : Odd c) : flipBy a b c ∈ Sym .H := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun _ i k => ?_
  · simp only [flipBy_apply, dsq3, off_add_odd hc]; ring
  · simp only [flipBy_apply]; ring

theorem mirA_mem (q : Cr) : mirA ∈ Sym q := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun _ i k => ?_
  · simp only [mirA, Equiv.coe_fn_mk, dsq3]; ring
  · simp only [mirA, Equiv.coe_fn_mk]

theorem mirB_mem (q : Cr) : mirB q ∈ Sym q := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun _ i k => ?_
  · simp only [mirB, Equiv.coe_fn_mk, dsq3]; ring
  · simp only [mirB, Equiv.coe_fn_mk]

theorem mirC_mem : mirC ∈ Sym .H := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun _ i k => ?_
  · simp only [mirC, Equiv.coe_fn_mk, dsq3, off, even_neg]; ring
  · simp only [mirC, Equiv.coe_fn_mk]; ring

theorem mirD_mem : mirD ∈ Sym .F := by
  refine mem_Sym_of_dsq3 (fun i k => ?_) fun h => by simp at h
  simp only [mirD, Equiv.coe_fn_mk, dsq3, off]; ring

/-! ### Transitivity -/

/-- The translations of the crystal, and the half turns that exchange the two kinds of layers of
the hexagonal crystal. They act transitively on the labels. -/
def Tr (q : Cr) : Set (Equiv.Perm Ix) :=
  {π | (∃ s : Ix, (q = .H → Even s.2.2) ∧ π = shift s) ∨
    q = .H ∧ ∃ a b c : ℤ, Odd c ∧ π = flipBy a b c}

theorem Tr_subset (q : Cr) : Tr q ⊆ Sym q := by
  rintro _ (⟨s, hs, rfl⟩ | ⟨rfl, a, b, c, hc, rfl⟩)
  · exact shift_mem hs
  · exact flipBy_mem a b hc

/-- The elements of `Tr q` preserve the relation of being in one layer. -/
theorem Tr_layer {π : Equiv.Perm Ix} (hπ : π ∈ Tr q) (k l : Ix) :
    (π k).2.2 = (π l).2.2 ↔ k.2.2 = l.2.2 := by
  rcases hπ with ⟨s, hs, rfl⟩ | ⟨rfl, a, b, c, hc, rfl⟩ <;> simp

open scoped Classical in
/-- An element of `Tr q` that carries a given label to `0`. -/
def toZero (q : Cr) (k : Ix) : Equiv.Perm Ix :=
  if q = .H ∧ Odd k.2.2 then flipBy k.1 k.2.1 (-k.2.2) else shift (-k)

theorem toZero_mem (q : Cr) (k : Ix) : toZero q k ∈ Tr q := by
  unfold toZero
  split_ifs with h
  · exact .inr ⟨h.1, _, _, _, h.2.neg, rfl⟩
  · refine .inl ⟨-k, fun hq => ?_, rfl⟩
    have := Int.not_odd_iff_even.mp fun hk => h ⟨hq, hk⟩
    simpa using this

@[simp] theorem toZero_self (q : Cr) (k : Ix) : toZero q k k = 0 := by
  unfold toZero
  split_ifs <;> simp [Prod.ext_iff]

/-- The two contacts `(0, v)` and `(0, w)` are exchanged by the space group, up to order. -/
def Eqv (q : Cr) (v w : Ix) : Prop :=
  ∃ π ∈ Sym q, (π 0 = 0 ∧ π v = w) ∨ (π 0 = w ∧ π v = 0)

theorem Eqv.refl (q : Cr) (v : Ix) : Eqv q v v := ⟨1, one_mem _, .inl ⟨rfl, rfl⟩⟩

theorem Eqv.step {v w : Ix} {ρ : Equiv.Perm Ix} (hρ : ρ ∈ Sym q) (h0 : ρ 0 = 0)
    (h : Eqv q (ρ v) w) : Eqv q v w := by
  obtain ⟨π, hπ, h⟩ := h
  refine ⟨π * ρ, mul_mem hπ hρ, ?_⟩
  simpa only [Equiv.Perm.mul_apply, h0] using h

/-- In the cubic crystal a contact is equivalent to the opposite one. -/
theorem Eqv.neg {v w : Ix} (h : Eqv .F (-v) w) : Eqv .F v w := by
  obtain ⟨π, hπ, h⟩ := h
  refine ⟨π * shift (-v), mul_mem hπ (shift_mem fun h => by simp at h), ?_⟩
  simp only [Equiv.Perm.mul_apply, shift_apply, add_zero, neg_add_cancel]
  tauto

theorem mirA_step {v w : Ix} (h : Eqv q (v.2.1, v.1, v.2.2) w) : Eqv q v w :=
  Eqv.step (mirA_mem q) rfl h

theorem mirB_step {v w : Ix} (h : Eqv q (-v.1 - v.2.1 - off q v.2.2, v.2.1, v.2.2) w) :
    Eqv q v w :=
  Eqv.step (mirB_mem q) (by cases q <;> simp [mirB, off, Prod.ext_iff]) h

theorem mirC_step {v w : Ix} (h : Eqv .H (v.1, v.2.1, -v.2.2) w) : Eqv .H v w :=
  Eqv.step mirC_mem rfl h

theorem mirD_step {v w : Ix} (h : Eqv .F (v.1, v.2.2, v.2.1) w) : Eqv .F v w :=
  Eqv.step mirD_mem rfl h

theorem mem_nearBox_of_contact (h : dsq3 q 0 l = 3) : l ∈ nearBox := by
  have h1 := sub_mem_nearBox (h.le.trans (by norm_num) : dsq3 q 0 l ≤ 6)
  rwa [sub_zero] at h1

theorem contact_list_cubic : ∀ l ∈ nearBox, dsq3 .F 0 l = 3 →
    (l = (1, 0, 0) ∨ l = (-1, 0, 0) ∨ l = (0, 1, 0) ∨ l = (0, -1, 0) ∨ l = (1, -1, 0) ∨
      l = (-1, 1, 0)) ∨ l = (0, 0, 1) ∨ l = (-1, 0, 1) ∨ l = (0, -1, 1) ∨
      l = (0, 0, -1) ∨ l = (1, 0, -1) ∨ l = (0, 1, -1) := by decide +kernel

theorem contact_list_hex : ∀ l ∈ nearBox, dsq3 .H 0 l = 3 →
    (l = (1, 0, 0) ∨ l = (-1, 0, 0) ∨ l = (0, 1, 0) ∨ l = (0, -1, 0) ∨ l = (1, -1, 0) ∨
      l = (-1, 1, 0)) ∨ l = (0, 0, 1) ∨ l = (-1, 0, 1) ∨ l = (0, -1, 1) ∨
      l = (0, 0, -1) ∨ l = (-1, 0, -1) ∨ l = (0, -1, -1) := by decide +kernel

/-- The twelve contacts of the label `0`. -/
theorem contact_list (h : dsq3 q 0 l = 3) :
    (l = (1, 0, 0) ∨ l = (-1, 0, 0) ∨ l = (0, 1, 0) ∨ l = (0, -1, 0) ∨ l = (1, -1, 0) ∨
      l = (-1, 1, 0)) ∨ l = (0, 0, 1) ∨ l = (-1, 0, 1) ∨ l = (0, -1, 1) ∨
      (q = .H ∧ (l = (0, 0, -1) ∨ l = (-1, 0, -1) ∨ l = (0, -1, -1))) ∨
      (q = .F ∧ (l = (0, 0, -1) ∨ l = (1, 0, -1) ∨ l = (0, 1, -1))) := by
  have h1 := mem_nearBox_of_contact h
  cases q with
  | F => have := contact_list_cubic l h1 h; tauto
  | H => have := contact_list_hex l h1 h; tauto

/-- Every contact inside a layer is equivalent to the first generator. -/
theorem eqv_layer (h : dsq3 q 0 l = 3) (hl : l.2.2 = 0) : Eqv q l (1, 0, 0) := by
  have o0 : off q 0 = 0 := by cases q <;> simp [off]
  have r1 := Eqv.refl q (1, 0, 0)
  have r2 : Eqv q (-1, 0, 0) (1, 0, 0) := mirB_step (by simpa [o0] using r1)
  have r3 : Eqv q (0, 1, 0) (1, 0, 0) := mirA_step r1
  have r4 : Eqv q (0, -1, 0) (1, 0, 0) := mirA_step r2
  have r5 : Eqv q (-1, 1, 0) (1, 0, 0) := mirB_step (by simpa [o0] using r3)
  have r6 : Eqv q (1, -1, 0) (1, 0, 0) := mirA_step r5
  rcases contact_list h with (rfl | rfl | rfl | rfl | rfl | rfl) | h
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r6
  · exact r5
  · rcases h with rfl | rfl | rfl | ⟨-, rfl | rfl | rfl⟩ | ⟨-, rfl | rfl | rfl⟩ <;> simp at hl

/-- Every contact between two layers is equivalent to the third generator. -/
theorem eqv_slope (h : dsq3 q 0 l = 3) (hl : l.2.2 ≠ 0) : Eqv q l (0, 0, 1) := by
  have o1 : off q 1 = 1 := by cases q <;> simp [off]
  have r1 := Eqv.refl q (0, 0, 1)
  have r2 : Eqv q (-1, 0, 1) (0, 0, 1) := mirB_step (by simpa [o1] using r1)
  have r3 : Eqv q (0, -1, 1) (0, 0, 1) := mirA_step r2
  rcases contact_list h with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl |
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  any_goals simp at hl
  · exact r1
  · exact r2
  · exact r3
  · exact mirC_step (by simpa using r1)
  · exact mirC_step (by simpa using r2)
  · exact mirC_step (by simpa using r3)
  · exact Eqv.neg (by simpa using r1)
  · exact Eqv.neg (by simpa using r2)
  · exact Eqv.neg (by simpa using r3)

/-- In the cubic crystal all contacts are equivalent. -/
theorem eqv_cubic (h : dsq3 .F 0 l = 3) : Eqv .F l (1, 0, 0) := by
  by_cases hl : l.2.2 = 0
  · exact eqv_layer h hl
  · obtain ⟨π, hπ, h1⟩ := eqv_slope h hl
    obtain ⟨ρ, hρ, h2⟩ : Eqv .F (0, 0, 1) (1, 0, 0) := mirD_step (mirA_step (Eqv.refl _ _))
    refine ⟨ρ * π, mul_mem hρ hπ, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      simp only [h1, h1', h2, h2', and_self, true_or, or_true]

/-- Two contacts that are equivalent to one contact at `0` are carried to each other by the space
group, up to order. -/
theorem orbit_of_eqv {w : Ix} (h : Eqv q (toZero q k l) w) (h' : Eqv q (toZero q k' l') w) :
    ∃ π ∈ Sym q, (π k = k' ∧ π l = l') ∨ (π k = l' ∧ π l = k') := by
  obtain ⟨π, hπ, h⟩ := h
  obtain ⟨ρ, hρ, h'⟩ := h'
  have m1 := Tr_subset q (toZero_mem q k)
  have m2 := Tr_subset q (toZero_mem q k')
  refine ⟨(ρ * toZero q k')⁻¹ * (π * toZero q k), mul_mem (inv_mem (mul_mem hρ m2))
    (mul_mem hπ m1), ?_⟩
  have e1 : (ρ * toZero q k') k' = ρ 0 := by simp
  have e2 : (ρ * toZero q k') l' = ρ (toZero q k' l') := rfl
  have e3 : (π * toZero q k) k = π 0 := by simp
  have e4 : (π * toZero q k) l = π (toZero q k l) := rfl
  simp only [Equiv.Perm.mul_apply _ (π * toZero q k), Equiv.Perm.inv_eq_iff_eq, e1, e2, e3, e4]
  rcases h with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h' with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    simp only [h1, h1', h2, h2', and_self, true_or, or_true]

/-- Any two contacts of the cubic crystal are exchanged by the space group. The same holds for two
contacts of the hexagonal crystal that both lie in one layer or both join two layers. -/
theorem orbit (h : dsq3 q k l = 3) (h' : dsq3 q k' l' = 3)
    (hc : q = .H → (k.2.2 = l.2.2 ↔ k'.2.2 = l'.2.2)) :
    ∃ π ∈ Sym q, (π k = k' ∧ π l = l') ∨ (π k = l' ∧ π l = k') := by
  have key : ∀ {k l}, dsq3 q k l = 3 → dsq3 q 0 (toZero q k l) = 3 := fun {k l} h => by
    rw [← h, ← dsq3_sym (Tr_subset q (toZero_mem q k)) k l, toZero_self]
  have lay : ∀ k l, (toZero q k l).2.2 = 0 ↔ k.2.2 = l.2.2 := fun k l => by
    have := Tr_layer (toZero_mem q k) k l
    rw [toZero_self] at this
    rw [← this]
    exact eq_comm
  cases q with
  | F => exact orbit_of_eqv (eqv_cubic (key h)) (eqv_cubic (key h'))
  | H =>
    by_cases hl : k.2.2 = l.2.2
    · exact orbit_of_eqv (eqv_layer (key h) ((lay k l).mpr hl))
        (eqv_layer (key h') ((lay k' l').mpr ((hc rfl).mp hl)))
    · exact orbit_of_eqv (eqv_slope (key h) (mt (lay k l).mp hl))
        (eqv_slope (key h') (mt (lay k' l').mp (mt (hc rfl).mpr hl)))

/-- A symmetric function of two labels that is invariant under the space group is constant on the
contacts of the cubic crystal, and on each of the two classes of the hexagonal crystal. -/
theorem orbit_const {β : Type*} {f : Ix → Ix → β} (hs : ∀ k l, f k l = f l k)
    (hi : ∀ π ∈ Sym q, ∀ k l, f (π k) (π l) = f k l) (h : dsq3 q k l = 3)
    (h' : dsq3 q k' l' = 3) (hc : q = .H → (k.2.2 = l.2.2 ↔ k'.2.2 = l'.2.2)) :
    f k l = f k' l' := by
  obtain ⟨π, hπ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := orbit h h' hc
  · rw [← hi π hπ, h1, h2]
  · rw [← hi π hπ, h1, h2, hs]

end Crystal.Tail
