-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.InputsSym

/-! Every congruence of two complete stars of a pure crystal extends to an element of the space
group. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {x y w k l : Ix}

/-! ### Triples of contacts of the origin -/

/-- Two contacts of the origin that touch each other. -/
def Pair (q : Cr) (x y : Ix) : Prop := dsq3 q 0 x = 3 ∧ dsq3 q 0 y = 3 ∧ dsq3 q x y = 3

/-- A third contact of the origin that touches two given ones. -/
def Apex (q : Cr) (x y w : Ix) : Prop := dsq3 q 0 w = 3 ∧ dsq3 q x w = 3 ∧ dsq3 q y w = 3

/-- The contacts `k` and `k'` of the origin have equal distances from the unit labels and from
`x`, `y`, `w`. -/
def Same (q : Cr) (x y w k k' : Ix) : Prop := dsq3 q 0 k' = 3 ∧ dsq3 q x k' = dsq3 q (1, 0, 0) k ∧
  dsq3 q y k' = dsq3 q (0, 1, 0) k ∧ dsq3 q w k' = dsq3 q (0, 0, 1) k

instance (q : Cr) (x y : Ix) : Decidable (Pair q x y) := by unfold Pair; infer_instance
instance (q : Cr) (x y w : Ix) : Decidable (Apex q x y w) := by unfold Apex; infer_instance
instance (q : Cr) (x y w k k' : Ix) : Decidable (Same q x y w k k') := by
  unfold Same; infer_instance

/-- The map `f` gives the only possible images of the contacts of the origin. -/
def Fits (q : Cr) (f : Ix → Ix) (x y w : Ix) : Prop := ∀ k ∈ nearBox, dsq3 q 0 k = 3 →
  ∀ k' ∈ nearBox, Same q x y w k k' → k' = f k

instance (q : Cr) (f : Ix → Ix) (x y w : Ix) : Decidable (Fits q f x y w) := by
  unfold Fits; infer_instance

/-- The additive map of the labels with prescribed values at the three unit labels. -/
def linF (x y w k : Ix) : Ix :=
  (k.1 * x.1 + k.2.1 * y.1 + k.2.2 * w.1, k.1 * x.2.1 + k.2.1 * y.2.1 + k.2.2 * w.2.1,
    k.1 * x.2.2 + k.2.1 * y.2.2 + k.2.2 * w.2.2)

/-- The map of the hexagonal labels with prescribed values at the three unit labels, for two values
in the basal plane. -/
def linH (x y w k : Ix) : Ix :=
  (k.1 * x.1 + k.2.1 * y.1 + off .H k.2.2 * w.1, k.1 * x.2.1 + k.2.1 * y.2.1 + off .H k.2.2 * w.2.1,
    k.2.2 * w.2.2)

/-- In the cubic crystal a regular tetrahedron of contacts at the origin spans the labels. -/
theorem span_F : ∀ x ∈ nearBox, ∀ y ∈ nearBox, Pair .F x y → ∀ w ∈ nearBox, Apex .F x y w →
    (∃ k ∈ nearBox, linF x y w k = (1, 0, 0)) ∧ (∃ k ∈ nearBox, linF x y w k = (0, 1, 0)) ∧
      ∃ k ∈ nearBox, linF x y w k = (0, 0, 1) := by decide +kernel

/-- In the cubic crystal a contact is determined by its distances from such a tetrahedron. -/
theorem same_F : ∀ x ∈ nearBox, ∀ y ∈ nearBox, Pair .F x y → ∀ w ∈ nearBox, Apex .F x y w →
    Fits .F (linF x y w) x y w := by decide +kernel

/-- In the hexagonal star only the basal contacts have an antipode. -/
theorem basal_of_antipode : ∀ x ∈ nearBox, dsq3 .H 0 x = 3 → ∀ x' ∈ nearBox, dsq3 .H 0 x' = 3 →
    dsq3 .H x x' = 12 → x.2.2 = 0 := by decide +kernel

/-- In the hexagonal crystal a tetrahedron over a basal triangle spans the labels. -/
theorem span_H : ∀ x ∈ nearBox, ∀ y ∈ nearBox, Pair .H x y → x.2.2 = 0 → y.2.2 = 0 →
    ∀ w ∈ nearBox, Apex .H x y w →
      (w.2.2 = 1 ∨ w.2.2 = -1) ∧ (x.1 * y.2.1 - x.2.1 * y.1) ^ 2 = 1 := by decide +kernel

/-- In the hexagonal crystal a contact is determined by its distances from such a tetrahedron. -/
theorem same_H : ∀ x ∈ nearBox, ∀ y ∈ nearBox, Pair .H x y → x.2.2 = 0 → y.2.2 = 0 →
    ∀ w ∈ nearBox, Apex .H x y w → Fits .H (linH x y w) x y w := by decide +kernel

/-! ### The two maps preserve the integer form -/

theorem dsq3_linF (h : Pair .F x y) (h' : Apex .F x y w) (k l : Ix) :
    dsq3 .F (linF x y w k) (linF x y w l) = dsq3 .F k l := by
  obtain ⟨hx, hy, hxy⟩ := h
  obtain ⟨hw, hxw, hyw⟩ := h'
  simp only [dsq3, off, linF, Prod.fst_zero, Prod.snd_zero, sub_zero] at *
  linear_combination
    ((l.1 - k.1) ^ 2 + (l.1 - k.1) * (l.2.1 - k.2.1) + (l.1 - k.1) * (l.2.2 - k.2.2)) * hx
    + ((l.2.1 - k.2.1) ^ 2 + (l.1 - k.1) * (l.2.1 - k.2.1)
      + (l.2.1 - k.2.1) * (l.2.2 - k.2.2)) * hy
    + ((l.2.2 - k.2.2) ^ 2 + (l.1 - k.1) * (l.2.2 - k.2.2)
      + (l.2.1 - k.2.1) * (l.2.2 - k.2.2)) * hw
    - (l.1 - k.1) * (l.2.1 - k.2.1) * hxy - (l.1 - k.1) * (l.2.2 - k.2.2) * hxw
    - (l.2.1 - k.2.1) * (l.2.2 - k.2.2) * hyw

theorem linF_surjective (h1 : ∃ k ∈ nearBox, linF x y w k = (1, 0, 0))
    (h2 : ∃ k ∈ nearBox, linF x y w k = (0, 1, 0)) (h3 : ∃ k ∈ nearBox, linF x y w k = (0, 0, 1)) :
    Function.Surjective (linF x y w) := by
  obtain ⟨a, -, ha⟩ := h1
  obtain ⟨b, -, hb⟩ := h2
  obtain ⟨c, -, hc⟩ := h3
  intro m
  refine ⟨linF a b c m, ?_⟩
  simp only [linF, Prod.mk.injEq] at ha hb hc
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨c1, c2, c3⟩ := hc
  ext
  · simp only [linF]; linear_combination m.1 * a1 + m.2.1 * b1 + m.2.2 * c1
  · simp only [linF]; linear_combination m.1 * a2 + m.2.1 * b2 + m.2.2 * c2
  · simp only [linF]; linear_combination m.1 * a3 + m.2.1 * b3 + m.2.2 * c3

theorem off_mul_sign {s : ℤ} (hs : s = 1 ∨ s = -1) (j : ℤ) : off .H (j * s) = off .H j := by
  rcases hs with rfl | rfl <;> simp [off]

theorem sign_sq {s : ℤ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem dsq3_linH (h : Pair .H x y) (h' : Apex .H x y w) (hx0 : x.2.2 = 0) (hy0 : y.2.2 = 0)
    (hs : w.2.2 = 1 ∨ w.2.2 = -1) (k l : Ix) :
    dsq3 .H (linH x y w k) (linH x y w l) = dsq3 .H k l := by
  obtain ⟨hx, hy, hxy⟩ := h
  obtain ⟨hw, hxw, hyw⟩ := h'
  have ow : off .H w.2.2 = 1 := by simpa [off] using off_mul_sign hs 1
  have hs2 := sign_sq hs
  simp only [dsq3, linH, off_mul_sign hs, Prod.fst_zero, Prod.snd_zero, sub_zero, hx0, hy0, ow,
    off_origin] at *
  generalize off .H l.2.2 = e at *
  generalize off .H k.2.2 = e' at *
  linear_combination
    ((l.1 - k.1) ^ 2 + (l.1 - k.1) * (l.2.1 - k.2.1) + (l.1 - k.1) * (e - e')) * hx
    + ((l.2.1 - k.2.1) ^ 2 + (l.1 - k.1) * (l.2.1 - k.2.1) + (l.2.1 - k.2.1) * (e - e')) * hy
    + ((e - e') ^ 2 + (l.1 - k.1) * (e - e') + (l.2.1 - k.2.1) * (e - e')) * hw
    - (l.1 - k.1) * (l.2.1 - k.2.1) * hxy - (l.1 - k.1) * (e - e') * hxw
    - (l.2.1 - k.2.1) * (e - e') * hyw
    + (2 * (l.2.2 - k.2.2) ^ 2 - 2 * (e - e') ^ 2) * hs2

theorem linH_surjective (hs : w.2.2 = 1 ∨ w.2.2 = -1)
    (hd : (x.1 * y.2.1 - x.2.1 * y.1) ^ 2 = 1) : Function.Surjective (linH x y w) := by
  have hs2 := sign_sq hs
  intro m
  refine ⟨((x.1 * y.2.1 - x.2.1 * y.1) * ((m.1 - off .H m.2.2 * w.1) * y.2.1
      - (m.2.1 - off .H m.2.2 * w.2.1) * y.1),
    (x.1 * y.2.1 - x.2.1 * y.1) * (x.1 * (m.2.1 - off .H m.2.2 * w.2.1)
      - x.2.1 * (m.1 - off .H m.2.2 * w.1)), m.2.2 * w.2.2), ?_⟩
  ext
  · simp only [linH, off_mul_sign hs]
    linear_combination (m.1 - off .H m.2.2 * w.1) * hd
  · simp only [linH, off_mul_sign hs]
    linear_combination (m.2.1 - off .H m.2.2 * w.2.1) * hd
  · simp only [linH]
    linear_combination m.2.2 * hs2

/-! ### Extension of a congruence -/

theorem dsq3_unit (q : Cr) : dsq3 q 0 (1, 0, 0) = 3 ∧ dsq3 q 0 (0, 1, 0) = 3 ∧
    dsq3 q 0 (0, 0, 1) = 3 ∧ dsq3 q (1, 0, 0) (0, 1, 0) = 3 ∧ dsq3 q (1, 0, 0) (0, 0, 1) = 3 ∧
    dsq3 q (0, 1, 0) (0, 0, 1) = 3 := by cases q <;> decide +kernel

theorem dsq3_antipodes : dsq3 .H 0 (-1, 0, 0) = 3 ∧ dsq3 .H 0 (0, -1, 0) = 3 ∧
    dsq3 .H (1, 0, 0) (-1, 0, 0) = 12 ∧ dsq3 .H (0, 1, 0) (0, -1, 0) = 12 := by decide +kernel

/-- Every congruence of the star at the origin with itself extends to an element of the space
group. -/
theorem starExt_zero (q : Cr) (ρ : Ix → Ix) (h0 : ρ 0 = 0)
    (hd : ∀ k ∈ star q 0, ∀ l ∈ star q 0, dsq3 q (ρ k) (ρ l) = dsq3 q k l) :
    ∃ π ∈ Sym q, ∀ k ∈ star q 0, π k = ρ k := by
  have st : ∀ {k}, dsq3 q 0 k = 3 → k ∈ star q 0 := fun h => mem_star.mpr h.le
  have h3 : ∀ {k}, dsq3 q 0 k = 3 → dsq3 q 0 (ρ k) = 3 := fun h => by
    have := hd 0 (self_mem_star q 0) _ (st h)
    rwa [h0, h] at this
  have nb : ∀ {k}, dsq3 q 0 k = 3 → ρ k ∈ nearBox := fun h =>
    near_zero ((h3 h).le.trans (by norm_num))
  obtain ⟨u1, u2, u3, u12, u13, u23⟩ := dsq3_unit q
  have hP : Pair q (ρ (1, 0, 0)) (ρ (0, 1, 0)) := ⟨h3 u1, h3 u2, by rw [hd _ (st u1) _ (st u2), u12]⟩
  have hA : Apex q (ρ (1, 0, 0)) (ρ (0, 1, 0)) (ρ (0, 0, 1)) :=
    ⟨h3 u3, by rw [hd _ (st u1) _ (st u3), u13], by rw [hd _ (st u2) _ (st u3), u23]⟩
  have hS : ∀ {k}, dsq3 q 0 k = 3 →
      Same q (ρ (1, 0, 0)) (ρ (0, 1, 0)) (ρ (0, 0, 1)) k (ρ k) := fun h =>
    ⟨h3 h, hd _ (st u1) _ (st h), hd _ (st u2) _ (st h), hd _ (st u3) _ (st h)⟩
  cases q
  · obtain ⟨s1, s2, s3⟩ := span_F _ (nb u1) _ (nb u2) hP _ (nb u3) hA
    have hf := dsq3_linF hP hA
    refine ⟨Equiv.ofBijective _ ⟨injective_of_dsq3 hf, linF_surjective s1 s2 s3⟩,
      mem_sym_of hf (fun h => by cases h), fun k hk => ?_⟩
    rcases mem_star_iff.mp hk with rfl | h
    · change linF _ _ _ 0 = _
      rw [h0]; simp [linF]
    · exact (same_F _ (nb u1) _ (nb u2) hP _ (nb u3) hA _ (near_zero (h.le.trans (by norm_num)))
        h _ (nb h) (hS h)).symm
  · obtain ⟨a1, a2, a3, a4⟩ := dsq3_antipodes
    have b1 := basal_of_antipode _ (nb u1) (h3 u1) _ (nb a1) (h3 a1)
      (by rw [hd _ (st u1) _ (st a1), a3])
    have b2 := basal_of_antipode _ (nb u2) (h3 u2) _ (nb a2) (h3 a2)
      (by rw [hd _ (st u2) _ (st a2), a4])
    obtain ⟨hs, hdet⟩ := span_H _ (nb u1) _ (nb u2) hP b1 b2 _ (nb u3) hA
    have hf := dsq3_linH hP hA b1 b2 hs
    refine ⟨Equiv.ofBijective _ ⟨injective_of_dsq3 hf, linH_surjective hs hdet⟩,
      mem_sym_of hf (fun _ k l => ?_), fun k hk => ?_⟩
    · change (l.2.2 * (ρ (0, 0, 1)).2.2 - k.2.2 * (ρ (0, 0, 1)).2.2) ^ 2 = _
      linear_combination (l.2.2 - k.2.2) ^ 2 * sign_sq hs
    rcases mem_star_iff.mp hk with rfl | h
    · change linH _ _ _ 0 = _
      rw [h0]; simp [linH]
    · exact (same_H _ (nb u1) _ (nb u2) hP b1 b2 _ (nb u3) hA _
        (near_zero (h.le.trans (by norm_num))) h _ (nb h) (hS h)).symm

/-- Every congruence of two complete stars extends to an element of the space group. -/
theorem starExt (q : Cr) : StarExt q := by
  intro a b ρ hb _ hd
  obtain ⟨S, hS, hS0⟩ := exists_sym_zero q b
  obtain ⟨T, hT, hT0⟩ := exists_sym_zero q a
  have hT' := inv_mem hT
  have hS' := inv_mem hS
  have hmem : ∀ k ∈ star q 0, S k ∈ star q b := fun k hk => by
    rw [mem_star, ← hS0, dsq3_sym hS]
    exact mem_star.mp hk
  obtain ⟨π, hπ, h⟩ := starExt_zero q (fun k => T⁻¹ (ρ (S k)))
    (by rw [hS0, hb, ← hT0]; exact T.symm_apply_apply 0)
    (fun k hk l hl => by
      rw [dsq3_sym hT', hd _ (hmem k hk) _ (hmem l hl), dsq3_sym hS])
  refine ⟨T * π * S⁻¹, mul_mem (mul_mem hT hπ) hS', fun k hk => ?_⟩
  have h1 : S⁻¹ b = 0 := by rw [← hS0]; exact S.symm_apply_apply 0
  have h2 : S⁻¹ k ∈ star q 0 := by
    rw [mem_star, ← h1, dsq3_sym hS']
    exact mem_star.mp hk
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h _ h2]
  change T (T.symm (ρ (S (S.symm k)))) = ρ k
  rw [T.apply_symm_apply, S.apply_symm_apply]

end Crystal.Paths
