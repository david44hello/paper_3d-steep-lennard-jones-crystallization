-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Defs

/-! Distances, contacts and graph balls in terms of integer labels. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {i j k l : Ix}

/-! ### The integer form -/

/-- The integer form is symmetric. -/
theorem dsq3_comm (q : Cr) (i k : Ix) : dsq3 q i k = dsq3 q k i := by
  simp only [dsq3]; ring

@[simp] theorem dsq3_self (q : Cr) (i : Ix) : dsq3 q i i = 0 := by simp [dsq3]

/-- Four times the planar part is a sum of squares. -/
theorem four_planar (q : Cr) (i k : Ix) :
    4 * (dsq3 q i k - 2 * (k.2.2 - i.2.2) ^ 2)
      = 3 * (2 * (k.2.1 - i.2.1) + (k.1 - i.1) + (off q k.2.2 - off q i.2.2)) ^ 2
        + (3 * (k.1 - i.1) + (off q k.2.2 - off q i.2.2)) ^ 2 := by
  simp only [dsq3]; ring

/-- The planar part is a sum of squares in the other order of the two planar directions. -/
theorem four_planar' (q : Cr) (i k : Ix) :
    4 * (dsq3 q i k - 2 * (k.2.2 - i.2.2) ^ 2)
      = 3 * (2 * (k.1 - i.1) + (k.2.1 - i.2.1) + (off q k.2.2 - off q i.2.2)) ^ 2
        + (3 * (k.2.1 - i.2.1) + (off q k.2.2 - off q i.2.2)) ^ 2 := by
  simp only [dsq3]; ring

theorem planar_nonneg (q : Cr) (i k : Ix) : 2 * (k.2.2 - i.2.2) ^ 2 ≤ dsq3 q i k := by
  have := four_planar q i k
  nlinarith [sq_nonneg (2 * (k.2.1 - i.2.1) + (k.1 - i.1) + (off q k.2.2 - off q i.2.2)),
    sq_nonneg (3 * (k.1 - i.1) + (off q k.2.2 - off q i.2.2))]

theorem dsq3_nonneg (q : Cr) (i k : Ix) : 0 ≤ dsq3 q i k :=
  (by positivity : (0 : ℤ) ≤ 2 * (k.2.2 - i.2.2) ^ 2).trans (planar_nonneg q i k)

/-- The planar offsets of two layers differ by at most the number of layers between them. -/
theorem off_sub_le (q : Cr) (j j' : ℤ) : |off q j' - off q j| ≤ |j' - j| := by
  cases q
  · simp [off]
  · simp only [off]
    by_cases h : j' = j
    · simp [h]
    · have : 1 ≤ |j' - j| := Int.one_le_abs (sub_ne_zero.mpr h)
      refine le_trans ?_ this
      split_ifs <;> simp

/-- Shifting two labels by a vector with an even number of layers does not change the form. -/
theorem dsq3_shift (q : Cr) {s : Ix} (hs : Even s.2.2) (i k : Ix) :
    dsq3 q (s + i) (s + k) = dsq3 q i k := by
  cases q
  · simp only [dsq3, off, Prod.fst_add, Prod.snd_add]; ring
  · have h : ∀ j : ℤ, off .H (s.2.2 + j) = off .H j := fun j => by
      simp only [off, Int.even_add, hs, true_iff]
    simp only [dsq3, Prod.fst_add, Prod.snd_add, h]; ring

/-- The differences of labels with small values of the form. -/
def nearBox : Finset Ix := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1

theorem sub_mem_nearBox (h : dsq3 q i k ≤ 6) : k - i ∈ nearBox := by
  have h1 := four_planar q i k
  have h2 := four_planar' q i k
  have h3 := off_sub_le q i.2.2 k.2.2
  simp only [nearBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
  generalize k.1 - i.1 = a at *
  generalize k.2.1 - i.2.1 = b at *
  generalize k.2.2 - i.2.2 = c at *
  generalize off q k.2.2 - off q i.2.2 = e at *
  have hc : c ^ 2 ≤ 3 := by nlinarith [sq_nonneg (2 * b + a + e), sq_nonneg (3 * a + e)]
  have hc1 : |c| ≤ 1 := by
    by_contra hcon
    have : 2 ≤ |c| := by omega
    nlinarith [sq_abs c]
  have he := abs_le.mp (h3.trans hc1)
  have hc2 := abs_le.mp hc1
  have ha : (3 * a + e) ^ 2 ≤ 24 := by nlinarith [sq_nonneg (2 * b + a + e), sq_nonneg c]
  have hb : (3 * b + e) ^ 2 ≤ 24 := by nlinarith [sq_nonneg (2 * a + b + e), sq_nonneg c]
  have ha1 : 3 * a + e ≤ 4 := by nlinarith
  have ha2 : -4 ≤ 3 * a + e := by nlinarith
  have hb1 : 3 * b + e ≤ 4 := by nlinarith
  have hb2 : -4 ≤ 3 * b + e := by nlinarith
  omega

/-- Two labels with a small value of the form are, up to an even shift, one of finitely many
pairs. -/
theorem reduce (h : dsq3 q i k ≤ 6) : ∃ s r d : Ix, Even s.2.2 ∧ (r = (0, 0, 0) ∨ r = (0, 0, 1)) ∧
    d ∈ nearBox ∧ i = s + r ∧ k = s + (r + d) := by
  refine ⟨(i.1, i.2.1, i.2.2 - i.2.2 % 2), (0, 0, i.2.2 % 2), k - i, ?_, ?_, sub_mem_nearBox h,
    ?_, ?_⟩
  · rw [Int.even_iff]; simp only; omega
  · rcases Int.emod_two_eq_zero_or_one i.2.2 with h | h <;> simp [h]
  · ext <;> simp
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The first values of the form are `0`, `3` and `6`. -/
theorem dsq3_values (h : dsq3 q i k ≤ 6) : dsq3 q i k = 0 ∧ i = k ∨ dsq3 q i k = 3 ∨
    dsq3 q i k = 6 := by
  obtain ⟨s, r, d, hs, hr, hd, rfl, rfl⟩ := reduce h
  rw [dsq3_shift q hs] at h ⊢
  rw [add_right_inj]
  clear hs
  revert d
  cases q <;> rcases hr with rfl | rfl <;> decide +kernel

theorem dsq3_eq_zero_iff : dsq3 q i k = 0 ↔ i = k := by
  refine ⟨fun h => ?_, fun h => by rw [h, dsq3_self]⟩
  rcases dsq3_values (h.le.trans (by norm_num) : dsq3 q i k ≤ 6) with h' | h' | h'
  · exact h'.2
  · omega
  · omega

/-- Distinct labels have form at least `3`. -/
theorem three_le (h : i ≠ k) : 3 ≤ dsq3 q i k := by
  by_contra hcon
  rcases dsq3_values (by omega : dsq3 q i k ≤ 6) with h' | h' | h'
  · exact h h'.2
  · omega
  · omega

/-- Membership in a star is decided by the form. -/
theorem mem_star : k ∈ star q i ↔ dsq3 q i k ≤ 3 := by
  simp only [star, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  intro h
  refine ⟨k - i, ?_, add_sub_cancel i k⟩
  have := sub_mem_nearBox (h.trans (by norm_num) : dsq3 q i k ≤ 6)
  simp only [nearBox, Finset.mem_product, Finset.mem_Icc] at this ⊢
  omega

theorem mem_star_iff : k ∈ star q i ↔ k = i ∨ dsq3 q i k = 3 := by
  rw [mem_star]
  constructor
  · intro h
    rcases dsq3_values (h.trans (by norm_num) : dsq3 q i k ≤ 6) with h' | h' | h'
    · exact .inl h'.2.symm
    · exact .inr h'
    · omega
  · rintro (rfl | h)
    · simp
    · exact h.le

@[simp] theorem self_mem_star (q : Cr) (i : Ix) : i ∈ star q i := by simp [mem_star]

theorem mem_star_comm : k ∈ star q i ↔ i ∈ star q k := by rw [mem_star, mem_star, dsq3_comm]

/-- Every label has a contact. -/
theorem exists_contact (q : Cr) (i : Ix) : ∃ j, dsq3 q i j = 3 :=
  ⟨i + (1, 0, 0), by simp [dsq3]⟩

/-- Every contact lies in a regular tetrahedron of contacts. -/
theorem tetra (h : dsq3 q i j = 3) : ∃ s t, dsq3 q i s = 3 ∧ dsq3 q i t = 3 ∧ dsq3 q j s = 3 ∧
    dsq3 q j t = 3 ∧ dsq3 q s t = 3 := by
  obtain ⟨s, r, d, hs, hr, hd, rfl, rfl⟩ := reduce (h.le.trans (by norm_num))
  rw [dsq3_shift q hs] at h
  suffices H : ∃ x ∈ nearBox, dsq3 q r (r + x) = 3 ∧ dsq3 q (r + d) (r + x) = 3 ∧
      ∃ y ∈ nearBox, dsq3 q r (r + y) = 3 ∧ dsq3 q (r + d) (r + y) = 3 ∧
        dsq3 q (r + x) (r + y) = 3 by
    obtain ⟨x, -, h1, h2, y, -, h3, h4, h5⟩ := H
    exact ⟨s + (r + x), s + (r + y), by simp only [dsq3_shift q hs, *, and_self]⟩
  clear hs
  revert d
  cases q <;> rcases hr with rfl | rfl <;> decide +kernel

/-! ### Distances in the crystal -/

/-- The square of the layer distance. -/
theorem hcpH_sq (h : z.1 ^ 2 ≤ 3 * z.2 ^ 2) : hcpH z ^ 2 = z.2 ^ 2 - z.1 ^ 2 / 3 :=
  Real.sq_sqrt (by linarith)

/-- The squared distance of two labels for general spacings. -/
theorem dist_sq_pt_of_le (h : z.1 ^ 2 ≤ 3 * z.2 ^ 2) (i k : Ix) :
    dist (pt q z i) (pt q z k) ^ 2
      = ((dsq3 q i k : ℝ) - 2 * ((k.2.2 : ℝ) - i.2.2) ^ 2) / 3 * z.1 ^ 2
        + ((k.2.2 : ℝ) - i.2.2) ^ 2 * (z.2 ^ 2 - z.1 ^ 2 / 3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, ← hcpH_sq h]
  simp only [pt, Real.dist_eq, sq_abs, dsq3, Matrix.cons_val]
  push_cast
  ring_nf
  rw [h3]
  ring

theorem adz_bounds (h : Adz q (1 / 1000) z) :
    0 < z.1 ∧ z.1 ^ 2 < 3 * z.2 ^ 2 ∧ |z.1 ^ 2 - 1| ≤ 2001 / 1000000 ∧
      |z.2 ^ 2 - 1| ≤ 2001 / 1000000 := by
  obtain ⟨h1, h2, -⟩ := h
  rw [abs_le] at h1 h2
  refine ⟨by linarith, by nlinarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem adz_one (q : Cr) {κ : ℝ} (h : 0 ≤ κ) : Adz q κ (1, 1) := by simp [Adz, h]

/-- The squared distance of two labels in terms of the integer form. -/
theorem dist_sq_pt (h : Adz q (1 / 1000) z) (i k : Ix) : dist (pt q z i) (pt q z k) ^ 2
    = ((dsq3 q i k : ℝ) - 2 * ((k.2.2 : ℝ) - i.2.2) ^ 2) / 3 * z.1 ^ 2
      + ((k.2.2 : ℝ) - i.2.2) ^ 2 * (z.2 ^ 2 - z.1 ^ 2 / 3) :=
  dist_sq_pt_of_le (adz_bounds h).2.1.le i k

/-- In the unit crystal the squared distance is a third of the integer form. -/
theorem dist_sq_one (q : Cr) (i k : Ix) :
    dist (pt q (1, 1) i) (pt q (1, 1) k) ^ 2 = (dsq3 q i k : ℝ) / 3 := by
  rw [dist_sq_pt_of_le (by norm_num)]; ring

/-- Distances for admissible spacings are within half a percent of those in the unit crystal. -/
theorem dist_compare (h : Adz q (1 / 1000) z) (i k : Ix) :
    |dist (pt q z i) (pt q z k) - dist (pt q (1, 1) i) (pt q (1, 1) k)|
      ≤ dist (pt q (1, 1) i) (pt q (1, 1) k) / 200 := by
  obtain ⟨-, -, h1, h2⟩ := adz_bounds h
  have e1 := dist_sq_pt h i k
  have e2 := dist_sq_one q i k
  have hp : (2 : ℝ) * ((k.2.2 : ℝ) - i.2.2) ^ 2 ≤ dsq3 q i k := by
    exact_mod_cast planar_nonneg q i k
  have n1 : 0 ≤ dist (pt q z i) (pt q z k) := dist_nonneg
  have n2 : 0 ≤ dist (pt q (1, 1) i) (pt q (1, 1) k) := dist_nonneg
  generalize dist (pt q z i) (pt q z k) = d at *
  generalize dist (pt q (1, 1) i) (pt q (1, 1) k) = d1 at *
  have hc := sq_nonneg ((k.2.2 : ℝ) - i.2.2)
  generalize ((k.2.2 : ℝ) - i.2.2) ^ 2 = c at *
  generalize (dsq3 q i k : ℝ) = D at *
  rw [abs_le] at h1 h2
  have hP : 0 ≤ (D - 2 * c) / 3 := by linarith
  have key : |d ^ 2 - d1 ^ 2| ≤ 4002 / 1000000 * d1 ^ 2 := by
    rw [e1, e2, abs_le]
    constructor <;> nlinarith [mul_nonneg hP (sub_nonneg.mpr h1.1), mul_nonneg hP
      (sub_nonneg.mpr h1.2), mul_nonneg hc (sub_nonneg.mpr h1.1), mul_nonneg hc
      (sub_nonneg.mpr h1.2), mul_nonneg hc (sub_nonneg.mpr h2.1), mul_nonneg hc
      (sub_nonneg.mpr h2.2)]
  rw [abs_le] at key ⊢
  constructor <;> nlinarith [key.1, key.2]

/-- Distinct labels have distance at least `0.995`. -/
theorem dist_lower (h : Adz q (1 / 1000) z) (hik : i ≠ k) :
    995 / 1000 ≤ dist (pt q z i) (pt q z k) := by
  have h1 := abs_le.mp (dist_compare h i k)
  have h2 := dist_sq_one q i k
  have h3 : (3 : ℝ) ≤ dsq3 q i k := by exact_mod_cast three_le hik
  have h4 : 1 ≤ dist (pt q (1, 1) i) (pt q (1, 1) k) := by
    nlinarith [dist_nonneg (x := pt q (1, 1) i) (y := pt q (1, 1) k)]
  linarith [h1.1]

/-- Different labels are different points. -/
theorem pt_injective (h : Adz q (1 / 1000) z) : Function.Injective (pt q z) := fun i k hik => by
  by_contra hne
  have := dist_lower h hne
  rw [hik, dist_self] at this
  norm_num at this

/-- Contacts have length within half a percent of `1`. -/
theorem dist_contact (h : Adz q (1 / 1000) z) (hik : dsq3 q i k = 3) :
    |dist (pt q z i) (pt q z k) - 1| ≤ 1 / 200 := by
  have h1 := dist_compare h i k
  have h2 := dist_sq_one q i k
  have h4 : dist (pt q (1, 1) i) (pt q (1, 1) k) = 1 := by
    rw [hik] at h2
    nlinarith [dist_nonneg (x := pt q (1, 1) i) (y := pt q (1, 1) k)]
  rwa [h4] at h1

/-- Labels of a star are at distance at most `1.005` from its centre. -/
theorem dist_star (h : Adz q (1 / 1000) z) (hik : dsq3 q i k ≤ 3) :
    dist (pt q z i) (pt q z k) ≤ 1005 / 1000 := by
  rcases mem_star_iff.mp (mem_star.mpr hik) with rfl | h'
  · rw [dist_self]; norm_num
  · linarith [(abs_le.mp (dist_contact h h')).2]

/-- Two labels at distance less than `1.1` are equal or in contact. -/
theorem star_of_dist_lt (h : Adz q (1 / 1000) z)
    (hik : dist (pt q z i) (pt q z k) < 11 / 10) : dsq3 q i k ≤ 3 := by
  have h1 := abs_le.mp (dist_compare h i k)
  have h2 := dist_sq_one q i k
  have h3 : (dsq3 q i k : ℝ) < 4 := by
    nlinarith [h1.1, dist_nonneg (x := pt q (1, 1) i) (y := pt q (1, 1) k)]
  have h4 : dsq3 q i k < 4 := by exact_mod_cast h3
  omega

/-- If two labels are each at distance at most `1` from a third one, their form is at most `12`. -/
theorem dsq3_le_twelve (h1 : dsq3 q i j ≤ 3) (h2 : dsq3 q j k ≤ 3) : dsq3 q i k ≤ 12 := by
  have e1 := dist_sq_one q i j
  have e2 := dist_sq_one q j k
  have e3 := dist_sq_one q i k
  have b1 : (dsq3 q i j : ℝ) ≤ 3 := by exact_mod_cast h1
  have b2 : (dsq3 q j k : ℝ) ≤ 3 := by exact_mod_cast h2
  have t := dist_triangle (pt q (1, 1) i) (pt q (1, 1) j) (pt q (1, 1) k)
  have n1 : 0 ≤ dist (pt q (1, 1) i) (pt q (1, 1) j) := dist_nonneg
  have n2 : 0 ≤ dist (pt q (1, 1) j) (pt q (1, 1) k) := dist_nonneg
  have n3 : 0 ≤ dist (pt q (1, 1) i) (pt q (1, 1) k) := dist_nonneg
  have c1 : dist (pt q (1, 1) i) (pt q (1, 1) j) ≤ 1 := by nlinarith
  have c2 : dist (pt q (1, 1) j) (pt q (1, 1) k) ≤ 1 := by nlinarith
  have : (dsq3 q i k : ℝ) ≤ 12 := by nlinarith
  exact_mod_cast this

/-- Two labels of one star have form at most `12`. -/
theorem dsq3_le_twelve_of_star (hk : k ∈ star q i) (hl : l ∈ star q i) : dsq3 q k l ≤ 12 :=
  dsq3_le_twelve (j := i) (by rw [dsq3_comm]; exact mem_star.mp hk) (mem_star.mp hl)

/-- Distances up to twice the contact length that nearly agree belong to the same shell. -/
theorem gap (h : Adz q (1 / 1000) z) {k l k' l' : Ix} (h1 : dsq3 q k l ≤ 12)
    (h2 : dsq3 q k' l' ≤ 12)
    (h3 : |dist (pt q z k) (pt q z l) - dist (pt q z k') (pt q z l')| ≤ 1 / 50) :
    dsq3 q k l = dsq3 q k' l' := by
  have c1 := abs_le.mp (dist_compare h k l)
  have c2 := abs_le.mp (dist_compare h k' l')
  have e1 := dist_sq_one q k l
  have e2 := dist_sq_one q k' l'
  have b1 : (dsq3 q k l : ℝ) ≤ 12 := by exact_mod_cast h1
  have b2 : (dsq3 q k' l' : ℝ) ≤ 12 := by exact_mod_cast h2
  rw [abs_le] at h3
  have n1 : 0 ≤ dist (pt q (1, 1) k) (pt q (1, 1) l) := dist_nonneg
  have n2 : 0 ≤ dist (pt q (1, 1) k') (pt q (1, 1) l') := dist_nonneg
  have m1 : dist (pt q (1, 1) k) (pt q (1, 1) l) ≤ 2 := by nlinarith
  have m2 : dist (pt q (1, 1) k') (pt q (1, 1) l') ≤ 2 := by nlinarith
  generalize dist (pt q (1, 1) k) (pt q (1, 1) l) = d at *
  generalize dist (pt q (1, 1) k') (pt q (1, 1) l') = d' at *
  have u1 : d - d' ≤ 4 / 100 := by linarith [h3.2, c1.1, c2.2]
  have u2 : d' - d ≤ 4 / 100 := by linarith [h3.1, c1.2, c2.1]
  have r1 : (dsq3 q k l : ℝ) - dsq3 q k' l' < 1 := by nlinarith
  have r2 : (dsq3 q k' l' : ℝ) - dsq3 q k l < 1 := by nlinarith
  have s1 : dsq3 q k l - dsq3 q k' l' < 1 := by exact_mod_cast r1
  have s2 : dsq3 q k' l' - dsq3 q k l < 1 := by exact_mod_cast r2
  omega

/-! ### Graph balls -/

@[simp] theorem mem_B_zero : k ∈ B q i 0 ↔ k = i := by simp [B]

theorem mem_B_succ {n : ℕ} : k ∈ B q i (n + 1) ↔ ∃ j ∈ B q i n, k ∈ star q j := by simp [B]

theorem mem_B_one : k ∈ B q i 1 ↔ k ∈ star q i := by simp [mem_B_succ]

/-- Graph balls increase with the radius. -/
theorem B_mono (q : Cr) (i : Ix) : Monotone (B q i) :=
  monotone_nat_of_le_succ fun _ k hk => mem_B_succ.mpr ⟨k, hk, self_mem_star q k⟩

theorem self_mem_B (q : Cr) (i : Ix) (n : ℕ) : i ∈ B q i n :=
  B_mono q i n.zero_le (mem_B_zero.mpr rfl)

/-- A graph ball around a label of another one lies in the ball with the sum of the radii. -/
theorem B_subset {a x : Ix} {r : ℕ} (h : a ∈ B q x r) (n : ℕ) : B q a n ⊆ B q x (r + n) := by
  induction n with
  | zero => intro k hk; rw [mem_B_zero.mp hk]; exact h
  | succ n ih =>
    intro k hk
    obtain ⟨j, hj, hk⟩ := mem_B_succ.mp hk
    exact mem_B_succ.mpr ⟨j, ih hj, hk⟩

/-- Labels at unit-crystal distance at most `√2` are at most two contacts apart. -/
theorem mem_B_two (h : dsq3 q i k ≤ 6) : k ∈ B q i 2 := by
  rw [mem_B_succ]
  simp only [mem_B_one, mem_star]
  obtain ⟨s, r, d, hs, hr, hd, rfl, rfl⟩ := reduce h
  rw [dsq3_shift q hs] at h
  suffices H : ∃ x ∈ nearBox, dsq3 q r (r + x) ≤ 3 ∧ dsq3 q (r + x) (r + d) ≤ 3 by
    obtain ⟨x, -, h1, h2⟩ := H
    exact ⟨s + (r + x), by simp only [dsq3_shift q hs, *, and_self]⟩
  clear hs
  revert d
  cases q <;> rcases hr with rfl | rfl <;> decide +kernel

end Crystal.Paths
