-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Symmetry
public import Crystal.Cells.InnerProducts

/-! A criterion for elements of the space group of a pure crystal, and its transitivity on the
labels. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {k l : Ix}

/-! ### Permutations that preserve the integer form -/

@[simp] theorem off_origin (q : Cr) : off q 0 = 0 := by cases q <;> simp [off]

@[simp] theorem pt_origin (q : Cr) (z : ℝ × ℝ) : pt q z 0 = 0 := by
  ext i
  fin_cases i <;> simp [pt]

theorem layer_height_pos (h : z.1 ^ 2 < 3 * z.2 ^ 2) : 0 < hcpH z := Real.sqrt_pos.mpr (by linarith)

/-- The points of a pure crystal span space. -/
theorem span_pt (q : Cr) (h1 : 0 < z.1) (h2 : z.1 ^ 2 < 3 * z.2 ^ 2) :
    Submodule.span ℝ (range (pt q z)) = ⊤ := by
  have h3 := (layer_height_pos h2).ne'
  have p3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [eq_top_iff]
  intro x _
  have mem : ∀ k, pt q z k ∈ Submodule.span ℝ (range (pt q z)) := fun k =>
    Submodule.subset_span ⟨k, rfl⟩
  have o1 : off q 1 = 1 := by cases q <;> simp [off]
  have e : x = ((x 0 - (x 1 / (√3 / 2) - x 2 / hcpH z * z.1 / 3) / 2
        - x 2 / hcpH z * z.1 / 2) / z.1) • pt q z (1, 0, 0)
      + ((x 1 / (√3 / 2) - x 2 / hcpH z * z.1 / 3) / z.1) • pt q z (0, 1, 0)
      + (x 2 / hcpH z) • pt q z (0, 0, 1) := by
    ext i
    fin_cases i
    · simp [pt, o1]
      field_simp
      ring
    · simp [pt, o1]
      field_simp
      ring
    · simp [pt]
      field_simp
  rw [e]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (mem _)) (Submodule.smul_mem _ _ (mem _)))
    (Submodule.smul_mem _ _ (mem _))

/-- The inner product of two difference vectors in terms of three distances. -/
theorem inner_sub_eq_dist (a b o : E3) :
    inner ℝ (a - o) (b - o) = (dist a o ^ 2 + dist b o ^ 2 - dist a b ^ 2) / 2 := by
  have h := norm_sub_sq_real (a - o) (b - o)
  rw [sub_sub_sub_cancel_right] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

/-- A permutation that preserves the integer form belongs to the space group; in the hexagonal
crystal it also has to preserve the distances of layers. -/
theorem mem_sym_of {π : Equiv.Perm Ix} (h1 : ∀ k l, dsq3 q (π k) (π l) = dsq3 q k l)
    (h2 : q = .H → ∀ k l, ((π l).2.2 - (π k).2.2) ^ 2 = (l.2.2 - k.2.2) ^ 2) : π ∈ Sym q := by
  intro z z1 z2 z3
  have hd : ∀ k l, dist (pt q z (π k)) (pt q z (π l)) = dist (pt q z k) (pt q z l) := by
    intro k l
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_pt_of_le z2.le, dist_sq_pt_of_le z2.le, h1]
    cases q
    · rw [← z3 rfl]; ring
    · have h : (((π l).2.2 : ℝ) - (π k).2.2) ^ 2 = ((l.2.2 : ℝ) - k.2.2) ^ 2 := by
        exact_mod_cast h2 rfl k l
      rw [h]
  obtain ⟨R, hR⟩ := Cells.gram_isometry (pt q z) (fun k => pt q z (π k) - pt q z (π 0))
    (fun k l => by
      rw [inner_sub_eq_dist, hd, hd, hd, ← inner_sub_eq_dist, pt_origin, sub_zero, sub_zero])
    (span_pt q z1 z2)
  refine ⟨R.toIsometryEquiv.trans (IsometryEquiv.addRight (pt q z (π 0))), fun k => ?_⟩
  change R (pt q z k) + pt q z (π 0) = _
  rw [hR, sub_add_cancel]

/-- The space group acts transitively on the labels. -/
theorem exists_sym_zero (q : Cr) (a : Ix) : ∃ π ∈ Sym q, π 0 = a := by
  by_cases h : q = .F ∨ Even a.2.2
  · refine ⟨Equiv.addLeft a, mem_sym_of (fun k l => ?_) (fun _ k l => ?_), add_zero a⟩
    · rcases h with rfl | h
      · simp only [dsq3, off, Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add]; ring
      · exact dsq3_shift q h k l
    · simp only [Equiv.coe_addLeft, Prod.snd_add]; ring
  · push Not at h
    obtain ⟨hq, ha⟩ := h
    obtain rfl : q = .H := by cases q; exacts [absurd rfl hq, rfl]
    have ho : ∀ j : ℤ, off .H (a.2.2 - j) = 1 - off .H j := fun j => by
      simp only [off, Int.even_sub, ha, false_iff]
      split_ifs <;> simp_all
    refine ⟨Equiv.subLeft a, mem_sym_of (fun k l => ?_) (fun _ k l => ?_), sub_zero a⟩
    · simp only [dsq3, Equiv.subLeft_apply, Prod.fst_sub, Prod.snd_sub, ho]; ring
    · simp only [Equiv.subLeft_apply, Prod.snd_sub]; ring

theorem near_zero (h : dsq3 q 0 k ≤ 6) : k ∈ nearBox := by simpa using sub_mem_nearBox h

/-- A map that preserves the integer form is injective. -/
theorem injective_of_dsq3 {f : Ix → Ix} (h : ∀ k l, dsq3 q (f k) (f l) = dsq3 q k l) :
    Function.Injective f := fun k l hkl => by
  rw [← dsq3_eq_zero_iff (q := q), ← h, hkl, dsq3_self]

end Crystal.Paths
