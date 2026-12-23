-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! The first-order balance of contacts, diagonals and volume on a stacking. -/

@[expose] public section
noncomputable section
open Real Finset
namespace Crystal.Branch

/-- If every contact is an edge of exactly two cells of a family, then summing an edge function
over the edges of all cells counts every contact twice. -/
theorem sum_cells_eq {Ed Ct : Type*} [DecidableEq Ed] (E : Finset Ed) (T : Finset Ct)
    (ed : Ct → Finset Ed) (dl : Ed → ℝ) (h0 : ∀ e ∉ E, dl e = 0)
    (ht : ∀ e ∈ E, (T.filter (e ∈ ed ·)).card = 2) :
    ∑ C ∈ T, ∑ e ∈ ed C, dl e = 2*∑ e ∈ E, dl e := by
  have h1 (C : Ct) : ∑ e ∈ ed C, dl e = ∑ e ∈ E, if e ∈ ed C then dl e else 0 := by
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_subset Finset.inter_subset_right fun e he hn ↦ h0 e fun hE ↦ ?_).symm
    exact hn (Finset.mem_inter.2 ⟨hE, he⟩)
  rw [Finset.sum_congr rfl fun C _ ↦ h1 C, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, ht e he, nsmul_eq_mul]
  norm_num

/-- The balance of the first variation on every stacking. The three terms are the contacts, the
octahedral diagonals, and the volume of the tetrahedra and octahedra. -/
theorem balance_stacking {Ed Ct : Type*} [DecidableEq Ed] {W1 WR P : ℝ} (E : Finset Ed)
    (Te Oc : Finset Ct) (ed : Ct → Finset Ed) (dl : Ed → ℝ) (h0 : ∀ e ∉ E, dl e = 0)
    (ht : ∀ e ∈ E, (Te.filter (e ∈ ed ·)).card = 2)
    (ho : ∀ e ∈ E, (Oc.filter (e ∈ ed ·)).card = 2) (hb : W1 + √2/2*WR + 1/√2/2*P = 0) :
    W1*∑ e ∈ E, dl e + WR*(√2/4)*∑ C ∈ Oc, ∑ e ∈ ed C, dl e + P*(3*(√2/12)/6*∑ C ∈ Te,
      ∑ e ∈ ed C, dl e + 3*(√2/3)/12*∑ C ∈ Oc, ∑ e ∈ ed C, dl e) = 0 := by
  rw [sum_cells_eq E Te ed dl h0 ht, sum_cells_eq E Oc ed dl h0 ho]
  have h2 : 1/√2 = √2/2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2] at hb
  linear_combination (∑ e ∈ E, dl e)*hb

end Crystal.Branch
