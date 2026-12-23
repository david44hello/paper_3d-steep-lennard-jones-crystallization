-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Paths.Compatibility
public import Crystal.Paths.Coefficients

/-! Sums with invariant coefficients over a labelled ball depend only on the image of the centre,
not on the labelling. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {z : ℝ × ℝ} {τ CS E K : ℝ} {Z : Set E3} {m n : ℕ} {i i' : Ix}
  {Ψ Ψ' : Ix → E3} {a : Ix → Ix → Ix → ℝ}

/-- A labelling with a given strain bound is also one with every larger bound. -/
theorem IsLab_mono {E' : ℝ} (hE : E ≤ E') (h : IsLab q z Z τ E i n Ψ) :
    IsLab q z Z τ E' i n Ψ := fun j hj => by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  exact ⟨ψ, ⟨hψ.mem, hψ.near, hψ.onto, fun k l h1 h2 h3 => (hψ.strain k l h1 h2 h3).trans hE⟩, he⟩

/-- Let `a` be invariant under the space group, and let two labellings of balls of radius `m` have
the same image of their centres. Then the sums over the contacts of the two balls, weighted with the
coefficients of the centre, agree for every function of two points. -/
theorem relabel_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] (hc : Ctx q z τ CS)
    (ha : ∀ π ∈ Sym q, ∀ x k l, a (π x) (π k) (π l) = a x k l)
    (h : IsLab q z Z τ E i m Ψ) (h' : IsLab q z Z τ E i' m Ψ') (he : Ψ i = Ψ' i')
    (f : E3 → E3 → M) :
    ∑ e ∈ EP q i m, a i e.1 e.2 • f (Ψ e.1) (Ψ e.2)
      = ∑ e ∈ EP q i' m, a i' e.1 e.2 • f (Ψ' e.1) (Ψ' e.2) := by
  obtain ⟨π, ⟨hπ, hπi, hs⟩, -⟩ := compat hc h h' he
  refine (Finset.sum_equiv (Equiv.prodCongr π π) (fun e => ?_) fun e he' => ?_).symm
  · rw [← hπi]; exact (mem_EP_sym hπ).symm
  · obtain ⟨⟨h1, h2⟩, -⟩ := mem_EP.mp he'
    have h3 := B_mono q i' m.le_succ h1
    have h4 := B_mono q i' m.le_succ h2
    rw [hs _ h3, hs _ h4, ← ha π hπ i' e.1 e.2, hπi]
    rfl

/-- The form for real functions and the coefficients `Coef`. -/
theorem relabel (hc : Ctx q z τ CS) (ha : Coef q m K a) (h : IsLab q z Z τ E i m Ψ)
    (h' : IsLab q z Z τ E i' m Ψ') (he : Ψ i = Ψ' i') (f : E3 → E3 → ℝ) :
    ∑ e ∈ EP q i m, a i e.1 e.2 * f (Ψ e.1) (Ψ e.2)
      = ∑ e ∈ EP q i' m, a i' e.1 e.2 * f (Ψ' e.1) (Ψ' e.2) := by
  simpa only [smul_eq_mul] using relabel_sum hc ha.equi h h' he f

end Crystal.Tail
