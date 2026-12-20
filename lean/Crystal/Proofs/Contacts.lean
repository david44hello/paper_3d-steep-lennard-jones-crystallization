-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Copies
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Edge
open Tiling
abbrev Pair := (Σ _ : Point, Point)
def edges (K : Cut) : Finset Pair := K.Z.reps.sigma K.nbr

variable {X : Periodic} {C : Charts} {K : Cut} {A : Model}

def reversed (K : Cut) (e r : Pair) : Prop :=
  ∃ v : L K.Z, r.1 + v.val = e.2 ∧ r.2 + v.val = e.1

theorem exists_reverse (h : K.valid C X) (e : Pair) (he : e ∈ edges K) :
    ∃ r ∈ edges K, reversed K e r := by
  obtain ⟨hx,hy⟩ := Finset.mem_sigma.mp he
  have contacts := h.2.2.2.2.2.2.2.2.1
  have hs := Copies.rep (X := K.Z) hx
  obtain ⟨hy',hne,hd⟩ := (contacts _ hs _).mp hy
  obtain ⟨y,hyrep,hshift⟩ := Copies.split hy'
  let v : L K.Z := ⟨e.2-y,hshift⟩
  have first : y+v.val = e.2 := add_sub_cancel _ _
  refine ⟨⟨y,e.1-v.val⟩, Finset.mem_sigma.mpr ⟨hyrep,?_⟩,v,first,sub_add_cancel _ _⟩
  apply (contacts _ (Copies.rep hyrep) _).mpr
  refine ⟨add_shift hs (-v),?_,?_⟩
  · intro eq
    apply hne
    have a : y = e.1 - v.val := eq
    rw [← first,a,sub_add_cancel]
  · have hdist : dist y (e.1-v.val) = dist e.1 e.2 := by
      rw [← dist_add_right y (e.1-v.val) v.val,first,sub_add_cancel,dist_comm]
    exact hdist.symm ▸ hd

theorem twice {e r u : Pair} (he : e ∈ edges K) (hu : u ∈ edges K)
    (h₁ : reversed K e r) (h₂ : reversed K r u) : u = e := by
  obtain ⟨v,hx,hy⟩ := h₁
  obtain ⟨w,hx',hy'⟩ := h₂
  have eq : e.1 - u.1 = w.val + v.val := by rw [← hy,← hx',add_assoc,add_sub_cancel_left]
  have e₁ := Copies.eq (X := K.Z) (Finset.mem_sigma.mp he).1
    (Finset.mem_sigma.mp hu).1 (by rw [eq]; exact (w+v).property)
  have e₂ : e.2 = u.2 := by
    rw [← hx,← hy',add_assoc,← eq,e₁,sub_self,add_zero]
  exact Sigma.ext e₁.symm (heq_of_eq e₂.symm)

/-- Moving an edge to the opposite representative preserves its labels,
even if its endpoint lies outside the original period cell. -/
theorem balance (h : K.valid C X) (w : Point → ℝ)
    (invariant : ∀ x j, w (x+K.Z.shift j) = w x) :
    (∑ e ∈ edges K, w e.2) = ∑ e ∈ edges K, w e.1 := by
  choose rev hrev hr using exists_reverse h
  have inv (e) (he : e ∈ edges K) : rev (rev e he) (hrev e he) = e :=
    twice he (hrev _ _) (hr _ _) (hr _ _)
  apply Finset.sum_bij' rev rev hrev hrev inv inv
  intro e he
  obtain ⟨v,hx,_⟩ := hr e he
  obtain ⟨j,hj⟩ := (shifts _ _).mp v.property
  rw [← hx,hj,invariant]

def cost (K : Cut) (A : Model) (x : Point) :=
  if x ∈ K.G then (if K.cubic x then A.gF else A.gH) - A.best else 0

theorem cost_nn (K : Cut) (A : Model) (x : Point) : 0 ≤ cost K A x := by
  unfold cost Model.best
  split
  · apply sub_nonneg.mpr
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  · exact le_rfl

theorem edge_price (K : Cut) (A : Model) (x y : Point) :
    |A.gF-A.gH| * (if K.unlike x y then 1 else 0) ≤ cost K A x + cost K A y := by
  split
  next h =>
    obtain ⟨hx,hy,ne⟩ := h
    unfold cost Model.best
    rw [ite_eq_left hx,ite_eq_left hy,mul_one]
    cases a : K.cubic x <;> cases b : K.cubic y <;> simp [a,b] at ne ⊢
    all_goals rcases le_total A.gF A.gH with h | h
    all_goals first
      | rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      | rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  next =>
    rw [mul_zero]
    exact add_nonneg (cost_nn _ _ _) (cost_nn _ _ _)

theorem twelve (h : K.valid C X) (A : Model) :
    ∑ e ∈ edges K, cost K A e.1 = 12 * K.gaps A := by
  rw [edges,Finset.sum_sigma,Cut.gaps,Cut.regular,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ K.G
  · have degree := (h.2.2.2.2.2.2.2.2.2.2.1 x hx).1
    change (∑ _ ∈ K.nbr x, cost K A x) = _
    rw [Finset.sum_const,degree,nsmul_eq_mul]
    simp [cost,hx]
  · simp [cost,hx]

theorem charge (h : K.valid C X) (A : Model) :
    |A.gF-A.gH| * K.M ≤ 12 * K.gaps A := by
  have eq := balance h (cost K A) (by
    intro x j
    obtain ⟨m,t⟩ := h.2.2.2.2.2.2.2.1 x j
    simp only [cost,m,t])
  have paid := Finset.sum_le_sum (s := edges K)
    fun (e : Pair) _ => edge_price K A e.1 e.2
  rw [Finset.sum_add_distrib,eq,twelve h,← Finset.mul_sum,edges,Finset.sum_sigma] at paid
  unfold Cut.M
  linarith only [paid]

end Edge

end Crystal
