-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.CellLabels
public import Crystal.Paths.LongPairs
public import Crystal.Paths.InputsSym
public import Crystal.Tail.PureBall

/-! The coefficients of the first variation of the truncated residual in a pure crystal. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Lin Adz Feas mem_EP)

/-! ### The part of one cell -/

section
variable {ι : Type*} {lt : ι → ι → Prop} [Fintype (Ed lt)]

/-- The partial derivatives of a function of the edge lengths of a labelled cell, as coefficients of
ordered pairs of labels. -/
def edgeC (lt : ι → ι → Prop) [Fintype (Ed lt)] (D : (Ed lt → ℝ) →L[ℝ] ℝ) (σ : ι → Ix)
    (p : Ix × Ix) : ℝ :=
  ∑ e : Ed lt, D (Pi.single e 1)*
    ((if p = (σ e.1.1, σ e.1.2) then 1 else 0) + (if p = (σ e.1.2, σ e.1.1) then 1 else 0))/2

theorem edgeC_swap (D : (Ed lt → ℝ) →L[ℝ] ℝ) (σ : ι → Ix) (k l : Ix) :
    edgeC lt D σ (k,l) = edgeC lt D σ (l,k) := by
  unfold edgeC
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : ∀ u v : Ix, ((k,l) = (u,v)) = ((l,k) = (v,u)) := fun u v => by
    simp only [Prod.mk.injEq, eq_iff_iff]; tauto
  simp only [h]
  ring

theorem edgeC_perm (D : (Ed lt → ℝ) →L[ℝ] ℝ) (σ : ι → Ix) (π : Equiv.Perm Ix) (k l : Ix) :
    edgeC lt D (π ∘ σ) (π k, π l) = edgeC lt D σ (k,l) := by
  unfold edgeC
  simp only [Function.comp_apply, Prod.mk.injEq, π.injective.eq_iff]

theorem edgeC_support {D : (Ed lt → ℝ) →L[ℝ] ℝ} {σ : ι → Ix} {S : Finset (Ix × Ix)}
    (h1 : ∀ e : Ed lt, (σ e.1.1, σ e.1.2) ∈ S) (h2 : ∀ e : Ed lt, (σ e.1.2, σ e.1.1) ∈ S)
    {p : Ix × Ix} (hp : p ∉ S) : edgeC lt D σ p = 0 := by
  unfold edgeC
  refine Finset.sum_eq_zero fun e _ => ?_
  have n1 : ¬ p = (σ e.1.1, σ e.1.2) := fun h => hp (by rw [h]; exact h1 e)
  have n2 : ¬ p = (σ e.1.2, σ e.1.1) := fun h => hp (by rw [h]; exact h2 e)
  rw [ite_eq_right n1, ite_eq_right n2]
  ring

/-- The coefficients of a cell applied to a symmetric function of two labels. -/
theorem sum_edgeC (D : (Ed lt → ℝ) →L[ℝ] ℝ) {σ : ι → Ix} {S : Finset (Ix × Ix)}
    (h1 : ∀ e : Ed lt, (σ e.1.1, σ e.1.2) ∈ S) (h2 : ∀ e : Ed lt, (σ e.1.2, σ e.1.1) ∈ S)
    {δ : Ix → Ix → ℝ} (hδ : ∀ k l, δ k l = δ l k) :
    ∑ p ∈ S, edgeC lt D σ p*δ p.1 p.2 = D fun e => δ (σ e.1.1) (σ e.1.2) := by
  have key : (D fun e => δ (σ e.1.1) (σ e.1.2))
      = ∑ e : Ed lt, D (Pi.single e 1)*δ (σ e.1.1) (σ e.1.2) := by
    rw [apply_eq_sum_partial]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr!
  rw [key]
  unfold edgeC
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have e1 : ∀ p : Ix × Ix, D (Pi.single e 1)*
      ((if p = (σ e.1.1, σ e.1.2) then 1 else 0) + (if p = (σ e.1.2, σ e.1.1) then 1 else 0))/2
        * δ p.1 p.2 = D (Pi.single e 1)/2*((if p = (σ e.1.1, σ e.1.2) then δ p.1 p.2 else 0)
          + (if p = (σ e.1.2, σ e.1.1) then δ p.1 p.2 else 0)) := fun p => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun p _ => e1 p, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq' S, Finset.sum_ite_eq' S, ite_eq_left (h1 e), ite_eq_left (h2 e),
    hδ (σ e.1.2)]
  ring

end

/-! ### The coefficients -/

/-- The coefficients of the first variation of the truncated residual at the label `x`: the
contacts, the tetrahedra, the octahedra, and the remaining pairs, whose lengths are expressed by the
contact lengths with the coefficients `β`. -/
def aNear (W : ℝ → ℝ) (P : ℝ) (q : Cr) (z : ℝ × ℝ) (β : Ix → Ix → Ix → Ix → ℝ) (x k l : Ix) : ℝ :=
  (if dsq3 q k l = 3 then (deriv W (dz q z k l) - deriv W 1)*
    ((if k = x then 1 else 0) + (if l = x then 1 else 0))/4 else 0)
  + (∑ σ ∈ fs (Labs (off q) MT x), edgeC tetLt (fderiv ℝ (DT P) (len tetLt (pt q z ∘ σ))) σ (k,l))
      /(4*symN MT)
  + (∑ σ ∈ fs (Labs (off q) MO x), edgeC octLt (fderiv ℝ (DO W P) (len octLt (pt q z ∘ σ))) σ
      (k,l))/(6*symN MO)
  + 1/2*∑ y ∈ fs (farIx (off q) x), deriv (W0 W) (dz q z x y)*β x y k l

variable {q : Cr} {z : ℝ × ℝ} {W : ℝ → ℝ} {P K : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {m : ℕ} {x k l : Ix}

seal B

theorem mem_ball_two (h : dsq3 q x k ≤ 6) (hm : 2 ≤ m) : k ∈ B q x m :=
  Paths.B_mono q x hm (by
    have := Paths.mem_B_add_two (q := q) (x := x) (n := 0) (Paths.self_mem_B q x 0) h
    simpa using this)

theorem tet_edge (e : Ed tetLt) : MT e.1.1 e.1.2 = 3 ∧ MT e.1.2 e.1.1 = 3 := by
  have h := ne_of_lt e.2
  exact ⟨ite_eq_right h, ite_eq_right h.symm⟩

theorem oct_edge (e : Ed octLt) : MO e.1.1 e.1.2 = 3 ∧ MO e.1.2 e.1.1 = 3 := by
  have h : e.1.1.1 ≠ e.1.2.1 := ne_of_lt e.2
  have h' : e.1.1 ≠ e.1.2 := fun h' => h (by rw [h'])
  exact ⟨by rw [MO, ite_eq_right h', ite_eq_right h],
    by rw [MO, ite_eq_right h'.symm, ite_eq_right h.symm]⟩

/-- The edges of a labelled cell at `x` lie in the graph ball around `x`. -/
theorem labs_EP {ι : Type*} [Fintype ι] {M : ι → ι → ℤ} (hM : ∀ i j, M i j ≤ 6) {σ : ι → Ix}
    (hσ : σ ∈ Labs (off q) M x) (hm : 2 ≤ m) {i j : ι} (hij : M i j = 3) :
    (σ i, σ j) ∈ EP q x m := by
  refine mem_EP.2 ⟨⟨mem_ball_two ?_ hm, mem_ball_two ?_ hm⟩, ?_⟩
  · rw [dsq3_eq_q3]; exact labs_le hM hσ i
  · rw [dsq3_eq_q3]; exact labs_le hM hσ j
  · rw [dsq3_eq_q3, hσ.1, hij]

theorem dz_comm (q : Cr) (z : ℝ × ℝ) (k l : Ix) : dz q z k l = dz q z l k := dist_comm _ _

/-- The coefficients of the far pairs come from arrays that represent the first variation. -/
def FarFeas (q : Cr) (z : ℝ × ℝ) (m : ℕ) (K : ℝ) (β : Ix → Ix → Ix → Ix → ℝ) : Prop :=
  ∀ x, ∀ y ∈ farIx (off q) x, Feas q z m K x y (β x y)

theorem aNear_supp (hβ : FarFeas q z m K β) (hm : 2 ≤ m) (h : (k,l) ∉ EP q x m) :
    aNear W P q z β x k l = 0 := by
  have t1 : (if dsq3 q k l = 3 then (deriv W (dz q z k l) - deriv W 1)*
      ((if k = x then 1 else 0) + (if l = x then 1 else 0))/4 else 0) = 0 := by
    by_cases h1 : dsq3 q k l = 3
    · have h1' : dsq3 q l k = 3 := by rw [Paths.dsq3_comm]; exact h1
      have hk : ¬ k = x := fun e => h (by
        rw [← e]
        exact mem_EP.2 ⟨⟨Paths.self_mem_B q k m, mem_ball_two (h1.le.trans (by norm_num)) hm⟩, h1⟩)
      have hl : ¬ l = x := fun e => h (by
        rw [← e]
        exact mem_EP.2 ⟨⟨mem_ball_two (h1'.le.trans (by norm_num)) hm, Paths.self_mem_B q l m⟩, h1⟩)
      rw [ite_eq_left h1, ite_eq_right hk, ite_eq_right hl]
      ring
    · exact ite_eq_right h1
  have t2 : ∀ σ ∈ fs (Labs (off q) MT x),
      edgeC tetLt (fderiv ℝ (DT P) (len tetLt (pt q z ∘ σ))) σ (k,l) = 0 := fun σ hσ => by
    rw [mem_fs (labs_finite (isWord_off q) MT_le x)] at hσ
    exact edgeC_support (fun e => labs_EP MT_le hσ hm (tet_edge e).1)
      (fun e => labs_EP MT_le hσ hm (tet_edge e).2) h
  have t3 : ∀ σ ∈ fs (Labs (off q) MO x),
      edgeC octLt (fderiv ℝ (DO W P) (len octLt (pt q z ∘ σ))) σ (k,l) = 0 := fun σ hσ => by
    rw [mem_fs (labs_finite (isWord_off q) MO_le x)] at hσ
    exact edgeC_support (fun e => labs_EP MO_le hσ hm (oct_edge e).1)
      (fun e => labs_EP MO_le hσ hm (oct_edge e).2) h
  have t4 : ∀ y ∈ fs (farIx (off q) x), deriv (W0 W) (dz q z x y)*β x y k l = 0 := fun y hy => by
    rw [mem_fs (farIx_finite (isWord_off q) x)] at hy
    rw [(hβ x y hy).supp k l h, mul_zero]
  rw [aNear, t1, Finset.sum_eq_zero t2, Finset.sum_eq_zero t3, Finset.sum_eq_zero t4]
  ring

theorem aNear_symm (hβ : ∀ x y k l, β x y k l = β x y l k) :
    aNear W P q z β x k l = aNear W P q z β x l k := by
  unfold aNear
  congr 1
  · congr 1
    · congr 1
      · rw [Paths.dsq3_comm q k l, dz_comm q z k l,
          add_comm (if k = x then (1:ℝ) else 0)]
      · simp only [edgeC_swap _ _ k l]
    · simp only [edgeC_swap _ _ k l]
  · simp only [hβ x _ k l]

/-- The space group permutes the labelled cells. -/
theorem sum_labs_sym {ι : Type*} [Fintype ι] {M : ι → ι → ℤ} (hM : ∀ i j, M i j ≤ 6)
    {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) (x : Ix) (f : (ι → Ix) → ℝ) :
    ∑ σ ∈ fs (Labs (off q) M (π x)), f σ = ∑ σ ∈ fs (Labs (off q) M x), f (π ∘ σ) := by
  have hf := fun x => labs_finite (isWord_off q) hM x
  symm
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl ι) π) (fun σ => ?_) fun σ _ => rfl
  rw [mem_fs (hf x), mem_fs (hf (π x))]
  have h : ∀ i, (Equiv.arrowCongr (Equiv.refl ι) π) σ i = π (σ i) := fun i => rfl
  simp only [Labs, mem_ofPred_eq, h, ← dsq3_eq_q3, Paths.dsq3_sym hπ, π.injective.eq_iff]

theorem near_dz_perm (hz : Adz q (1/1000) z) {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) (k l : Ix) :
    dz q z (π k) (π l) = dz q z k l := Paths.dist_sym hz hπ k l

theorem aNear_equi (hz : Adz q (1/1000) z)
    (hβ : ∀ π ∈ Sym q, ∀ x y k l, β (π x) (π y) (π k) (π l) = β x y k l)
    {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) :
    aNear W P q z β (π x) (π k) (π l) = aNear W P q z β x k l := by
  have hlen : ∀ {ι : Type} (lt : ι → ι → Prop) [Fintype (Ed lt)] (σ : ι → Ix),
      len lt (pt q z ∘ (π ∘ σ)) = len lt (pt q z ∘ σ) := fun lt _ σ => by
    funext e
    exact near_dz_perm hz hπ _ _
  unfold aNear
  congr 1
  · congr 1
    · congr 1
      · simp only [Paths.dsq3_sym hπ, near_dz_perm hz hπ, π.injective.eq_iff]
      · rw [sum_labs_sym MT_le hπ]
        simp only [edgeC_perm, hlen]
    · rw [sum_labs_sym MO_le hπ]
      simp only [edgeC_perm, hlen]
  · congr 1
    symm
    refine Finset.sum_equiv π (fun y => ?_) fun y _ => ?_
    · rw [mem_fs (farIx_finite (isWord_off q) _), mem_fs (farIx_finite (isWord_off q) _)]
      simp only [farIx, mem_ofPred_eq, ← dsq3_eq_q3, Paths.dsq3_sym hπ]
    · rw [near_dz_perm hz hπ, hβ π hπ]

/-! ### The linear functional -/

/-- The coefficients applied to a symmetric function of the contacts. -/
theorem sum_aNear (hm : 2 ≤ m) {δ : Ix → Ix → ℝ}
    (hδ : ∀ k l, δ k l = δ l k) (x : Ix) :
    ∑ e ∈ EP q x m, aNear W P q z β x e.1 e.2*δ e.1 e.2
      = 1/2*∑ k ∈ fs (ctIx (off q) x), (deriv W (dz q z x k) - deriv W 1)*δ x k
        + (∑ σ ∈ fs (Labs (off q) MT x), fderiv ℝ (DT P) (len tetLt (pt q z ∘ σ))
            fun e => δ (σ e.1.1) (σ e.1.2))/(4*symN MT)
        + (∑ σ ∈ fs (Labs (off q) MO x), fderiv ℝ (DO W P) (len octLt (pt q z ∘ σ))
            fun e => δ (σ e.1.1) (σ e.1.2))/(6*symN MO)
        + 1/2*∑ y ∈ fs (farIx (off q) x), deriv (W0 W) (dz q z x y)
            *∑ e ∈ EP q x m, β x y e.1 e.2*δ e.1 e.2 := by
  unfold aNear
  simp only [add_mul, Finset.sum_add_distrib]
  have hcf := ctIx_finite (isWord_off q) x
  congr 1
  · congr 1
    · congr 1
      · -- the contacts
        have hin : ∀ k ∈ fs (ctIx (off q) x), (x,k) ∈ EP q x m ∧ (k,x) ∈ EP q x m := fun k hk => by
          rw [mem_fs hcf] at hk
          have h1 : dsq3 q x k = 3 := by rw [dsq3_eq_q3]; exact hk
          have h2 := mem_ball_two (m := m) (show dsq3 q x k ≤ 6 by omega) hm
          exact ⟨mem_EP.2 ⟨⟨Paths.self_mem_B q x m, h2⟩, h1⟩,
            mem_EP.2 ⟨⟨h2, Paths.self_mem_B q x m⟩, by rw [Paths.dsq3_comm]; exact h1⟩⟩
        set g : Ix → Ix → ℝ := fun k l => (deriv W (dz q z k l) - deriv W 1)*δ k l with hg
        have hgs : ∀ k l, g k l = g l k := fun k l => by
          change (deriv W (dz q z k l) - deriv W 1)*δ k l = (deriv W (dz q z l k) - deriv W 1)*δ l k
          rw [dz_comm q z k l, hδ k l]
        have e1 : ∀ e ∈ EP q x m, (if dsq3 q e.1 e.2 = 3 then
            (deriv W (dz q z e.1 e.2) - deriv W 1)*
              ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0))/4 else 0)*δ e.1 e.2
            = (if e.1 = x then g e.1 e.2 else 0)/4 + (if e.2 = x then g e.1 e.2 else 0)/4 :=
          fun e he => by
            rw [ite_eq_left (mem_EP.1 he).2]
            split_ifs <;> (try simp only [hg]) <;> ring
        rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.sum_filter, ← Finset.sum_filter]
        have e2 : ∑ e ∈ (EP q x m).filter (fun e => e.1 = x), g e.1 e.2
            = ∑ k ∈ fs (ctIx (off q) x), g x k := by
          symm
          refine Finset.sum_bij (fun k _ => (x,k)) (fun k hk => ?_) (fun k _ l _ h => ?_)
            (fun e he => ?_) fun k _ => rfl
          · exact Finset.mem_filter.2 ⟨(hin k hk).1, rfl⟩
          · exact (Prod.ext_iff.1 h).2
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
            refine ⟨e.2, ?_, by rw [← h2]⟩
            rw [mem_fs hcf]
            change q3 (off q) x e.2 = 3
            rw [← dsq3_eq_q3, ← h2]
            exact (mem_EP.1 h1).2
        have e3 : ∑ e ∈ (EP q x m).filter (fun e => e.2 = x), g e.1 e.2
            = ∑ k ∈ fs (ctIx (off q) x), g x k := by
          symm
          refine Finset.sum_bij (fun k _ => (k,x)) (fun k hk => ?_) (fun k _ l _ h => ?_)
            (fun e he => ?_) fun k _ => hgs x k
          · exact Finset.mem_filter.2 ⟨(hin k hk).2, rfl⟩
          · exact (Prod.ext_iff.1 h).1
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
            refine ⟨e.1, ?_, by rw [← h2]⟩
            rw [mem_fs hcf]
            change q3 (off q) x e.1 = 3
            rw [← dsq3_eq_q3, Paths.dsq3_comm, ← h2]
            exact (mem_EP.1 h1).2
        rw [e2, e3]
        ring
      · rw [Finset.sum_congr rfl fun e _ => by rw [div_mul_eq_mul_div, Finset.sum_mul],
          ← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [mem_fs (labs_finite (isWord_off q) MT_le x)] at hσ
        exact sum_edgeC _ (fun e => labs_EP MT_le hσ hm (tet_edge e).1)
          (fun e => labs_EP MT_le hσ hm (tet_edge e).2) hδ
    · rw [Finset.sum_congr rfl fun e _ => by rw [div_mul_eq_mul_div, Finset.sum_mul],
        ← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [mem_fs (labs_finite (isWord_off q) MO_le x)] at hσ
      exact sum_edgeC _ (fun e => labs_EP MO_le hσ hm (oct_edge e).1)
        (fun e => labs_EP MO_le hσ hm (oct_edge e).2) hδ
  · rw [Finset.mul_sum, Finset.sum_congr rfl fun e _ => by rw [mul_assoc, Finset.sum_mul],
      ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

end Crystal.Tail
