-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Contacts

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Layers
open Edge

def flag (K : Cut) (x : Point) : ℝ := if K.cubic x then 1 else 0
def diff (K : Cut) (f : Point → ℝ) (x : Point) := ∑ y ∈ K.nbr x, (f y - f x)
def across (K : Cut) : ℝ :=
  (∑ e ∈ edges K, if K.cubic e.1 ≠ K.cubic e.2 then (1:ℝ) else 0) / 2

def bounded (K : Cut) (f : Point → ℝ) : Prop :=
  (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x j, f (x+K.Z.shift j) = f x

variable {K : Cut} {C : Charts} {X : Periodic}

theorem binary (h : K.valid C X) : bounded K (flag K) := by
  constructor
  · intro x
    unfold flag
    split <;> simp
  · intro x j
    simp only [flag,(h.2.2.2.2.2.2.2.1 x j).2]

theorem flux (h : K.valid C X) {f : Point → ℝ} (hf : bounded K f) :
    ∑ x ∈ K.Z.reps, diff K f x = 0 := by
  have b := balance h f hf.2
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,edges,Finset.sum_sigma] at b
  exact b

theorem diff_bound (h : K.valid C X) {f : Point → ℝ} (hf : bounded K f)
    (x : Point) (hx : x ∈ K.Z.reps) : |diff K f x| ≤ 12 := by
  have degree := h.2.2.2.2.2.2.2.2.2.1 x (Copies.rep hx)
  have weight (y : Point) (_ : y ∈ K.nbr x) : |f y - f x| ≤ 1 := by
    obtain ⟨l,r⟩ := hf.1 x
    obtain ⟨a,b⟩ := hf.1 y
    rw [abs_le]
    constructor <;> linarith only [l,r,a,b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum weight).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast degree

theorem exceptionBound {u : Point → ℝ} (cost : ∀ x ∈ K.Z.reps, |u x| ≤ 12) :
    |∑ x ∈ K.exceptional, u x| ≤ 12 * K.bad := by
  have pointwise : ∀ x ∈ K.exceptional, |u x| ≤ 12 :=
    fun x hx => cost x (Finset.mem_filter.mp hx).1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum pointwise).trans ?_)
  simp [Cut.bad,mul_comm]

theorem flux_regular (h : K.valid C X) {f : Point → ℝ} (hf : bounded K f) :
    |∑ x ∈ K.regular, diff K f x| ≤ 12 * K.bad := by
  have rhs := exceptionBound (diff_bound h hf)
  have eq : ∑ x ∈ K.regular, diff K f x = -∑ x ∈ K.exceptional, diff K f x :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_filter_add_sum_filter_not K.Z.reps
      (· ∈ K.G) (diff K f)).trans (flux h hf))
  rwa [eq,abs_neg]

/-- On the full graph the directed sum of f times its graph Laplacian
is the negative of the number of unoriented disagreeing contacts. -/
theorem dirichlet (h : K.valid C X) :
    (∑ x ∈ K.Z.reps, flag K x * diff K (flag K) x) = -across K := by
  have edge (e : Pair) (_ : e ∈ edges K) :
      2*(flag K e.1 * (flag K e.2 - flag K e.1)) =
      (flag K e.2 - flag K e.1) -
        (if K.cubic e.1 ≠ K.cubic e.2 then (1:ℝ) else 0) := by
    unfold flag
    cases K.cubic e.1 <;> cases K.cubic e.2 <;> norm_num
  have total := Finset.sum_congr rfl edge
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    balance h _ (binary h).2,sub_self] at total
  have eq : (∑ e ∈ edges K, flag K e.1 * (flag K e.2 - flag K e.1)) =
      ∑ x ∈ K.Z.reps, flag K x * diff K (flag K) x := by
    rw [edges,Finset.sum_sigma]
    simp only [diff,Finset.mul_sum]
  rw [eq] at total
  unfold across
  linarith only [total]

def indicator (K : Cut) (x : Point) : ℝ := if x ∈ K.G then 0 else 1

theorem boundary_edges (h : K.valid C X) :
    0 ≤ across K - K.M ∧ across K - K.M ≤ 12*K.bad := by
  let price : Pair → ℝ := fun e => (if K.cubic e.1 ≠ K.cubic e.2 then (1:ℝ) else 0) -
    (if K.unlike e.1 e.2 then 1 else 0)
  have point (e : Pair) : 0 ≤ price e ∧ price e ≤ indicator K e.1 + indicator K e.2 := by
    unfold price indicator Cut.unlike
    by_cases h₁ : e.1 ∈ K.G <;> by_cases h₂ : e.2 ∈ K.G <;>
      by_cases h₃ : K.cubic e.1 = K.cubic e.2 <;> simp [h₁,h₂,h₃]
  have cost : ∑ e ∈ edges K, price e = 2*(across K - K.M) := by
    unfold price across Cut.M
    rw [Finset.sum_sub_distrib,edges,Finset.sum_sigma,Finset.sum_sigma]
    ring
  have same := balance h (indicator K) (by
    intro x j
    simp only [indicator,(h.2.2.2.2.2.2.2.1 x j).1])
  have card : ∑ e ∈ edges K, indicator K e.1 ≤ 12 * K.bad := by
    rw [edges,Finset.sum_sigma,Cut.bad,Cut.exceptional,← Finset.sum_boole,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    change (∑ _ ∈ K.nbr x, indicator K x) ≤ _
    rw [Finset.sum_const,nsmul_eq_mul]
    by_cases hx' : x ∈ K.G
    · simp [indicator,hx']
    · simp only [indicator,hx',not_false_eq_true,ite_false,ite_true,mul_one]
      exact_mod_cast h.2.2.2.2.2.2.2.2.2.1 x (Copies.rep hx)
  have upper := Finset.sum_le_sum (s := edges K) fun e _ => (point e).2
  rw [cost,Finset.sum_add_distrib,same] at upper
  have lower := Finset.sum_nonneg (s := edges K) fun e _ => (point e).1
  rw [cost] at lower
  constructor <;> linarith only [upper,card,lower]

theorem regular_dirichlet (h : K.valid C X) :
    |(∑ x ∈ K.regular, flag K x * diff K (flag K) x) + K.M| ≤ 24*K.bad := by
  have err := exceptionBound (K := K) (u := fun x => flag K x * diff K (flag K) x) (by
    intro x hx
    have d := diff_bound h (binary h) x hx
    cases hflag : K.cubic x
    · simp [flag,hflag]
    · simpa only [flag,hflag,ite_true,one_mul] using d)
  have total := dirichlet h
  rw [← Finset.sum_filter_add_sum_filter_not K.Z.reps (· ∈ K.G)] at total
  obtain ⟨lo,hi⟩ := boundary_edges h
  rw [abs_le] at err ⊢
  unfold Cut.regular Cut.exceptional at *
  constructor <;> linarith only [err.1,err.2,lo,hi,total]

/-- Fractions of aligned layer pairs obtained from the intrinsic graph.
The profile on the collar needs only be periodic and bounded. -/
def profile (K : Cut) (h : Point → ℝ) : Prop :=
  bounded K h ∧ ∀ x ∈ K.G, h x = flag K x + flag K x * diff K (flag K) x / 6

def idealDifference (K : Cut) (h : Point → ℝ) (D W : ℝ) (x : Point) :=
  D * ((flag K x + diff K (flag K) x / 6) - flag K x) +
    W * ((h x + diff K h x / 3) - flag K x)

/-- Surface error in the contact identity. It vanishes identically when
there are no exceptional vertices even for a spatially varying layer axis. -/
theorem identity (h : K.valid C X) (D W : ℝ) {g : Point → ℝ} (hg : profile K g) :
    |(∑ x ∈ K.regular, idealDifference K g D W x) + W/6*K.M| ≤
      (2*|D| + 8*|W|)*K.bad := by
  let F := ∑ x ∈ K.regular, diff K (flag K) x
  let G := ∑ x ∈ K.regular, diff K g x
  let Q := ∑ x ∈ K.regular, flag K x * diff K (flag K) x
  have expansion : (∑ x ∈ K.regular, idealDifference K g D W x) + W/6*K.M =
      D * F / 6 + W * (Q + K.M) / 6 + W * G / 3 := by
    have term (x) (hx : x ∈ K.regular) : idealDifference K g D W x =
        D * diff K (flag K) x / 6 + W * (flag K x * diff K (flag K) x) / 6 +
          W * diff K g x / 3 := by
      rw [idealDifference,hg.2 x (Finset.mem_filter.mp hx).2]
      ring
    rw [Finset.sum_congr rfl term]
    simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,F,Q,G]
    ring
  have ef := mul_le_mul_of_nonneg_left (flux_regular h (binary h)) (abs_nonneg D)
  have eg := mul_le_mul_of_nonneg_left (flux_regular h hg.1) (abs_nonneg W)
  have eq := mul_le_mul_of_nonneg_left (regular_dirichlet h) (abs_nonneg W)
  rw [expansion]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),
    abs_of_pos (by norm_num : (0:ℝ)<3),F,Q,G]
  linarith only [ef,eg,eq]

end Layers

end Crystal
