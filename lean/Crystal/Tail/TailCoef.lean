-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.OneScale
public import Crystal.Tail.IndexTransport

/-! The coefficients of the dyadic pieces are symmetric and invariant under the space group, and
they are bounded in terms of the size of the piece. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {z : ℝ × ℝ} {τ CS C₁ C₂ c CL D K : ℝ} {β : Ix → Ix → Ix → Ix → ℝ}
  {m n : ℕ} {a a' : Ix → Ix → Ix → ℝ}

theorem dz_perm (hz : Adz q (1/1000) z) {g : Equiv.Perm Ix} (hg : g ∈ Sym q) (k l : Ix) :
    dz q z (g k) (g l) = dz q z k l := dist_sym hz hg k l

/-- Coefficients are bounded by their absolute sum. -/
theorem Coef.abs_le (ha : Coef q m K a) (x k l : Ix) : |a x k l| ≤ K := by
  by_cases h : (k, l) ∈ EP q x m
  · exact (Finset.single_le_sum (f := fun e : Ix × Ix => |a x e.1 e.2|)
      (fun e _ => abs_nonneg _) h).trans (ha.l1 x)
  · rw [ha.supp x k l h, abs_zero]
    exact (Finset.sum_nonneg fun e _ => abs_nonneg _).trans (ha.l1 x)

/-- A total coefficient is at most the number of labels of a graph ball times the bound for one
root. -/
theorem Coef.abs_alph_le (ha : Coef q m K a) (hm : 1 ≤ m) (k l : Ix) :
    |alph q m a k l| ≤ 741*(m:ℝ)^3*K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (ha.abs_le 0 0 0)
  calc |alph q m a k l| ≤ ∑ x ∈ B q k m, |a x k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ B q k m, K := Finset.sum_le_sum fun x _ => ha.abs_le x k l
    _ = (B q k m).card*K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_B_le q k hm) hK

/-- Sums of coefficients are coefficients. -/
theorem Coef.add {K' : ℝ} (ha : Coef q m K a) (ha' : Coef q m K' a') :
    Coef q m (K+K') fun x k l => a x k l + a' x k l where
  supp x k l h := by rw [ha.supp x k l h, ha'.supp x k l h, add_zero]
  symm x k l := by rw [ha.symm, ha'.symm]
  equi g hg x k l := by rw [ha.equi g hg, ha'.equi g hg]
  l1 x := by
    refine le_trans (Finset.sum_le_sum fun e _ => abs_add_le _ _) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (ha.l1 x) (ha'.l1 x)

theorem Coef.mono {K' : ℝ} (ha : Coef q m K a) (hK : K ≤ K') : Coef q m K' a :=
  ⟨ha.supp, ha.symm, ha.equi, fun x => (ha.l1 x).trans hK⟩

/-- The general form of coefficients built from the long pairs of a root: an invariant finite set
`J x` of partners, an invariant weight `w` and the coefficients `β` of the long pairs. -/
theorem coef_of_pairs {J : Ix → Finset Ix} {w : Ix → Ix → ℝ} {Kw Kb N : ℝ} (hKw : 0 ≤ Kw)
    (hKb : 0 ≤ Kb) (hs : ∀ x y k l, β x y k l = β x y l k)
    (he : ∀ g ∈ Sym q, ∀ x y k l, β (g x) (g y) (g k) (g l) = β x y k l)
    (hJ : ∀ g ∈ Sym q, ∀ x y, g y ∈ J (g x) ↔ y ∈ J x)
    (hw : ∀ g ∈ Sym q, ∀ x y, w (g x) (g y) = w x y)
    (hw' : ∀ x, ∀ y ∈ J x, |w x y| ≤ Kw) (hN : ∀ x, ((J x).card : ℝ) ≤ N)
    (hβ : ∀ x, ∀ y ∈ J x, Feas q z m Kb x y (β x y)) :
    Coef q m (1/2*(N*(Kw*Kb))) fun x k l => 1/2*∑ y ∈ J x, w x y*β x y k l where
  supp x k l h := by
    rw [Finset.sum_eq_zero fun y hy => by rw [(hβ x y hy).supp k l h, mul_zero], mul_zero]
  symm x k l := by simp only [hs x _ k l]
  equi g hg x k l := by
    refine congrArg (1/2*·) (Finset.sum_equiv g (fun y => (hJ g hg x y).symm) fun y _ => ?_).symm
    rw [hw g hg, he g hg]
  l1 x := by
    have h1 : ∀ e : Ix × Ix, |1/2*∑ y ∈ J x, w x y*β x y e.1 e.2|
        ≤ 1/2*∑ y ∈ J x, |w x y| * |β x y e.1 e.2| := fun e => by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by norm_num)
      exact Finset.sum_congr rfl fun y _ => abs_mul _ _
    calc _ ≤ ∑ e ∈ EP q x m, 1/2*∑ y ∈ J x, |w x y| * |β x y e.1 e.2| :=
          Finset.sum_le_sum fun e _ => h1 e
      _ = 1/2*∑ y ∈ J x, |w x y| * ∑ e ∈ EP q x m, |β x y e.1 e.2| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ 1/2*∑ _y ∈ J x, Kw*Kb := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by norm_num)
          exact mul_le_mul (hw' x y hy) (hβ x y hy).l1
            (Finset.sum_nonneg fun e _ => abs_nonneg _) hKw
      _ = 1/2*((J x).card*(Kw*Kb)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hN x) (mul_nonneg hKw hKb)) (by norm_num)

theorem mem_pairs_sym (hz : Adz q (1/1000) z) {R : ℝ} {g : Equiv.Perm Ix} (hg : g ∈ Sym q)
    (x y : Ix) : g y ∈ pairs q z m R (g x) ↔ y ∈ pairs q z m R x := by
  rw [mem_pairs, mem_pairs, mem_B_sym hg, g.injective.ne_iff, dz_perm hz hg]

/-- The coefficients of a dyadic piece are symmetric, invariant under the space group, and have
absolute sum at most a constant times `D⁵` times the size of the piece at each root. The total
coefficients are at most a constant times `D⁸` times the size of the piece. -/
theorem aD_coef {b : ℝ} (hb : 1 < b) (hCL : 0 < CL) (hC₂ : 0 < C₂) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P,
    Adm b s W A P → ∀ (q : Cr) (z : ℝ × ℝ) (τ CS C₁ c : ℝ) (n : ℕ)
      (β : Ix → Ix → Ix → Ix → ℝ), Adz q (1/1000) z → LongAt q z τ CS 4 C₁ C₂ c CL (dy n) β →
      Coef q ⌈C₂*dy n⌉₊ (C*dy n^5*mD A s n) (aD W q z n ⌈C₂*dy n⌉₊ β) ∧
      ∀ k l, |alph q ⌈C₂*dy n⌉₊ (aD W q z n ⌈C₂*dy n⌉₊ β) k l| ≤ C*dy n^8*mD A s n := by
  obtain ⟨M, hM, HW⟩ := WD_bounds hb
  set K₀ := 23328*M*CL with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨K₀*(1+741*(C₂+1)^3), by positivity, ?_⟩
  intro s hs W A P hA q z τ CS C₁ c n β hz h
  have hWb := (HW s hs W A P hA n).2
  have hm0 := mD_nonneg hA n
  have hD := two_le_dy n
  set D := dy n with hDdef
  set m := ⌈C₂*D⌉₊ with hmdef
  have hD0 : 0 < D := by linarith
  have key : Coef q m (K₀*D^5*mD A s n) (aD W q z n m β) := by
    have h1 := coef_of_pairs (q := q) (z := z) (m := m) (β := β) (J := pairs q z m (4*D))
      (w := fun x y => deriv (WD W n) (dz q z x y)) (Kw := M*mD A s n) (Kb := CL*D^2)
      (N := 46656*D^3) (by positivity) (by positivity) h.symm h.equi
      (fun g hg x y => mem_pairs_sym hz hg x y) (fun g hg x y => by rw [dz_perm hz hg])
      (fun x y _ => (hWb _).2.1)
      (fun x => (card_labels_le hz (x := x) (R := 4*D) (by linarith)
        fun i hi => (mem_pairs.1 hi).2.2).trans_eq (by ring))
      (fun x y hy => h.feas x y (mem_pairs.1 hy).2.1 (mem_pairs.1 hy).2.2)
    refine h1.mono (le_of_eq ?_)
    rw [hK₀]; ring
  have hpos : 0 ≤ mD A s n := hm0
  refine ⟨key.mono ?_, fun k l => ?_⟩
  · have h2 : K₀ ≤ K₀*(1+741*(C₂+1)^3) := by
      have : 0 ≤ K₀*(741*(C₂+1)^3) := by positivity
      linarith
    gcongr
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    have hm2 : (m:ℝ) ≤ (C₂+1)*D := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C₂*D)).le
      linarith
    refine (key.abs_alph_le hm1 k l).trans ?_
    calc 741*(m:ℝ)^3*(K₀*D^5*mD A s n) ≤ 741*((C₂+1)*D)^3*(K₀*D^5*mD A s n) := by gcongr
      _ = K₀*(741*(C₂+1)^3)*D^8*mD A s n := by ring
      _ ≤ K₀*(1+741*(C₂+1)^3)*D^8*mD A s n := by gcongr; linarith

end Crystal.Tail
