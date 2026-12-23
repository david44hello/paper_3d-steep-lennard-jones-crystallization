-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.LongPairs
public import Crystal.Tail.SiteValues
public import Crystal.Tail.LabelTypes

/-! The coefficients of one root for a dyadic piece of the tail, and counting lemmas for labels. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {z : ℝ × ℝ} {τ CS Λ C₁ C₂ c C D : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {x y k l : Ix}
  {m n : ℕ}

/-- The long-pair estimates at one scale `D`, for a fixed choice `β` of the coefficients. -/
structure LongAt (q : Cr) (z : ℝ × ℝ) (τ CS Λ C₁ C₂ c C D : ℝ)
    (β : Ix → Ix → Ix → Ix → ℝ) : Prop where
  symm : ∀ x y k l, β x y k l = β x y l k
  equi : ∀ g ∈ Sym q, ∀ x y k l, β (g x) (g y) (g k) (g l) = β x y k l
  feas : ∀ x y, y ≠ x → dist (pt q z x) (pt q z y) ≤ Λ * D →
    Feas q z ⌈C₂ * D⌉₊ (C * D ^ 2) x y (β x y)
  lab : ∀ (X : Set E3) (E : ℝ) (i₀ : Ix) (φ₀ : Ix → E3), 0 ≤ E → E ≤ c / D ^ 3 →
    IsChart q z X τ E i₀ φ₀ → (∀ y ∈ X, dist y (φ₀ i₀) ≤ C₁ * D → GoodAt q z X τ E y) →
    ∃ (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3), Labelled q z X τ E CS i₀ ⌈C₂ * D⌉₊ φ₀ Ψ g₀ ∧
      (∀ k, dist (pt q z i₀) (pt q z k) ≤ Λ * D → k ∈ B q i₀ ⌈C₂ * D⌉₊) ∧
      (∀ y ∈ X, dist y (φ₀ i₀) ≤ Λ * D → ∃ k ∈ B q i₀ ⌈C₂ * D⌉₊, Ψ k = y) ∧
      (∀ j ∈ B q i₀ ⌈C₂ * D⌉₊, dist (Ψ j) (g₀ (pt q z j)) ≤ C * D ^ 2 * E) ∧
      ∀ y, y ≠ i₀ → dist (pt q z i₀) (pt q z y) ≤ Λ * D →
        |dist (Ψ y) (Ψ i₀) - dist (pt q z y) (pt q z i₀) - ∑ e ∈ EP q i₀ ⌈C₂ * D⌉₊,
            β i₀ y e.1 e.2 * (dist (Ψ e.1) (Ψ e.2) - dist (pt q z e.1) (pt q z e.2))|
          ≤ C * D ^ 6 * E ^ 2

/-- The long-pair estimates provide coefficients at every scale. -/
theorem exists_longAt (h : LongPairs q z τ CS Λ C₁ C₂ c C) (hD : 1 ≤ D) :
    ∃ β, LongAt q z τ CS Λ C₁ C₂ c C D β := by
  obtain ⟨β, h1, h2, h3, h4⟩ := h D hD
  exact ⟨β, h1, h2, h3, h4⟩

/-- A label whose distance to `x` is represented by the contacts of a graph ball lies in this
ball. -/
theorem mem_ball_of_feas {K : ℝ} {b : Ix → Ix → ℝ} (hz : Adz q (1/1000) z) (hyx : y ≠ x)
    (h : Feas q z m K x y b) : y ∈ B q x m := by
  by_contra hy
  have h1 := h.rep (Function.update (fun _ => 0) y (pt q z y - pt q z x))
  have hpos : 0 < ‖pt q z y - pt q z x‖ := by
    have := dist_lower hz hyx
    rw [dist_eq_norm] at this
    linarith
  rw [Finset.sum_eq_zero fun e he => ?_] at h1
  · simp only [Lin, Function.update_self, Function.update_of_ne hyx.symm, sub_zero,
      real_inner_self_eq_norm_sq] at h1
    have h2 : ‖pt q z y - pt q z x‖^2/‖pt q z y - pt q z x‖ = ‖pt q z y - pt q z x‖ := by
      field_simp
    linarith
  · obtain ⟨⟨h2, h3⟩, -⟩ := mem_EP.1 he
    have h4 : e.1 ≠ y := fun h' => hy (h' ▸ h2)
    have h5 : e.2 ≠ y := fun h' => hy (h' ▸ h3)
    simp only [Lin, Function.update_of_ne h4, Function.update_of_ne h5, sub_zero, inner_zero_right,
      zero_div, mul_zero]

/-- Labels at distance at most `Λ D` lie in the graph ball. -/
theorem LongAt.mem_ball (h : LongAt q z τ CS Λ C₁ C₂ c C D β) (hz : Adz q (1/1000) z)
    (hy : dz q z x y ≤ Λ*D) : y ∈ B q x ⌈C₂*D⌉₊ := by
  by_cases hyx : y = x
  · rw [hyx]; exact self_mem_B q x _
  · exact mem_ball_of_feas hz hyx (h.feas x y hyx hy)

/-! ### Counting -/

/-- The number of points of a separated family in a ball. -/
theorem card_le_of_sep {ι : Type*} {F : Finset ι} {f : ι → E3} {p : E3} {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 0.99 ≤ dist (f i) (f j)) (hb : ∀ i ∈ F, dist p (f i) ≤ R) :
    (F.card : ℝ) ≤ 729*R^3 := by
  set N := ⌈2*R+1⌉₊ with hN
  have hN1 : 2*R+1 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < 2*R+1+1 := Nat.ceil_lt_add_one (by linarith)
  let Q : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N:ℤ)) N
  have hQ : Q.card = (2*N+1)^3 := by
    simp only [Q, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hc : F.card ≤ (2*N+1)^3 := by
    rw [← hQ]
    refine Finset.card_le_card_of_injOn (fun i => Regular.grid p (f i)) (fun i hi => ?_) ?_
    · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_)
      have h3 : |(f i) j - p j| ≤ R := by
        refine le_trans ?_ (hb i hi)
        have h4 := PiLp.dist_apply_le p (f i) j
        rwa [Real.dist_eq, abs_sub_comm] at h4
      rw [abs_le] at h3
      constructor
      · refine Int.le_floor.2 ?_
        push_cast
        linarith [h3.1]
      · have : ((⌊2*((f i) j - p j)⌋ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) :=
          (Int.floor_le _).trans (by push_cast; linarith [h3.2])
        exact_mod_cast this
    · intro i hi j hj hij
      by_contra hne
      have := Regular.dist_lt_of_grid_eq hij
      linarith [hs i hi j hj hne]
  have h1 : (F.card : ℝ) ≤ (2*(N:ℝ)+1)^3 := by exact_mod_cast hc
  calc (F.card : ℝ) ≤ (2*(N:ℝ)+1)^3 := h1
    _ ≤ (9*R)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 729*R^3 := by ring

/-- The number of labels at bounded distance from a label. -/
theorem card_labels_le (hz : Adz q (1/1000) z) {F : Finset Ix} {R : ℝ} (hR : 1 ≤ R)
    (hb : ∀ i ∈ F, dz q z x i ≤ R) : (F.card : ℝ) ≤ 729*R^3 :=
  card_le_of_sep (f := pt q z) hR
    (fun i _ j _ hij => (by norm_num : (0.99:ℝ) ≤ 995/1000).trans (dist_lower hz hij)) hb

/-- A label of a graph ball is at distance at most `1.005` times the radius. -/
theorem dist_of_mem_B (hz : Adz q (1/1000) z) (h : y ∈ B q x n) : dz q z x y ≤ 1.005*n := by
  induction n generalizing y with
  | zero =>
    have : y = x := by simpa [B] using h
    rw [this, dz, dist_self]; simp
  | succ n ih =>
    obtain ⟨j, hj, hy⟩ := mem_B_succ.1 h
    have h1 := ih hj
    have h2 := dist_star hz (Paths.mem_star.1 hy)
    have h3 := dist_triangle (pt q z x) (pt q z j) (pt q z y)
    unfold dz at h1 ⊢
    push_cast
    norm_num at h2 ⊢
    linarith

/-- The number of labels of a graph ball. -/
theorem card_B_le (q : Cr) (x : Ix) (hm : 1 ≤ m) : ((B q x m).card : ℝ) ≤ 741*(m:ℝ)^3 := by
  have hz : Adz q (1/1000) (1,1) := adz_one q (by norm_num)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (card_labels_le hz (x := x) (R := 1.005*m) (by linarith)
    fun i hi => dist_of_mem_B hz hi).trans ?_
  have : 0 ≤ (m:ℝ)^3 := by positivity
  calc 729*(1.005*(m:ℝ))^3 = 729*1.005^3*(m:ℝ)^3 := by ring
    _ ≤ 741*(m:ℝ)^3 := mul_le_mul_of_nonneg_right (by norm_num) this

/-! ### The coefficients of a dyadic piece -/

/-- The labels at distance at most `R` from `x`, other than `x`, in the graph ball of radius
`m`. -/
def pairs (q : Cr) (z : ℝ × ℝ) (m : ℕ) (R : ℝ) (x : Ix) : Finset Ix :=
  (B q x m).filter fun y => y ≠ x ∧ dz q z x y ≤ R

theorem mem_pairs {R : ℝ} : y ∈ pairs q z m R x ↔ y ∈ B q x m ∧ y ≠ x ∧ dz q z x y ≤ R := by
  simp [pairs]

/-- The coefficients of the root `x` for the dyadic piece at the scale `dy n`: the derivative of the
piece at each long pair, distributed to the contacts by `β`. -/
def aD (W : ℝ → ℝ) (q : Cr) (z : ℝ × ℝ) (n m : ℕ) (β : Ix → Ix → Ix → Ix → ℝ) (x k l : Ix) : ℝ :=
  1/2*∑ y ∈ pairs q z m (4*dy n) x, deriv (WD W n) (dz q z x y)*β x y k l

/-- A site sum with finitely many terms, written as a sum over labels. -/
theorem RV_eq_sum {V : ℝ → ℝ} {Z : Set E3} {p : E3} {J : Finset Ix} {f : Ix → E3}
    (hi : InjOn f J) (hm : ∀ i ∈ J, f i ∈ Z ∧ f i ≠ p)
    (hc : ∀ y ∈ Z, y ≠ p → V (dist p y) ≠ 0 → ∃ i ∈ J, f i = y) :
    RV V Z p = 1/2*∑ i ∈ J, V (dist p (f i)) := by
  unfold RV
  congr 1
  refine (tsum_subtype {y | y ∈ Z ∧ y ≠ p} fun y => V (dist p y)).trans ?_
  rw [tsum_eq_sum (s := J.image f) fun y hy => ?_, Finset.sum_image fun i hi' j hj h => hi hi' hj h]
  · refine Finset.sum_congr rfl fun i hi' => ?_
    rw [indicator_of_mem (show f i ∈ {y | y ∈ Z ∧ y ≠ p} from hm i hi')]
  · by_contra h0
    have h1 : y ∈ {y | y ∈ Z ∧ y ≠ p} := by
      by_contra h'
      exact h0 (indicator_of_notMem h' _)
    rw [indicator_of_mem h1] at h0
    obtain ⟨i, hi', rfl⟩ := hc y h1.1 h1.2 h0
    exact hy (Finset.mem_image_of_mem f hi')

/-- The first-order Taylor formula with a bound for the second derivative. -/
theorem taylor_line {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f) (h2 : ∀ t, |deriv^[2] f t| ≤ M)
    (u v : ℝ) : |f v - f u - deriv f u*(v-u)| ≤ M*(v-u)^2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := by
    have h3 : ContDiff ℝ 1 (deriv f) := by
      have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)).1 (by exact_mod_cast hf)
      exact this.2.2
    exact h3.differentiable (by norm_num)
  have h3 : ∀ t, |deriv f t - deriv f u| ≤ M*|t-u| := fun t =>
    Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun t _ => hd1 t)
      (fun t _ => h2 t) convex_univ (mem_univ u) (mem_univ t)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h2 0)
  have h4 : ∀ t ∈ uIcc u v, ‖deriv (fun t => f t - deriv f u*t) t‖ ≤ M*|v-u| := fun t ht => by
    have h5 : HasDerivAt (fun t => f t - deriv f u*t) (deriv f t - deriv f u*1) t :=
      (hd t).hasDerivAt.sub ((hasDerivAt_id t).const_mul _)
    rw [h5.deriv, mul_one]
    refine (h3 t).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact abs_sub_left_of_mem_uIcc ht
  have h5 := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc u v)
    (f := fun t => f t - deriv f u*t)
    (fun t _ => (hd t).sub ((differentiableAt_id).const_mul _)) h4 (convex_uIcc u v)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h5
  calc |f v - f u - deriv f u*(v-u)| = |f v - deriv f u*v - (f u - deriv f u*u)| := by
        congr 1; ring
    _ ≤ M*|v-u| * |v-u| := h5
    _ = M*(v-u)^2 := by rw [mul_assoc, abs_mul_abs_self]; ring

end Crystal.Tail
