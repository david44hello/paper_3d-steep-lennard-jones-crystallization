-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.LongScale

/-! One dyadic piece of the tail at one root: its site sum differs from that of the relaxed crystal
by a linear form in the deviations of the contacts, up to a quadratic error. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths

variable {q : Cr} {z : ℝ × ℝ} {τ CS C₁ C₂ c CL E : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {x : E3}
  {n m : ℕ} {Z : Set E3} {Ψ : Ix → E3}

/-- The images of the labels of a graph ball belong to the labelled set. -/
theorem label_mem {i : Ix} (h : IsLab q z Z τ E i m Ψ) {j : Ix} (hj : j ∈ B q i m) : Ψ j ∈ Z := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  rw [← he j (self_mem_star q j)]
  exact hψ.mem j (by simp)

/-- The coefficients of a root applied to a function of the contacts. -/
theorem sum_aD (W : ℝ → ℝ) (q : Cr) (z : ℝ × ℝ) (n m : ℕ) (β : Ix → Ix → Ix → Ix → ℝ) (i : Ix)
    (S : Finset (Ix × Ix)) (g : Ix × Ix → ℝ) :
    ∑ e ∈ S, aD W q z n m β i e.1 e.2*g e = 1/2*∑ y ∈ pairs q z m (4*dy n) i,
      deriv (WD W n) (dz q z i y)*∑ e ∈ S, β i y e.1 e.2*g e := by
  simp only [aD, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => by ring

/-- Around a root with charts of small strain at all sites within distance `C₁ D`, there is a
labelling of the graph ball of radius `⌈C₂ D⌉`, and the site sum of the dyadic piece at the scale
`D` differs from its value in the relaxed crystal by the coefficients of the root applied to the
deviations of the contact lengths, up to an error that is quadratic in the strain. -/
theorem one_scale {b : ℝ} (hb : 1 < b) (hCL : 0 < CL) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P,
    Adm b s W A P → ∀ (q : Cr) (z : ℝ × ℝ) (τ CS C₁ C₂ c : ℝ) (n : ℕ)
      (β : Ix → Ix → Ix → Ix → ℝ), Adz q (1/1000) z → 0 ≤ C₁ →
      LongAt q z τ CS 4 C₁ C₂ c CL (dy n) β → ∀ (Z : Set E3) (x : E3) (E : ℝ), x ∈ Z → 0 ≤ E →
      E ≤ min c (1/CL)/dy n^3 → (∀ y ∈ Z, dist y x ≤ C₁*dy n → GoodAt q z Z τ E y) →
      ∃ Ψ, IsLab q z Z τ E 0 ⌈C₂*dy n⌉₊ Ψ ∧ Ψ 0 = x ∧ InjOn Ψ (B q 0 (⌈C₂*dy n⌉₊+1)) ∧
        |RV (WD W n) Z x - rD W q z n - ∑ e ∈ EP q 0 ⌈C₂*dy n⌉₊,
          aD W q z n ⌈C₂*dy n⌉₊ β 0 e.1 e.2*(dist (Ψ e.1) (Ψ e.2) - dz q z e.1 e.2)|
        ≤ C*dy n^9*mD A s n*E^2 := by
  obtain ⟨M, hM, HW⟩ := WD_bounds hb
  refine ⟨23328*M*(4*CL^2+CL), by positivity, ?_⟩
  intro s hs W A P hA q z τ CS C₁ C₂ c n β hz hC₁ h Z x E hx hE0 hE hG
  obtain ⟨hW2, hWb⟩ := HW s hs W A P hA n
  have hm0 := mD_nonneg hA n
  have hD := two_le_dy n
  set D := dy n with hDdef
  set m := ⌈C₂*D⌉₊ with hmdef
  have hD0 : 0 < D := by linarith
  obtain ⟨φ₀, hφ, hφ0⟩ := hG x hx (by rw [dist_self]; positivity)
  obtain ⟨Ψ, g₀, hL, -, hc2, hd, hG1⟩ := h.lab Z E 0 φ₀ hE0
    (hE.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hφ
    (by rw [hφ0]; exact hG)
  have hΨ0 : Ψ 0 = x := (hL.first 0 (self_mem_star q 0)).trans hφ0
  rw [hφ0] at hc2
  have hsmall : CL*D^2*E ≤ 1/2 := by
    have h1 : E ≤ 1/CL/D^3 :=
      hE.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
    have h2 : CL*D^2*E ≤ CL*D^2*(1/CL/D^3) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : CL*D^2*(1/CL/D^3) = 1/D := by field_simp
    have h4 : 1/D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD
    linarith
  have hdist : ∀ i ∈ B q 0 m, |dist x (Ψ i) - dz q z 0 i| ≤ 2*(CL*D^2*E) := fun i hi => by
    have h1 := hd i hi
    have h2 := hd 0 (self_mem_B q 0 m)
    rw [hΨ0] at h2
    have h3 := dist_triangle4 x (g₀ (pt q z 0)) (g₀ (pt q z i)) (Ψ i)
    have h4 := dist_triangle4 (g₀ (pt q z 0)) x (Ψ i) (g₀ (pt q z i))
    rw [g₀.dist_eq, dist_comm (g₀ (pt q z i))] at h3
    rw [g₀.dist_eq, dist_comm (g₀ (pt q z 0)) x] at h4
    unfold dz
    rw [abs_le]
    constructor <;> linarith
  set J := pairs q z m (4*D) 0 with hJ
  have hJB : ∀ i ∈ J, i ∈ B q 0 m := fun i hi => (mem_pairs.1 hi).1
  have hinj : InjOn Ψ (B q 0 m) := hL.inj.mono fun i hi => B_mono q 0 (Nat.le_succ m) hi
  have eRV : RV (WD W n) Z x = 1/2*∑ i ∈ J, WD W n (dist x (Ψ i)) := by
    refine RV_eq_sum (hinj.mono fun i hi => hJB i hi) (fun i hi => ⟨label_mem hL.lab (hJB i hi),
      fun h' => (mem_pairs.1 hi).2.1 (hinj (hJB i hi) (self_mem_B q 0 m) (h'.trans hΨ0.symm))⟩)
      fun y hy hyx h0 => ?_
    have h1 := (WD_support h0).2.1
    obtain ⟨k, hk, rfl⟩ := hc2 y hy (by rw [dist_comm]; linarith)
    refine ⟨k, mem_pairs.2 ⟨hk, fun h' => hyx (by rw [h', hΨ0]), ?_⟩, rfl⟩
    have h2 := (abs_le.1 (hdist k hk)).1
    linarith
  have erD : rD W q z n = 1/2*∑ i ∈ J, WD W n (dz q z 0 i) := by
    refine RV_eq_sum (f := pt q z) (pt_injective hz).injOn (fun i hi => ⟨mem_range_self i,
      fun h' => (mem_pairs.1 hi).2.1 (pt_injective hz h')⟩) ?_
    rintro _ ⟨k, rfl⟩ hyx h0
    have h1 := (WD_support h0).2.1
    have h2 : dz q z 0 k ≤ 4*D := by unfold dz; linarith
    exact ⟨k, mem_pairs.2 ⟨h.mem_ball hz h2, fun h' => hyx (by rw [h']), h2⟩, rfl⟩
  have hterm : ∀ i ∈ J, |WD W n (dist x (Ψ i)) - WD W n (dz q z 0 i)
      - deriv (WD W n) (dz q z 0 i)*∑ e ∈ EP q 0 m, β 0 i e.1 e.2
        *(dist (Ψ e.1) (Ψ e.2) - dz q z e.1 e.2)| ≤ M*mD A s n*E^2*D^6*(4*CL^2+CL) := by
    intro i hi
    obtain ⟨hiB, hi0, hi4⟩ := mem_pairs.1 hi
    have t1 := taylor_line hW2 (fun t => (hWb t).2.2) (dz q z 0 i) (dist x (Ψ i))
    have t2 := hG1 i hi0 hi4
    rw [hΨ0, dist_comm (Ψ i), dist_comm (pt q z i)] at t2
    change |dist x (Ψ i) - dz q z 0 i - ∑ e ∈ EP q 0 m, β 0 i e.1 e.2
      *(dist (Ψ e.1) (Ψ e.2) - dz q z e.1 e.2)| ≤ _ at t2
    set lin := ∑ e ∈ EP q 0 m, β 0 i e.1 e.2*(dist (Ψ e.1) (Ψ e.2) - dz q z e.1 e.2)
    set d := dz q z 0 i
    set l := dist x (Ψ i)
    have t3 : |l - d| ≤ 2*(CL*D^2*E) := hdist i hiB
    have t4 : (l - d)^2 ≤ 4*CL^2*D^4*E^2 := by
      calc (l-d)^2 = |l-d|^2 := (sq_abs _).symm
        _ ≤ (2*(CL*D^2*E))^2 := pow_le_pow_left₀ (abs_nonneg _) t3 2
        _ = _ := by ring
    have t5 : |deriv (WD W n) d*(l - d - lin)| ≤ M*mD A s n*(CL*D^6*E^2) := by
      rw [abs_mul]
      exact mul_le_mul (hWb d).2.1 t2 (abs_nonneg _) (by positivity)
    have t6 : D^4 ≤ D^6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc |WD W n l - WD W n d - deriv (WD W n) d*lin|
        = |(WD W n l - WD W n d - deriv (WD W n) d*(l-d)) + deriv (WD W n) d*(l - d - lin)| := by
          congr 1; ring
      _ ≤ M*mD A s n*(l-d)^2 + M*mD A s n*(CL*D^6*E^2) :=
          (abs_add_le _ _).trans (add_le_add t1 t5)
      _ ≤ M*mD A s n*(4*CL^2*D^6*E^2) + M*mD A s n*(CL*D^6*E^2) := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left (t4.trans ?_) (by positivity)) _
          gcongr
      _ = _ := by ring
  have hcard : (J.card : ℝ) ≤ 46656*D^3 := by
    refine (card_labels_le hz (x := 0) (R := 4*D) (by linarith)
      fun i hi => (mem_pairs.1 hi).2.2).trans_eq ?_
    ring
  refine ⟨Ψ, hL.lab, hΨ0, hL.inj, ?_⟩
  rw [eRV, erD, sum_aD W q z n m β 0 (EP q 0 m)
    fun e => dist (Ψ e.1) (Ψ e.2) - dz q z e.1 e.2, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hK : 0 ≤ M*mD A s n*E^2*D^6*(4*CL^2+CL) := by positivity
  calc 1/2*|∑ i ∈ J, _| ≤ 1/2*(J.card*(M*mD A s n*E^2*D^6*(4*CL^2+CL))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1/2*(46656*D^3*(M*mD A s n*E^2*D^6*(4*CL^2+CL))) := by gcongr
    _ = _ := by ring

end Crystal.Tail
