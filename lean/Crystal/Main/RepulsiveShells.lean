-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.BoxMinimizers

/-!
# The two unit crystals beyond the second shell

The hexagonal crystal has two sites at squared distance `8/3`, the cubic one has none, and all
other sites of both crystals beyond the second shell have squared distance at least three. So the
two unit enthalpies differ by the interaction at `√(8/3)`, up to the envelope at `√3`.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology
open Crystal.Branch (Cr Ix nn nn3 TS e0 Adm H2 T0 K0 S4 S4max)

/-! ### The third shell -/

/-- The two sites of the hexagonal crystal on the axis, two layers above and below the origin. -/
def axial : Finset Ix := {(0, 0, 2), (0, 0, -2)}

theorem nn3_H_eight {i : Ix} (h : nn3 .H i = 8) : i ∈ axial := by
  obtain ⟨m, n, j⟩ := i
  by_cases hj : Even j
  · rw [Branch.nn3_H_even hj] at h
    have h0 := Branch.hexForm_nonneg m n
    have h1 : j^2 ≤ 4 := by omega
    have h2 : j ≤ 2 := by nlinarith
    have h3 : -2 ≤ j := by nlinarith
    have h4 : m = 0 ∧ n = 0 := by
      by_contra hc
      have h5 := Branch.hexForm_pos hc
      obtain ⟨r, hr⟩ := hj
      have h6 : j^2 = 4*r^2 := by rw [hr]; ring
      have h7 := sq_nonneg r
      omega
    obtain ⟨rfl, rfl⟩ := h4
    interval_cases j
    · simp [axial]
    · simp at h
    · simp at h
    · simp at h
    · simp [axial]
  · rw [Branch.nn3_H_odd hj] at h
    have h0 := Branch.hexForm_shift_nonneg m n
    have h1 : j^2 ≤ 3 := by omega
    have h2 : j ≤ 1 := by nlinarith
    have h3 : -1 ≤ j := by nlinarith
    interval_cases j
    · omega
    · exact absurd (by decide) hj
    · omega

theorem nn_axial {i : Ix} (h : i ∈ axial) : nn .H i = 8/3 := by
  rw [Branch.nn_eq_nn3]
  have : nn3 .H i = 8 := by
    simp only [axial, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> rw [Branch.nn3_H_even (by decide)] <;> norm_num
  rw [this]
  norm_num

/-- Beyond the second shell the hexagonal sites are the two axial ones and sites at squared
distance at least three. -/
theorem third_H (i : Ix) : 8/3 ≤ nn .H i ↔ i ∈ axial ∨ 3 ≤ nn .H i := by
  constructor
  · intro h
    have h1 : (8:ℝ) ≤ nn3 .H i := by
      rw [Branch.nn_eq_nn3] at h
      linarith
    have h2 : 8 ≤ nn3 .H i := by exact_mod_cast h1
    rcases h2.eq_or_lt with h3 | h3
    · exact Or.inl (nn3_H_eight h3.symm)
    · right
      have h4 : (9:ℝ) ≤ nn3 .H i := by exact_mod_cast h3
      rw [Branch.nn_eq_nn3]
      linarith
  · rintro (h | h)
    · exact (nn_axial h).ge
    · linarith

/-- Beyond the second shell all cubic sites have squared distance at least three. -/
theorem third_F (i : Ix) : 8/3 ≤ nn .F i ↔ 3 ≤ nn .F i := by
  refine ⟨fun h => ?_, fun h => by linarith⟩
  obtain ⟨m, n, j⟩ := i
  rw [Branch.nn_eq_nn3, Branch.nn3_F] at h ⊢
  have h1 : (8:ℝ) ≤ ((3*(m^2+n^2+j^2+m*n+m*j+n*j) : ℤ) : ℝ) := by linarith
  have h2 : 8 ≤ 3*(m^2+n^2+j^2+m*n+m*j+n*j) := by exact_mod_cast h1
  have h3 : 9 ≤ 3*(m^2+n^2+j^2+m*n+m*j+n*j) := by omega
  have h4 : (9:ℝ) ≤ ((3*(m^2+n^2+j^2+m*n+m*j+n*j) : ℤ) : ℝ) := by exact_mod_cast h3
  linarith

theorem TS_third_F (e : Ix → ℝ × ℝ → ℝ) (z : ℝ × ℝ) : TS e .F (8/3) z = TS e .F 3 z :=
  (Equiv.subtypeEquivRight third_F).tsum_eq fun i : {i : Ix // 3 ≤ nn .F i} => e i z

theorem TS_third_H {e : Ix → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : Summable fun i : {i : Ix // 8/3 ≤ nn .H i} => |e i z|) :
    TS e .H (8/3) z = ∑ i ∈ axial, e i z + TS e .H 3 z :=
  Branch.tsum_split (g := fun i => e i z) third_H
    (fun i hi => by rw [nn_axial hi]; norm_num) (summable_abs_iff.1 h)

/-! ### The difference of the two unit enthalpies -/

variable {b s P : ℝ} {W A : ℝ → ℝ}

/-- The constant in the comparison of the two unit crystals. -/
def unitGap (b : ℝ) : ℝ := 15*K0 b 3*3^2*S4max

theorem unitGap_nonneg (b : ℝ) : 0 ≤ unitGap b := by
  have h1 := Branch.K0_pos b 3
  have h2 := Branch.S4max_nonneg
  unfold unitGap
  positivity

/-- The two unit enthalpies differ by the interaction at the distance `√(8/3)`, up to the envelope
at `√3`. -/
theorem unit_difference (hb : 1 < b) (hs : 5 ≤ s) (h : Adm b s W A P) :
    |H2 .F W P (1,1) - H2 .H W P (1,1) + W T0| ≤ unitGap b*A √3 := by
  have hz := Branch.one_mem_box hb (by linarith : 0 < s)
  have t1 := Branch.adm_tail hb hs (by norm_num : (1:ℝ) ≤ 8/3) h
  have t2 := Branch.adm_tail hb hs (by norm_num : (1:ℝ) ≤ 3) h
  have hA : 0 < A √3 := Branch.env_pos h (by positivity)
  have bound (q : Cr) : |TS (e0 q W) q 3 (1,1)| ≤ unitGap b*A √3 := by
    refine (Branch.abs_TS_le hb hs (by norm_num) t2 hz q).1.trans ?_
    have h1 := Branch.S4_le q
    have h2 := Branch.K0_pos b 3
    calc 15*((4*b^2+Real.exp (5*3))*A √3)*3^2*S4 q = 15*(K0 b 3*A √3)*3^2*S4 q := by rw [K0]
      _ ≤ 15*(K0 b 3*A √3)*3^2*S4max := by gcongr
      _ = _ := by rw [unitGap]; ring
  have hsum : ∑ i ∈ axial, e0 .H W i (1,1) = 2*W T0 := by
    have h1 (i : Ix) (hi : i ∈ axial) : e0 .H W i (1,1) = W T0 := by
      rw [e0, Branch.sqd_one, nn_axial hi, Branch.sqp, T0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, show axial.card = 2 by decide]
    simp
  rw [Branch.H2_eq_near hb hs h hz, Branch.H2_eq_near hb hs h hz, TS_third_F,
    TS_third_H (Branch.lattice_summable hb hs (by norm_num) t1 hz .H).1, hsum]
  have b1 := abs_le.1 (bound .F)
  have b2 := abs_le.1 (bound .H)
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- For large exponents the envelope at `√3` is an arbitrarily small part of the envelope at
`√(8/3)`. -/
theorem envelope_third (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → A √3 ≤ ε*A T0 := by
  have h0 : 0 < T0 := Real.sqrt_pos.2 (by norm_num)
  have h1 : T0 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 := Branch.decayFactor_pos T0 √3
  have h3 := Branch.decayFactor_lt_one h0 h1
  have h4 := tendsto_rpow_atTop_of_base_lt_one _ (by linarith) h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually (ge_mem_nhds hε))
  refine ⟨max N 1, by positivity, fun s hs W A P h => ?_⟩
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  refine (Branch.env_ratio hb (by linarith) h h0 h1.le).trans ?_
  exact mul_le_mul_of_nonneg_right (hN s ((le_max_left _ _).trans hs)) (Branch.env_pos h h0).le

end Crystal.Main
