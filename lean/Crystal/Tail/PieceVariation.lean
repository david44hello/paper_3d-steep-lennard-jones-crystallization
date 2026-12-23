-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.TailCoef
public import Crystal.Tail.PureTail
public import Crystal.Patch.ResidualDefs

/-! The coefficients of a dyadic piece give the derivative of its site sum in the pure crystal along
every homogeneous change of the spacings. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Patch

variable {q : Cr} {z ζ : ℝ × ℝ} {k l i : Ix} {n : ℕ}

/-! ### The velocities of a homogeneous change -/

/-- The velocity of a label when the spacings change by `ζ`. -/
def velo (q : Cr) (z ζ : ℝ × ℝ) (k : Ix) : E3 :=
  !₂[ζ.1*(k.1 + k.2.1/2 + off q k.2.2/2), ζ.1*(√3/2*k.2.1 + √3/6*off q k.2.2),
    k.2.2*((z.2*ζ.2 - z.1*ζ.1/3)/hcpH z)]

/-- The first variation of a distance under a homogeneous change of the spacings. -/
theorem Lin_velo (hz : ‖z - (1,1)‖ ≤ 1/1000) (k l : Ix) :
    Lin q z (velo q z ζ) k l = (z.1*ζ.1*((dsq3 q k l : ℝ)/3 - ((l.2.2:ℝ) - k.2.2)^2)
      + ((l.2.2:ℝ) - k.2.2)^2*(z.2*ζ.2))/dist (pt q z k) (pt q z l) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := near_coords hz
  rw [abs_le] at h1 h2
  have hh : hcpH z ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  have h3 : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
  have h4 : hcpH z*((z.2*ζ.2 - z.1*ζ.1/3)/hcpH z) = z.2*ζ.2 - z.1*ζ.1/3 := mul_div_cancel₀ _ hh
  unfold Lin
  rw [dist_comm, dist_eq_norm]
  congr 1
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [pt, velo, dsq3, PiLp.sub_apply, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  push_cast
  linear_combination ((l.2.2:ℝ) - k.2.2)^2*h4
    + z.1*ζ.1*((l.2.1 - k.2.1)/2 + (off q l.2.2 - off q k.2.2)/6)^2*h3

/-- The first variation of a contact is the change of its spacing. -/
theorem Lin_velo_contact (hz : ‖z - (1,1)‖ ≤ 1/1000) (h : dsq3 q k l = 3) :
    Lin q z (velo q z ζ) k l = Patch.lengthChange ζ k l := by
  obtain ⟨⟨h1, h2⟩, -, -, h3⟩ := near_coords hz
  rw [abs_le] at h1 h2
  rw [Lin_velo hz, dist_contact_eq (by linarith) (by linarith) h3 h, h]
  have h4 := planar_nonneg q k l
  rw [h] at h4
  unfold Patch.lengthChange
  by_cases h5 : l.2.2 = k.2.2
  · rw [ite_eq_left h5, ite_eq_left h5.symm, h5]
    have : z.1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [ite_eq_right h5, ite_eq_right (Ne.symm h5)]
    have h6 : (l.2.2 - k.2.2)^2 = 1 := by
      have h7 : l.2.2 - k.2.2 ≤ 1 := by nlinarith
      have h8 : -1 ≤ l.2.2 - k.2.2 := by nlinarith
      rcases (by omega : l.2.2 - k.2.2 = 1 ∨ l.2.2 - k.2.2 = -1) with e | e <;> rw [e] <;> norm_num
    have h9 : ((l.2.2:ℝ) - k.2.2)^2 = 1 := by exact_mod_cast h6
    have : z.2 ≠ 0 := by linarith
    rw [h9]
    field_simp
    ring

theorem dz_origin (hz : ‖z - (1,1)‖ ≤ 1/1000) (i : Ix) : dz q z 0 i = √(sqd q i z) := by
  rw [dz, pt_zero, dist_zero_left, norm_pt_eq hz]

/-- The first variation of the distance of a label from the origin is the derivative of its
length. -/
theorem Lin_velo_zero (hz : ‖z - (1,1)‖ ≤ 1/1000) (i : Ix) :
    Lin q z (velo q z ζ) 0 i = lenD q i z ζ := by
  have h0 : off q 0 = 0 := by cases q <;> simp [off]
  have h1 : nn q i = (dsq3 q 0 i : ℝ)/3 := by
    simp only [nn, dsq3, Prod.fst_zero, Prod.snd_zero, h0, sub_zero]
    push_cast
    ring
  rw [Lin_velo hz, show dist (pt q z 0) (pt q z i) = √(sqd q i z) from dz_origin hz i, lenD, h1]
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Prod.snd_zero, Int.cast_zero, sub_zero]
  ring

/-! ### The derivative of the site sum -/

/-- Near given spacings the site sum of a dyadic piece runs over one finite set of labels. -/
theorem rD_eventually {τ CS C₁ C₂ c CL : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} (W : ℝ → ℝ)
    (hq : Adz q (1/1000) z) (hz : ‖z - (1,1)‖ < 1/1000)
    (hβ : LongAt q z τ CS 4 C₁ C₂ c CL (dy n) β) :
    (fun y => rD W q y n) =ᶠ[𝓝 z] fun y =>
      1/2*∑ i ∈ pairs q z ⌈C₂*dy n⌉₊ (4*dy n) 0, WD W n √(sqd q i y) := by
  have hD := dy_pos n
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, ‖y - (1,1)‖ < 1/1000 :=
    (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const hz
  filter_upwards [h1] with y hy
  have h2 : rD W q y n
      = 1/2*∑ i ∈ pairs q z ⌈C₂*dy n⌉₊ (4*dy n) 0, WD W n (dist (pt q y 0) (pt q y i)) := by
    refine RV_eq_sum (f := pt q y) (pt_inj hy.le).injOn (fun i hi => ⟨mem_range_self i,
      fun h' => (mem_pairs.1 hi).2.1 (pt_inj hy.le h')⟩) ?_
    rintro _ ⟨k, rfl⟩ hne h0
    have h3 := (WD_support h0).2.1
    have h4 : dz q z 0 k ≤ 4*dy n := by
      change dz q y 0 k < 2*dy n at h3
      rw [dz_origin hy.le, sqrt_lt' (by positivity)] at h3
      rw [dz_origin hz.le]
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h5 := (sqd_bounds (q := q) hz.le k).2
      have h6 := (sqd_bounds (q := q) hy.le k).1
      nlinarith
    exact ⟨k, mem_pairs.2 ⟨hβ.mem_ball hq h4, fun h' => hne (by rw [h']), h4⟩, rfl⟩
  rw [h2]
  refine congrArg (1/2*·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [show dist (pt q y 0) (pt q y i) = √(sqd q i y) from dz_origin hy.le i]

/-- The coefficients of a dyadic piece give the derivative of its site sum along every homogeneous
change of the spacings. -/
theorem piece_hom {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P)
    {τ CS C₁ C₂ c CL : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} (hq : Adz q (1/1000) z)
    (hz : ‖z - (1,1)‖ < 1/1000) (hβ : LongAt q z τ CS 4 C₁ C₂ c CL (dy n) β) (ζ : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => rD W q (z + t • ζ) n) (∑ e ∈ EP q 0 ⌈C₂*dy n⌉₊,
      aD W q z n ⌈C₂*dy n⌉₊ β 0 e.1 e.2*Patch.lengthChange ζ e.1 e.2) 0 := by
  obtain ⟨_, -, H⟩ := WD_bounds hb
  have hsm := (H s hs W A P h n).1
  set J := pairs q z ⌈C₂*dy n⌉₊ (4*dy n) 0 with hJ
  have d1 : ∀ i ∈ J, HasFDerivAt (fun y => WD W n √(sqd q i y))
      (deriv (WD W n) √(sqd q i z) • lenD q i z) z := fun i hi =>
    (hsm.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt z
      (hasFDerivAt_len hz.le (mem_pairs.1 hi).2.1)
  have d2 := ((HasFDerivAt.fun_sum d1).const_mul (1/2)).congr_of_eventuallyEq
    (rD_eventually W hq hz hβ)
  have d3 : HasDerivAt (fun t : ℝ => z + t • ζ) ζ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ζ).const_add z
  have d4 : HasFDerivAt (fun y => rD W q y n)
      ((1/2:ℝ) • ∑ i ∈ J, deriv (WD W n) √(sqd q i z) • lenD q i z) (z + (0:ℝ) • ζ) := by
    simpa using d2
  have d5 := HasFDerivAt.comp_hasDerivAt (l := fun y => rD W q y n) (0:ℝ) d4 d3
  refine d5.congr_deriv ?_
  rw [sum_aD W q z n _ β 0 _ fun e => Patch.lengthChange ζ e.1 e.2]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  refine congrArg (1/2*·) (Finset.sum_congr rfl fun i hi => ?_)
  obtain ⟨-, hi0, hi4⟩ := mem_pairs.1 hi
  have h1 := (hβ.feas 0 i hi0 hi4).rep (velo q z ζ)
  rw [Lin_velo_zero hz.le] at h1
  rw [dz_origin hz.le, h1]
  refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
  rw [Lin_velo_contact hz.le (mem_EP.1 he).2]

/-- The coefficients of a dyadic piece are supported in a graph ball, invariant and bounded, and
they give the derivative of its site sum along every homogeneous change of the spacings. -/
theorem piece_variation {b : ℝ} (hb : 1 < b) {CL C₂ : ℝ} (hCL : 0 < CL) (hC₂ : 0 < C₂) :
    ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P → ∀ (q : Cr) (z : ℝ × ℝ) (τ CS C₁ c : ℝ) (n : ℕ)
      (β : Ix → Ix → Ix → Ix → ℝ), Adz q (1/1000) z → ‖z - (1,1)‖ < 1/1000 →
      LongAt q z τ CS 4 C₁ C₂ c CL (dy n) β →
      Variation q z ⌈C₂*dy n⌉₊ (C*dy n^5*mD A s n) (fun y => rD W q y n)
        (aD W q z n ⌈C₂*dy n⌉₊ β) := by
  obtain ⟨C, hC, H⟩ := aD_coef hb hCL hC₂
  exact ⟨C, hC, fun s hs W A P h q z τ CS C₁ c n β hq hz hβ =>
    ⟨(H s hs W A P h q z τ CS C₁ c n β hq hβ).1, fun ζ _ => piece_hom hb hs h hq hz hβ ζ⟩⟩

end Crystal.Tail
