-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Pure.Common
public import Crystal.Branch.Defs

/-! The shells of the two unit crystals: which squared lengths below three occur, and how often. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Pure

/-- The FCC form over the integers. -/
def qZ (p : ℤ × ℤ × ℤ) : ℤ :=
  p.1^2 + p.2.1^2 + p.2.2^2 + p.1*p.2.1 + p.1*p.2.2 + p.2.1*p.2.2

/-- Three times the coefficient of the squared first spacing, over the integers. -/
def aZ (p : ℤ × ℤ × ℤ) : ℤ :=
  if p.2.2 % 2 = 0 then 3*(p.1^2 + p.1*p.2.1 + p.2.1^2) - p.2.2^2
  else 3*(p.1^2 + p.1*p.2.1 + p.2.1^2 + p.1 + p.2.1) + 1 - p.2.2^2

/-- The cube of integer points with coordinates between `-4` and `4`. -/
def cube : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-4) 4 ×ˢ Finset.Icc (-4) 4 ×ˢ Finset.Icc (-4) 4

theorem mem_cube {p : ℤ × ℤ × ℤ} (h1 : p.1^2 ≤ 17) (h2 : p.2.1^2 ≤ 17) (h3 : p.2.2^2 ≤ 17) :
    p ∈ cube := by
  simp only [cube, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem qF_eq (i : Ix) : qF i = (qZ i.1 : ℝ) := by simp [qF, qZ]

theorem aH_eq (i : Ix) : aH i = (aZ i.1 : ℝ)/3 := by
  unfold aH aZ
  by_cases h : Even i.1.2.2
  · rw [ite_eq_left h, ite_eq_left (Int.even_iff.mp h)]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Int.even_iff.mpr h'))]; push_cast; ring

theorem bH_eq (i : Ix) : bH i = ((i.1.2.2^2 : ℤ) : ℝ) := by simp [bH]

theorem qZ_lower (p : ℤ × ℤ × ℤ) : p.1^2 + p.2.1^2 + p.2.2^2 ≤ 2*qZ p := by
  unfold qZ
  nlinarith [sq_nonneg (p.1 + p.2.1 + p.2.2)]

theorem aZ_lower (p : ℤ × ℤ × ℤ) :
    p.1^2 + p.2.1^2 + p.2.2^2 ≤ 2*(aZ p + 3*p.2.2^2) := by
  obtain ⟨m, n, j⟩ := p
  unfold aZ
  dsimp only
  split_ifs with h
  · nlinarith [sq_nonneg (m+n), sq_nonneg j, sq_nonneg m, sq_nonneg n]
  · have hj : 1 ≤ j^2 := by
      have h0 : j ≠ 0 := by rintro rfl; simp at h
      have := sq_pos_of_ne_zero h0; omega
    nlinarith [sq_nonneg (2*m+n+1), sq_nonneg (m+2*n+1), sq_nonneg (m+n+1)]

/-- Every squared FCC length is at least half the squared size of the index. -/
theorem qF_lower (i : Ix) :
    ((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2)/2 ≤ qF i := by
  have h := qZ_lower i.1
  have h' : ((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2) ≤ 2*(qZ i.1 : ℝ) := by exact_mod_cast h
  rw [qF_eq]; linarith

/-- Every squared HCP length is at least a sixth of the squared size of the index. -/
theorem abH_lower (i : Ix) :
    ((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2)/6 ≤ aH i + bH i := by
  have h := aZ_lower i.1
  have h' : ((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2)
      ≤ 2*((aZ i.1 : ℝ) + 3*(i.1.2.2:ℝ)^2) := by exact_mod_cast h
  rw [aH_eq, bH]; linarith

theorem aH_upper (i : Ix) :
    |aH i| ≤ 4*((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2) := by
  have h : |aZ i.1| ≤ 12*(i.1.1^2 + i.1.2.1^2 + i.1.2.2^2) := by
    obtain ⟨⟨m, n, j⟩, hi⟩ := i
    unfold aZ
    dsimp only
    split_ifs with h
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m+n), sq_nonneg (m-n), sq_nonneg j]
    · have hj : 1 ≤ j^2 := by
        have h0 : j ≠ 0 := by rintro rfl; simp at h
        have := sq_pos_of_ne_zero h0; omega
      have hm : |m| ≤ m^2 := by rw [← sq_abs]; exact Int.le_self_sq _
      have hn : |n| ≤ n^2 := by rw [← sq_abs]; exact Int.le_self_sq _
      have := abs_le.mp hm
      have := abs_le.mp hn
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m+n), sq_nonneg (m-n)]
  have h' : |(aZ i.1 : ℝ)| ≤ 12*((i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2) := by
    exact_mod_cast h
  rw [aH_eq, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith

theorem bH_upper (i : Ix) : bH i ≤ (i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2 := by
  unfold bH; nlinarith [sq_nonneg (i.1.1:ℝ), sq_nonneg (i.1.2.1:ℝ)]

theorem bH_nonneg (i : Ix) : 0 ≤ bH i := sq_nonneg _

theorem one_le_size (i : Ix) :
    (1:ℝ) ≤ (i.1.1:ℝ)^2 + (i.1.2.1:ℝ)^2 + (i.1.2.2:ℝ)^2 := by
  obtain ⟨⟨m, n, j⟩, hi⟩ := i
  have : 1 ≤ m^2 + n^2 + j^2 := by
    by_contra hc
    have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
    have hn : n = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
    have hj : j = 0 := by nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg j]
    exact hi (by simp [hm, hn, hj])
  exact_mod_cast this

theorem ncard_filter (P : ℤ × ℤ × ℤ → Prop) [DecidablePred P] (h : ∀ p, P p → p ≠ 0 ∧ p ∈ cube) :
    {i : Ix | P i.1}.ncard = (cube.filter P).card := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [mem_image, mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨(h _ hi).2, hi⟩
  · rintro ⟨_, hp⟩; exact ⟨⟨p, (h p hp).1⟩, hp, rfl⟩

theorem cube_of_qZ {p : ℤ × ℤ × ℤ} (h : qZ p < 3) : p ∈ cube := by
  have := qZ_lower p
  apply mem_cube <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

theorem cube_of_aZ {p : ℤ × ℤ × ℤ} (h : aZ p + 3*p.2.2^2 < 9) : p ∈ cube := by
  have := aZ_lower p
  apply mem_cube <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

/-- The FCC shells: twelve sites at squared length one, six at two, all others at three or more. -/
theorem shells_F : {i : Ix | qF i = 1}.ncard = 12 ∧ {i : Ix | qF i = 2}.ncard = 6 ∧
    ∀ i : Ix, qF i = 1 ∨ qF i = 2 ∨ 3 ≤ qF i := by
  have e1 : {i : Ix | qF i = 1} = {i : Ix | qZ i.1 = 1} := by
    ext i; simp only [mem_ofPred_eq, qF_eq]; norm_cast
  have e2 : {i : Ix | qF i = 2} = {i : Ix | qZ i.1 = 2} := by
    ext i; simp only [mem_ofPred_eq, qF_eq]; norm_cast
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [e1, ncard_filter (fun p => qZ p = 1)]
    · decide +kernel
    · exact fun p hp => ⟨by rintro rfl; simp [qZ] at hp, cube_of_qZ (by omega)⟩
  · rw [e2, ncard_filter (fun p => qZ p = 2)]
    · decide +kernel
    · exact fun p hp => ⟨by rintro rfl; simp [qZ] at hp, cube_of_qZ (by omega)⟩
  · rw [qF_eq]
    have h : qZ i.1 = 1 ∨ qZ i.1 = 2 ∨ 3 ≤ qZ i.1 := by
      by_contra hc
      have h1 := one_le_size i
      have h2 := qF_lower i
      rw [qF_eq] at h2
      have h3 : (0:ℝ) < (qZ i.1 : ℝ) := by linarith
      have h4 : 0 < qZ i.1 := by exact_mod_cast h3
      omega
    rcases h with h | h | h
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; exact_mod_cast h

theorem ab_iff (i : Ix) (a b : ℤ) :
    ((aH i, bH i) = ((a:ℝ)/3, (b:ℝ))) ↔ (aZ i.1 = a ∧ i.1.2.2^2 = b) := by
  rw [aH_eq, bH_eq, Prod.mk.injEq, div_left_inj' (by norm_num : (3:ℝ) ≠ 0)]
  norm_cast

/-- In the cube the coefficient pairs below three are the four listed ones. -/
theorem aZ_cases : ∀ p ∈ cube, p ≠ 0 → aZ p + 3*p.2.2^2 < 9 →
    (aZ p = 3 ∧ p.2.2^2 = 0) ∨ (aZ p = 0 ∧ p.2.2^2 = 1) ∨ (aZ p = 3 ∧ p.2.2^2 = 1) ∨
      (aZ p = -4 ∧ p.2.2^2 = 4) := by
  decide +kernel

theorem ncard_ab (a b : ℤ) (h0 : (a, b) ≠ (0, 0)) (h9 : a + 3*b < 9) :
    {i : Ix | (aH i, bH i) = ((a:ℝ)/3, (b:ℝ))}.ncard =
      (cube.filter fun p => aZ p = a ∧ p.2.2^2 = b).card := by
  rw [← ncard_filter (fun p => aZ p = a ∧ p.2.2^2 = b)]
  · congr 1; ext i; exact ab_iff i a b
  · rintro p ⟨h1, h2⟩
    refine ⟨?_, cube_of_aZ (by rw [h1, h2]; exact h9)⟩
    rintro rfl
    exact h0 (by simp [aZ] at h1 h2; simp [← h1, ← h2])

/-- The HCP shells: four coefficient pairs with 6, 6, 6 and 2 sites, all others at three or more. -/
theorem shells_H : {i : Ix | (aH i, bH i) = ((1:ℝ),(0:ℝ))}.ncard = 6 ∧
    {i : Ix | (aH i, bH i) = ((0:ℝ),(1:ℝ))}.ncard = 6 ∧
    {i : Ix | (aH i, bH i) = ((1:ℝ),(1:ℝ))}.ncard = 6 ∧
    {i : Ix | (aH i, bH i) = ((-4/3:ℝ),(4:ℝ))}.ncard = 2 ∧
    ∀ i : Ix, (aH i, bH i) ∈ ({(1,0),(0,1),(1,1),(-4/3,4)} : Set R2) ∨ 3 ≤ aH i + bH i := by
  have h1 := ncard_ab 3 0 (by simp) (by norm_num)
  have h2 := ncard_ab 0 1 (by simp) (by norm_num)
  have h3 := ncard_ab 3 1 (by simp) (by norm_num)
  have h4 := ncard_ab (-4) 4 (by simp) (by norm_num)
  rw [show (((3:ℤ):ℝ)/3, ((0:ℤ):ℝ)) = ((1:ℝ),(0:ℝ)) by norm_num] at h1
  rw [show (((0:ℤ):ℝ)/3, ((1:ℤ):ℝ)) = ((0:ℝ),(1:ℝ)) by norm_num] at h2
  rw [show (((3:ℤ):ℝ)/3, ((1:ℤ):ℝ)) = ((1:ℝ),(1:ℝ)) by norm_num] at h3
  rw [show (((-4:ℤ):ℝ)/3, ((4:ℤ):ℝ)) = ((-4/3:ℝ),(4:ℝ)) by norm_num] at h4
  refine ⟨h1.trans (by decide +kernel), h2.trans (by decide +kernel), h3.trans (by decide +kernel),
    h4.trans (by decide +kernel), fun i => ?_⟩
  by_cases h : aZ i.1 + 3*i.1.2.2^2 < 9
  · left
    have hc := aZ_cases i.1 (cube_of_aZ h) i.2 h
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hc with h | h | h | h
    · left; rw [(ab_iff i 3 0).2 h]; norm_num
    · right; left; rw [(ab_iff i 0 1).2 h]; norm_num
    · right; right; left; rw [(ab_iff i 3 1).2 h]; norm_num
    · right; right; right; rw [(ab_iff i (-4) 4).2 h]; norm_num
  · right
    have h' : (9:ℝ) ≤ (aZ i.1 : ℝ) + 3*(i.1.2.2:ℝ)^2 := by exact_mod_cast not_lt.mp h
    rw [aH_eq, bH]; linarith

/-- The squared length of an FCC site is its form times the squared spacing. -/
theorem fcc_length (z : ℝ) (i : Ix) :
    ‖Crystal.Branch.pt .F (z, z) i.1‖^2 = qF i*z^2 := by
  have h3 : (√3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : √(z^2 - z^2/3)^2 = z^2 - z^2/3 := Real.sq_sqrt (by nlinarith [sq_nonneg z])
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Crystal.Branch.pt, Crystal.Branch.off, Crystal.Branch.hcpH, qF, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination (z^2*((i.1.2.1:ℝ)/2 + (i.1.2.2:ℝ)/6)^2)*h3 + (i.1.2.2:ℝ)^2*hz

/-- The squared length of an HCP site is linear in the two squared spacings. -/
theorem hcp_length {z : R2} (hz : z ∈ Adm) (i : Ix) :
    ‖Crystal.Branch.pt .H z i.1‖^2 = ell (aH i) (bH i) z := by
  have h3 : (√3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hz' : √(z.2^2 - z.1^2/3)^2 = z.2^2 - z.1^2/3 := Real.sq_sqrt (by linarith [hz.2.2])
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  by_cases h : Even i.1.2.2
  · simp only [Crystal.Branch.pt, Crystal.Branch.off, Crystal.Branch.hcpH, aH, bH, ell, h,
      ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (z.1^2*((i.1.2.1:ℝ)/2)^2)*h3 + (i.1.2.2:ℝ)^2*hz'
  · simp only [Crystal.Branch.pt, Crystal.Branch.off, Crystal.Branch.hcpH, aH, bH, ell, h,
      ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (z.1^2*((i.1.2.1:ℝ)/2 + 1/6)^2)*h3 + (i.1.2.2:ℝ)^2*hz'

end Crystal.Pure
