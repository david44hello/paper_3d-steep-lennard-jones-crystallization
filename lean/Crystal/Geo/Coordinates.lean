-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs
public import Crystal.Defs.Contacts
public import Crystal.Branch.Defs

/-! Integer coordinates of close-packed layers: inner products, norms, and the pure crystals. -/

@[expose] public section
noncomputable section
open Set Metric
namespace Crystal.Geo

@[simp] theorem pos_zero_apply (P : Z3) : pos P 0 = ((P.1 : ℝ) + P.2.1/2)/3 := rfl
@[simp] theorem pos_one_apply (P : Z3) : pos P 1 = √3/6*P.2.1 := rfl
@[simp] theorem pos_two_apply (P : Z3) : pos P 2 = √(2/3)*P.2.2 := rfl

theorem ext_three {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem pos_add (P Q : Z3) : pos (P + Q) = pos P + pos Q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The position map as an additive homomorphism. -/
def posHom : Z3 →+ E3 := AddMonoidHom.mk' pos pos_add

@[simp] theorem posHom_apply (P : Z3) : posHom P = pos P := rfl
@[simp] theorem pos_zero : pos 0 = 0 := posHom.map_zero
theorem pos_neg (P : Z3) : pos (-P) = -pos P := posHom.map_neg P
theorem pos_sub (P Q : Z3) : pos (P - Q) = pos P - pos Q := posHom.map_sub P Q

theorem sq_sqrt_three : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
theorem sq_sqrt_two_thirds : √(2/3) * √(2/3) = (2/3 : ℝ) := Real.mul_self_sqrt (by norm_num)
theorem sqrt_two_thirds_pos : 0 < √(2/3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)

theorem inner_three (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_three (x : E3) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_three]
  ring

/-- Inner products of sites are integers divided by 18. -/
theorem inner_pos (P Q : Z3) : inner ℝ (pos P) (pos Q) = (B P Q : ℝ)/18 := by
  have h1 := sq_sqrt_three
  have h2 := sq_sqrt_two_thirds
  simp only [inner_three, pos_zero_apply, pos_one_apply, pos_two_apply, B]
  push_cast
  linear_combination ((P.2.1 : ℝ) * Q.2.1 / 36) * h1 + ((P.2.2 : ℝ) * Q.2.2) * h2

theorem B_self (P : Z3) : B P P = 2 * N P := by simp only [B, N]; ring

/-- Nine times the squared norm of a site is an integer form. -/
theorem norm_pos (P : Z3) : ‖pos P‖^2 = (N P : ℝ)/9 := by
  rw [← real_inner_self_eq_norm_sq, inner_pos, B_self]
  push_cast
  ring

theorem N_sub (P Q : Z3) : N (P - Q) = N P + N Q - B P Q := by
  simp only [N, B, Prod.fst_sub, Prod.snd_sub]; ring

theorem N_add (P Q : Z3) : N (P + Q) = N P + N Q + B P Q := by
  simp only [N, B, Prod.fst_add, Prod.snd_add]; ring

theorem N_neg (P : Z3) : N (-P) = N P := by
  simp only [N, Prod.fst_neg, Prod.snd_neg]; ring

theorem N_sub_comm (P Q : Z3) : N (P - Q) = N (Q - P) := by rw [← N_neg, neg_sub]

theorem N_nonneg (P : Z3) : 0 ≤ N P := by
  simp only [N]; nlinarith [sq_nonneg (P.1 + P.2.1), sq_nonneg P.1, sq_nonneg P.2.1, sq_nonneg P.2.2]

theorem N_eq_zero {P : Z3} : N P = 0 ↔ P = 0 := by
  constructor
  · intro h
    obtain ⟨p, q, k⟩ := P
    simp only [N] at h
    have hk : k^2 = 0 := by nlinarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q, sq_nonneg k]
    have hq : q^2 = 0 := by nlinarith [sq_nonneg (2*p + q), sq_nonneg k, sq_nonneg q]
    have hp : p^2 = 0 := by nlinarith [sq_nonneg (2*q + p), sq_nonneg k, sq_nonneg p]
    rw [pow_eq_zero_iff two_ne_zero] at hk hq hp
    rw [hk, hq, hp]
    rfl
  · rintro rfl
    simp [N]

theorem pos_inj : Function.Injective pos := by
  intro P Q h
  have h0 : (N (P - Q) : ℝ)/9 = 0 := by rw [← norm_pos, pos_sub, h]; simp
  have h1 : N (P - Q) = 0 := by exact_mod_cast (by linarith : (N (P - Q) : ℝ) = 0)
  exact sub_eq_zero.mp (N_eq_zero.mp h1)

theorem dist_pos (P Q : Z3) : dist (pos P) (pos Q)^2 = (N (P - Q) : ℝ)/9 := by
  rw [dist_eq_norm, ← pos_sub, norm_pos]

/-- The norm of a site from its integer form. -/
theorem norm_pos_eq (P : Z3) : ‖pos P‖ = √((N P : ℝ)/9) := by
  rw [← norm_pos, Real.sqrt_sq (norm_nonneg _)]

theorem dist_pos_eq (P Q : Z3) : dist (pos P) (pos Q) = √((N (P - Q) : ℝ)/9) := by
  rw [← dist_pos, Real.sqrt_sq dist_nonneg]

theorem norm_pos_eq_one {P : Z3} : ‖pos P‖ = 1 ↔ N P = 9 := by
  rw [norm_pos_eq, Real.sqrt_eq_one]
  constructor
  · intro h
    exact_mod_cast (by linarith : (N P : ℝ) = 9)
  · intro h
    rw [h]; norm_num

theorem dist_pos_eq_one {P Q : Z3} : dist (pos P) (pos Q) = 1 ↔ nz P Q := by
  rw [dist_eq_norm, ← pos_sub, norm_pos_eq_one, nz]

theorem dist_pos_eq_sqrt_two {P Q : Z3} : dist (pos P) (pos Q) = √2 ↔ fz P Q := by
  have h2 : (0 : ℝ) ≤ (N (P - Q) : ℝ)/9 :=
    div_nonneg (by exact_mod_cast N_nonneg _) (by norm_num)
  rw [dist_pos_eq, Real.sqrt_inj h2 (by norm_num), fz]
  constructor
  · intro h
    exact_mod_cast (by linarith : (N (P - Q) : ℝ) = 18)
  · intro h
    rw [h]; norm_num

/-- The height of a site bounds its norm from below. -/
theorem layer_le_norm (P : Z3) : |(P.2.2 : ℝ)| * √(2/3) ≤ ‖pos P‖ := by
  have h2 : ‖pos P 2‖ ≤ ‖pos P‖ := PiLp.norm_apply_le (pos P) 2
  rw [pos_two_apply, Real.norm_eq_abs, abs_mul, abs_of_pos sqrt_two_thirds_pos] at h2
  linarith

/-! ### Barlow words and the two pure crystals -/

theorem mem_bar {σ : ℤ → ZMod 3} {P : Z3} : pos P ∈ Bar σ ↔ P ∈ Site σ :=
  pos_inj.mem_set_image

theorem exists_eq_val_add (t : ZMod 3) {p : ℤ} (h : (p : ZMod 3) = t) :
    ∃ m : ℤ, p = 3*m + (t.val : ℤ) := by
  have h1 : ((p - (t.val : ℤ) : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1
  exact ⟨m, by push_cast at hm; linarith⟩

theorem cast_three_mul_add (m a : ℤ) : ((3*m + a : ℤ) : ZMod 3) = a := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  push_cast
  rw [h3, zero_mul, zero_add]

theorem cast_val_add (t : ZMod 3) (m : ℤ) : ((3*m + (t.val : ℤ) : ℤ) : ZMod 3) = t := by
  rw [cast_three_mul_add]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- Layers in integer coordinates give the same packings as the letters of a word. -/
theorem bar_eq (σ : ℤ → ZMod 3) : Bar σ = barlow σ := by
  have hv : ∀ k, ((Fin.val (n := 3) (σ k) : ℕ) : ℝ) = ((σ k).val : ℝ) := fun _ => rfl
  ext x
  constructor
  · rintro ⟨⟨p, q, k⟩, ⟨hp, hq⟩, rfl⟩
    obtain ⟨m, hm⟩ := exists_eq_val_add _ hp
    obtain ⟨n, hn⟩ := exists_eq_val_add _ hq
    simp only at hm hn
    refine ⟨m, n, k, ?_, ?_, ?_⟩
    · rw [pos_zero_apply, hv, hm, hn]; push_cast; ring
    · rw [pos_one_apply, hv, hn]; push_cast; ring
    · rw [pos_two_apply]; ring
  · rintro ⟨m, n, k, h0, h1, h2⟩
    rw [hv] at h0 h1
    refine ⟨(3*m + ((σ k).val : ℤ), 3*n + ((σ k).val : ℤ), k),
      ⟨cast_val_add _ _, cast_val_add _ _⟩, ext_three ?_ ?_ ?_⟩
    · rw [h0, pos_zero_apply]; push_cast; ring
    · rw [h1, pos_one_apply]; push_cast; ring
    · rw [h2, pos_two_apply]; ring

theorem site_wF {P : Z3} : P ∈ Site wF ↔
    ∃ m n : ℤ, P = (3*m + P.2.2, 3*n + P.2.2, P.2.2) := by
  obtain ⟨p, q, k⟩ := P
  constructor
  · rintro ⟨hp, hq⟩
    simp only [wF] at hp hq
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k p 3).mp hp.symm
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k q 3).mp hq.symm
    refine ⟨m, n, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    push_cast at hm hn
    constructor <;> linarith
  · rintro ⟨m, n, h⟩
    rw [h]
    exact ⟨cast_three_mul_add _ _, cast_three_mul_add _ _⟩

theorem site_wH {P : Z3} : P ∈ Site wH ↔ ∃ m n : ℤ,
    P = (3*m + Branch.off .H P.2.2, 3*n + Branch.off .H P.2.2, P.2.2) := by
  obtain ⟨p, q, k⟩ := P
  have hw : ∀ k, wH k = ((Branch.off .H k : ℤ) : ZMod 3) := fun k => by
    simp only [wH, Branch.off]; split_ifs <;> simp
  constructor
  · rintro ⟨hp, hq⟩
    simp only [hw] at hp hq
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ p 3).mp hp.symm
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ q 3).mp hq.symm
    refine ⟨m, n, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    push_cast at hm hn
    constructor <;> linarith
  · rintro ⟨m, n, h⟩
    rw [h]
    refine ⟨?_, ?_⟩
    · simp only [hw]; exact cast_three_mul_add _ _
    · simp only [hw]; exact cast_three_mul_add _ _

/-- The word of period two gives the ideal hexagonal close packing. -/
theorem bar_wH_eq_hcp : Bar wH = hcp 1 √(2/3) := by
  ext x
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨m, n, h⟩ := site_wH.mp hP
    set k := P.2.2 with hk
    rw [h]
    rcases Int.even_or_odd' k with ⟨l, hl | hl⟩
    · have ho : Branch.off .H k = 0 := by simp [Branch.off, hl]
      refine ⟨m, n, l, 0, Or.inl rfl, ?_, ?_, ?_⟩
      · simp only [pos_zero_apply, ho]; push_cast; ring
      · simp only [pos_one_apply, ho]; push_cast; ring
      · simp only [pos_two_apply]; rw [hl]; push_cast; ring
    · have ho : Branch.off .H k = 1 := by simp [Branch.off, hl]
      refine ⟨m, n, l, 1, Or.inr rfl, ?_, ?_, ?_⟩
      · simp only [pos_zero_apply, ho]; push_cast; ring
      · simp only [pos_one_apply, ho]; push_cast; ring
      · simp only [pos_two_apply]; rw [hl]; push_cast; ring
  · rintro ⟨m, n, l, t, ht | ht, h0, h1, h2⟩
    · have ho : Branch.off .H (2*l) = 0 := by simp [Branch.off]
      refine ⟨(3*m, 3*n, 2*l), site_wH.mpr ⟨m, n, by simp [ho]⟩, ext_three ?_ ?_ ?_⟩
      · rw [h0, pos_zero_apply, ht]; push_cast; ring
      · rw [h1, pos_one_apply, ht]; push_cast; ring
      · rw [h2, pos_two_apply, ht]; push_cast; ring
    · have ho : Branch.off .H (2*l+1) = 1 := by simp [Branch.off]
      refine ⟨(3*m+1, 3*n+1, 2*l+1), site_wH.mpr ⟨m, n, by simp [ho]⟩, ext_three ?_ ?_ ?_⟩
      · rw [h0, pos_zero_apply, ht]; push_cast; ring
      · rw [h1, pos_one_apply, ht]; push_cast; ring
      · rw [h2, pos_two_apply, ht]; push_cast; ring

/-- The rotation that carries the layers of the cubic crystal to its cubic axes. -/
def cubicLin : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[(√2)⁻¹*x 0 + (√6)⁻¹*x 1 - (√3)⁻¹*x 2, (√2)⁻¹*x 0 - (√6)⁻¹*x 1 + (√3)⁻¹*x 2,
    2*(√6)⁻¹*x 1 + (√3)⁻¹*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem cubicLin_norm (x : E3) : ‖cubicLin x‖ = ‖x‖ := by
  have h2 : (√2)⁻¹^2 = (1/2 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : (√3)⁻¹^2 = (1/3 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6 : (√6)⁻¹^2 = (1/6 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_three, norm_sq_three]
  change ((√2)⁻¹*x 0 + (√6)⁻¹*x 1 - (√3)⁻¹*x 2)^2 + ((√2)⁻¹*x 0 - (√6)⁻¹*x 1 + (√3)⁻¹*x 2)^2
    + (2*(√6)⁻¹*x 1 + (√3)⁻¹*x 2)^2 = _
  linear_combination (2*x 0^2)*h2 + (3*x 2^2)*h3 + (6*x 1^2)*h6

/-- The same rotation as a linear isometry onto the space. -/
def cubicRot : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨cubicLin, cubicLin_norm⟩ rfl

theorem cubicRot_apply (x : E3) : cubicRot x = cubicLin x := rfl

theorem cubicRot_pos (a b k : ℤ) : cubicRot (pos (3*a + k, 3*b + k, k)) =
    !₂[((a + b : ℤ) : ℝ)/√2, ((a + k : ℤ) : ℝ)/√2, ((b + k : ℤ) : ℝ)/√2] := by
  have e6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have e23 : √(2/3) = √2 / √3 := Real.sqrt_div (by norm_num) _
  have h2 : √2 ≠ 0 := by positivity
  have h3 : √3 ≠ 0 := by positivity
  have h22 : √2^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h33 : √3^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [cubicRot_apply]
  refine ext_three ?_ ?_ ?_
  · change (√2)⁻¹*pos _ 0 + (√6)⁻¹*pos _ 1 - (√3)⁻¹*pos _ 2 = ((a + b : ℤ) : ℝ)/√2
    simp only [pos_zero_apply, pos_one_apply, pos_two_apply, e6, e23]
    field_simp
    push_cast
    ring_nf
    simp only [h22, h33]
    ring
  · change (√2)⁻¹*pos _ 0 - (√6)⁻¹*pos _ 1 + (√3)⁻¹*pos _ 2 = ((a + k : ℤ) : ℝ)/√2
    simp only [pos_zero_apply, pos_one_apply, pos_two_apply, e6, e23]
    field_simp
    push_cast
    ring_nf
    simp only [h22, h33]
    ring
  · change 2*(√6)⁻¹*pos _ 1 + (√3)⁻¹*pos _ 2 = ((b + k : ℤ) : ℝ)/√2
    simp only [pos_one_apply, pos_two_apply, e6, e23]
    field_simp
    push_cast
    ring_nf
    simp only [h22, h33]
    ring

/-- The word of period three gives the face-centred cubic crystal, after a rotation. -/
theorem bar_wF_eq_fcc : cubicRot '' Bar wF = fcc 1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨m, n, h⟩ := site_wF.mp hP
    rw [h, cubicRot_pos]
    refine ⟨![m + n, m + P.2.2, n + P.2.2], ⟨m + n + P.2.2, by simp; ring⟩, fun i => ?_⟩
    fin_cases i <;> simp
  · rintro ⟨j, ⟨s, hs⟩, hx⟩
    refine ⟨_, ⟨(3*(s - j 2) + (s - j 0), 3*(s - j 1) + (s - j 0), s - j 0),
      site_wF.mpr ⟨s - j 2, s - j 1, rfl⟩, rfl⟩, ?_⟩
    rw [cubicRot_pos]
    refine ext_three ?_ ?_ ?_
    · rw [hx 0]
      change ((s - j 2 + (s - j 1) : ℤ) : ℝ)/√2 = _
      rw [show s - j 2 + (s - j 1) = j 0 by linarith]; ring
    · rw [hx 1]
      change ((s - j 2 + (s - j 0) : ℤ) : ℝ)/√2 = _
      rw [show s - j 2 + (s - j 0) = j 1 by linarith]; ring
    · rw [hx 2]
      change ((s - j 1 + (s - j 0) : ℤ) : ℝ)/√2 = _
      rw [show s - j 1 + (s - j 0) = j 2 by linarith]; ring

/-! ### The stretched crystals -/

/-- The diagonal linear map that stretches the layers by `z.1` and fits the slanted contacts. -/
def str (z : ℝ × ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[z.1 * x 0, z.1 * x 1, Branch.hcpH z / √(2/3) * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem str_zero_apply (z : ℝ × ℝ) (x : E3) : str z x 0 = z.1 * x 0 := rfl
theorem str_one_apply (z : ℝ × ℝ) (x : E3) : str z x 1 = z.1 * x 1 := rfl
theorem str_two_apply (z : ℝ × ℝ) (x : E3) : str z x 2 = Branch.hcpH z / √(2/3) * x 2 := rfl

theorem pt_eq_str (c : Branch.Cr) (z : ℝ × ℝ) (m n j : ℤ) : Branch.pt c z (m, n, j) =
    str z (pos (3*m + Branch.off c j, 3*n + Branch.off c j, j)) := by
  have h := sqrt_two_thirds_pos.ne'
  refine ext_three ?_ ?_ ?_
  · rw [str_zero_apply, pos_zero_apply]
    change z.1*((m : ℝ) + n/2 + Branch.off c j/2) = _
    push_cast; ring
  · rw [str_one_apply, pos_one_apply]
    change z.1*(√3/2*n + √3/6*Branch.off c j) = _
    push_cast; ring
  · rw [str_two_apply, pos_two_apply]
    change (j : ℝ)*Branch.hcpH z = _
    field_simp

theorem pt_F (z : ℝ × ℝ) (m n j : ℤ) :
    Branch.pt .F z (m, n, j) = str z (pos (3*m + j, 3*n + j, j)) := pt_eq_str .F z m n j

theorem pt_H (z : ℝ × ℝ) (m n j : ℤ) : Branch.pt .H z (m, n, j) =
    str z (pos (3*m + (if Even j then 0 else 1), 3*n + (if Even j then 0 else 1), j)) :=
  pt_eq_str .H z m n j

/-- The sites of the stretched cubic crystal are the stretched layers. -/
theorem range_pt_F (z : ℝ × ℝ) : range (Branch.pt .F z) = str z '' Bar wF := by
  ext x
  constructor
  · rintro ⟨⟨m, n, j⟩, rfl⟩
    exact ⟨_, ⟨_, site_wF.mpr ⟨m, n, rfl⟩, rfl⟩, (pt_F z m n j).symm⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨m, n, h⟩ := site_wF.mp hP
    exact ⟨(m, n, P.2.2), by rw [pt_F, ← h]⟩

/-- The sites of the stretched hexagonal crystal are the stretched layers. -/
theorem range_pt_H (z : ℝ × ℝ) : range (Branch.pt .H z) = str z '' Bar wH := by
  ext x
  constructor
  · rintro ⟨⟨m, n, j⟩, rfl⟩
    exact ⟨_, ⟨_, site_wH.mpr ⟨m, n, rfl⟩, rfl⟩, (pt_eq_str .H z m n j).symm⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨m, n, h⟩ := site_wH.mp hP
    exact ⟨(m, n, P.2.2), by rw [pt_eq_str, ← h]⟩

end Crystal.Geo
