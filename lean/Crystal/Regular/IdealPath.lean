-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.IdealCells

/-! Two sites of an ideal stacking are joined by a short path of contacts. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Regular
open Crystal.Branch

/-! ### Steps inside a layer -/

/-- The squared length of a planar lattice vector. -/
def nv (m n : ℤ) : ℤ := m^2 + m*n + n^2

theorem nv_nonneg (m n : ℤ) : 0 ≤ nv m n := by
  unfold nv; nlinarith [sq_nonneg (2*m+n), sq_nonneg n]

/-- Every nonzero lattice vector becomes shorter after one unit step. -/
theorem exists_step {m n : ℤ} (h : ¬ (m = 0 ∧ n = 0)) :
    ∃ u v : ℤ, nv u v = 1 ∧ nv (m-u) (n-v) < nv m n := by
  have h1 : 2 ≤ 2*m+n ∨ 2*m+n ≤ -2 ∨ 2 ≤ m+2*n ∨ m+2*n ≤ -2 ∨ 2 ≤ m-n ∨ m-n ≤ -2 := by omega
  unfold nv
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨1, 0, by norm_num, by nlinarith⟩
  · exact ⟨-1, 0, by norm_num, by nlinarith⟩
  · exact ⟨0, 1, by norm_num, by nlinarith⟩
  · exact ⟨0, -1, by norm_num, by nlinarith⟩
  · exact ⟨1, -1, by norm_num, by nlinarith⟩
  · exact ⟨-1, 1, by norm_num, by nlinarith⟩

/-- A path of unit steps to a lattice vector that never leaves the disc of this vector. -/
theorem lattice_path (R : ℤ × ℤ → ℤ × ℤ → Prop)
    (hR : ∀ m n u v : ℤ, nv u v = 1 → R (m-u, n-v) (m, n)) (M : ℕ) :
    ∀ m n : ℤ, (nv m n).toNat ≤ M →
      Relation.ReflTransGen (fun p q => R p q ∧ nv q.1 q.2 ≤ M) (0,0) (m, n) := by
  suffices h : ∀ N : ℕ, ∀ m n : ℤ, (nv m n).toNat = N → N ≤ M →
      Relation.ReflTransGen (fun p q => R p q ∧ nv q.1 q.2 ≤ M) (0,0) (m, n) from
    fun m n hmn => h _ m n rfl hmn
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m n hN hM
    by_cases h0 : m = 0 ∧ n = 0
    · rw [h0.1, h0.2]
    obtain ⟨u, v, h1, h2⟩ := exists_step h0
    have h3 := nv_nonneg m n
    have h4 := nv_nonneg (m-u) (n-v)
    refine (ih (nv (m-u) (n-v)).toNat (by omega) (m-u) (n-v) rfl (by omega)).tail
      ⟨hR m n u v h1, ?_⟩
    dsimp only
    omega

/-! ### The pole -/

variable {c : ℤ → ℤ}

/-- A site of each layer at planar distance at most `1/√3` from the origin; consecutive ones are in
contact. -/
def pole (c : ℤ → ℤ) (j : ℤ) : Ix := (if c j = 2 then -1 else 0, 0, j)

theorem letter_cases (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) (j : ℤ) : c j = 0 ∨ c j = 1 ∨ c j = 2 := by
  have := h j; omega

theorem pole_zero (h0 : c 0 = 0) : pole c 0 = 0 := by simp [pole, h0]

theorem q3_pole_le (h0 : c 0 = 0) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) (j : ℤ) :
    q3 c 0 (pole c j) ≤ 1 + 2*j^2 := by
  unfold q3 pole p3
  rcases letter_cases h j with e | e | e <;> simp [h0, e]

theorem q3_pole_succ (hw : IsWord c) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) (j : ℤ) :
    q3 c (pole c j) (pole c (j+1)) = 3 := by
  have h1 := hw j
  unfold q3 pole p3
  rcases letter_cases h j with e | e | e <;> rcases letter_cases h (j+1) with e' | e' | e' <;>
    simp [e, e'] at h1 ⊢

/-- The path along the pole. -/
theorem pole_path (h0 : c 0 = 0) (hw : IsWord c) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) (J : ℤ) :
    Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ q3 c 0 q ≤ 1 + 2*J^2) 0 (pole c J) := by
  have key : ∀ n : ℕ, (n:ℤ)^2 ≤ J^2 →
      Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ q3 c 0 q ≤ 1 + 2*J^2) 0 (pole c n) ∧
      Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ q3 c 0 q ≤ 1 + 2*J^2) 0 (pole c (-n)) := by
    intro n
    induction n with
    | zero => intro _; simp [pole_zero h0, Relation.ReflTransGen.refl]
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have hn0 : (0:ℤ) ≤ n := Int.natCast_nonneg n
      obtain ⟨h1, h2⟩ := ih (by nlinarith)
      refine ⟨h1.tail ⟨q3_pole_succ hw h _, ?_⟩, h2.tail ⟨?_, ?_⟩⟩
      · linarith [q3_pole_le h0 h (n+1)]
      · have := q3_pole_succ hw h (-(n+1))
        rwa [show -((n:ℤ)+1)+1 = -n by ring, q3_comm] at this
      · have := q3_pole_le h0 h (-(n+1))
        nlinarith
  rcases Int.natAbs_eq J with e | e
  · have := (key J.natAbs (by rw [Int.natAbs_sq])).1
    rwa [← e] at this
  · have := (key J.natAbs (by rw [Int.natAbs_sq])).2
    rwa [← e] at this

/-! ### Distances along a layer -/

/-- The site of layer `J` at the lattice vector `p` from the pole. -/
def poleAt (c : ℤ → ℤ) (J : ℤ) (p : ℤ × ℤ) : Ix := ((pole c J).1 + p.1, p.2, J)

theorem q3_poleAt_step (J m n u v : ℤ) (h : nv u v = 1) :
    q3 c (poleAt c J (m-u, n-v)) (poleAt c J (m, n)) = 3 := by
  unfold nv at h
  simp only [q3, poleAt, p3, sub_self]
  linear_combination 3*h

/-- The squared distance from the origin, compared with the length of the lattice vector. -/
theorem q3_poleAt (h0 : c 0 = 0) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) (J m n : ℤ) :
    ∃ e l : ℤ, (e = 0 ∧ l = 0 ∨ e = 1) ∧ l^2 ≤ 4*(3*nv m n) ∧
      q3 c 0 (poleAt c J (m, n)) = e + l + 3*nv m n + 2*J^2 := by
  unfold q3 poleAt pole p3 nv
  rcases letter_cases h J with e | e | e
  · refine ⟨0, 0, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · nlinarith [sq_nonneg (2*m+n), sq_nonneg n]
    · simp [h0, e]
  · refine ⟨1, 3*(m+n), Or.inr rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg (m-n)]
    · simp [h0, e]; ring
  · refine ⟨1, 3*n, Or.inr rfl, ?_, ?_⟩
    · nlinarith [sq_nonneg (2*m+n)]
    · simp [h0, e]; ring

/-- Sites closer to the pole than a given site are not much further from the origin. -/
theorem q3_poleAt_le (h0 : c 0 = 0) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) {J m n m' n' : ℤ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hq : (q3 c 0 (poleAt c J (m, n)) : ℝ) ≤ 3*ρ^2) (hn : nv m' n' ≤ nv m n) :
    (q3 c 0 (poleAt c J (m', n')) : ℝ) ≤ 3*(ρ+6/5)^2 := by
  obtain ⟨e, l, h1, h2, h3⟩ := q3_poleAt h0 h J m n
  obtain ⟨e', l', h1', h2', h3'⟩ := q3_poleAt h0 h J m' n'
  rw [h3] at hq
  rw [h3']
  have k2 : (l:ℝ)^2 ≤ 4*(3*(nv m n : ℝ)) := by exact_mod_cast h2
  have k2' : (l':ℝ)^2 ≤ 4*(3*(nv m' n' : ℝ)) := by exact_mod_cast h2'
  have kn : (nv m' n' : ℝ) ≤ nv m n := by exact_mod_cast hn
  have k0 : (0:ℝ) ≤ nv m' n' := by exact_mod_cast nv_nonneg m' n'
  push_cast at hq ⊢
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t^2 = 3*(nv m n : ℝ) :=
    ⟨√(3*(nv m n : ℝ)), sqrt_nonneg _, sq_sqrt (by linarith)⟩
  have hl : -(2*t) ≤ (l:ℝ) := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).1
  have hl' : (l':ℝ) ≤ 2*t := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have he' : (e':ℝ) ≤ 1 := by
    rcases h1' with ⟨h, -⟩ | h <;> rw [h] <;> norm_num
  -- the bound `t ≤ √3 ρ + 1`, with `√3` replaced by a rational number
  have hs3 : √3^2 = 3 := sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := sqrt_nonneg _
  have hs1 : √3 ≤ 1.75 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have hJ := sq_nonneg (J:ℝ)
  have hsρ : 0 ≤ √3*ρ := by positivity
  have hsρ' : (√3*ρ)^2 = 3*ρ^2 := by rw [mul_pow, hs3]
  have hlast : √3*ρ ≤ 1.75*ρ := mul_le_mul_of_nonneg_right hs1 hρ
  rcases h1 with ⟨he, hl0⟩ | he
  · rw [he, hl0] at hq
    push_cast at hq
    have h4 : t ≤ √3*ρ := (abs_le_of_sq_le_sq' (by nlinarith) hsρ).2
    nlinarith
  · rw [he] at hq
    push_cast at hq
    have h4 : t - 1 ≤ √3*ρ := (abs_le_of_sq_le_sq' (by nlinarith) hsρ).2
    nlinarith

/-- A path of contacts from the origin in a stacking with normalized letters. -/
theorem path_from_origin (h0 : c 0 = 0) (hw : IsWord c) (h : ∀ j, 0 ≤ c j ∧ c j ≤ 2) {k : Ix} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hq : (q3 c 0 k : ℝ) ≤ 3*ρ^2) :
    Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ (q3 c 0 q : ℝ) ≤ 3*(ρ+6/5)^2) 0 k := by
  obtain ⟨m, hm⟩ : ∃ m, m = k.1 - (pole c k.2.2).1 := ⟨_, rfl⟩
  have hk : poleAt c k.2.2 (m, k.2.1) = k := by
    unfold poleAt
    rw [hm]
    ext <;> simp
  have h1 : (2*(k.2.2:ℝ)^2) ≤ 3*ρ^2 := by
    refine le_trans ?_ hq
    unfold q3
    have : (0:ℝ) ≤ p3 (c k.2.2 - c (0:Ix).2.2) (k.1-(0:Ix).1) (k.2.1-(0:Ix).2.1) := by
      exact_mod_cast p3_nonneg _ _ _
    push_cast at this ⊢
    simp only [Prod.snd_zero, Int.cast_zero, sub_zero] at this ⊢
    linarith
  have p1 : Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ (q3 c 0 q : ℝ) ≤ 3*(ρ+6/5)^2)
      0 (pole c k.2.2) := by
    refine Relation.ReflTransGen.mono (fun p q hpq => ?_) _ _ (pole_path h0 hw h k.2.2)
    refine ⟨hpq.1, ?_⟩
    have h2 : (q3 c 0 q : ℝ) ≤ 1 + 2*(k.2.2:ℝ)^2 := by exact_mod_cast hpq.2
    nlinarith
  have p2 : Relation.ReflTransGen (fun p q => q3 c p q = 3 ∧ (q3 c 0 q : ℝ) ≤ 3*(ρ+6/5)^2)
      (poleAt c k.2.2 (0, 0)) (poleAt c k.2.2 (m, k.2.1)) := by
    refine Relation.ReflTransGen.lift (poleAt c k.2.2) (fun p q hpq => ?_) _ _
      (lattice_path (fun p q => q3 c (poleAt c k.2.2 p) (poleAt c k.2.2 q) = 3)
        (fun m n u v huv => q3_poleAt_step k.2.2 m n u v huv) (nv m k.2.1).toNat m k.2.1 le_rfl)
    refine ⟨hpq.1, q3_poleAt_le h0 h (m := m) (n := k.2.1) hρ (by rw [hk]; exact hq) ?_⟩
    have h3 := hpq.2
    rwa [Int.toNat_of_nonneg (nv_nonneg _ _)] at h3
  have h4 : poleAt c k.2.2 (0, 0) = pole c k.2.2 := by
    unfold poleAt pole; simp
  rw [hk, h4] at p2
  exact p1.trans p2

theorem isWord_red {a : ℤ → ℤ} (ha : IsWord a) (i : Ix) : IsWord (red a i) := by
  intro j
  have h := ha (i.2.2 + j)
  unfold red
  rw [← add_assoc]
  omega

/-- Two sites of an ideal stacking at distance at most `ρ` are joined by a path of contacts that
stays within distance `ρ + 6/5` of the first one. -/
theorem ideal_path {a : ℤ → ℤ} (ha : IsWord a) {i k : Ix} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : (q3 a i k : ℝ) ≤ 3*ρ^2) :
    Relation.ReflTransGen (fun p q => q3 a p q = 3 ∧ (q3 a i q : ℝ) ≤ 3*(ρ+6/5)^2) i k := by
  have hn := isNormal_red ha i
  rw [← q3_mv a i, mv_self] at h
  have p1 : Relation.ReflTransGen (fun p q => q3 a p q = 3 ∧ (q3 a i q : ℝ) ≤ 3*(ρ+6/5)^2)
      ((mv a i).symm 0) ((mv a i).symm (mv a i k)) := by
    refine Relation.ReflTransGen.lift (mv a i).symm (fun p q hpq => ?_) _ _
      (path_from_origin hn.zero (isWord_red ha i) hn.bound hρ h)
    have e1 := q3_mv a i ((mv a i).symm p) ((mv a i).symm q)
    have e2 := q3_mv a i i ((mv a i).symm q)
    rw [Equiv.apply_symm_apply] at e1 e2
    rw [Equiv.apply_symm_apply] at e1
    rw [mv_self] at e2
    exact ⟨e1 ▸ hpq.1, e2 ▸ hpq.2⟩
  rwa [Equiv.symm_apply_apply, ← mv_self a i, Equiv.symm_apply_apply] at p1

end Crystal.Regular
