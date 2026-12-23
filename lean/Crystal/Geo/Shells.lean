-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Coordinates

/-! The first shells around a site, as lists of integer triples. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Geo

variable {σ : ℤ → ZMod 3} {P Δ : Z3}

theorem eps_eq (σ : ℤ → ZMod 3) (i : ℤ) : eps σ i = 1 ∨ eps σ i = -1 := by
  unfold eps; split_ifs <;> simp

theorem up_eq (σ : ℤ → ZMod 3) (P : Z3) : up σ P = 1 ∨ up σ P = -1 := eps_eq _ _

theorem dn_eq (σ : ℤ → ZMod 3) (P : Z3) : dn σ P = 1 ∨ dn σ P = -1 := by
  unfold dn; rcases eps_eq σ (P.2.2 - 1) with h | h <;> simp [h]

theorem up_mem (σ : ℤ → ZMod 3) (P : Z3) : up σ P ∈ ({1, -1} : Finset ℤ) := by
  simpa using up_eq σ P

theorem dn_mem (σ : ℤ → ZMod 3) (P : Z3) : dn σ P ∈ ({1, -1} : Finset ℤ) := by
  simpa using dn_eq σ P

theorem letter_step : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide

theorem cast_eps (h : Adj σ) (i : ℤ) : ((eps σ i : ℤ) : ZMod 3) = σ (i+1) - σ i := by
  unfold eps
  split_ifs with h1
  · rw [h1]; push_cast; ring
  · rcases letter_step _ _ (h i) with h2 | h2
    · exact absurd h2 h1
    · rw [h2]; push_cast; ring

theorem cast_up (h : Adj σ) (P : Z3) : ((up σ P : ℤ) : ZMod 3) = σ (P.2.2 + 1) - σ P.2.2 :=
  cast_eps h _

theorem cast_dn (h : Adj σ) (P : Z3) : ((dn σ P : ℤ) : ZMod 3) = σ (P.2.2 + -1) - σ P.2.2 := by
  unfold dn
  push_cast
  rw [cast_eps h, sub_add_cancel, sub_eq_add_neg P.2.2 1]
  ring

theorem site_add_iff (hP : P ∈ Site σ) : P + Δ ∈ Site σ ↔
    (Δ.1 : ZMod 3) = σ (P.2.2 + Δ.2.2) - σ P.2.2 ∧
    (Δ.2.1 : ZMod 3) = σ (P.2.2 + Δ.2.2) - σ P.2.2 := by
  obtain ⟨h1, h2⟩ := hP
  constructor
  · rintro ⟨h3, h4⟩
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at h3 h4
    rw [h1] at h3
    rw [h2] at h4
    exact ⟨eq_sub_of_add_eq' h3, eq_sub_of_add_eq' h4⟩
  · rintro ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; rw [h1, h3]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; rw [h2, h4]; ring

/-- The residues of a difference of sites whose layers differ by at most one. -/
def Residue (ε ε' : ℤ) (Δ : Z3) : Prop := (Δ.1 - Δ.2.1) % 3 = 0 ∧ (Δ.2.2 = 0 → Δ.1 % 3 = 0) ∧
  (Δ.2.2 = 1 → (Δ.1 - ε) % 3 = 0) ∧ (Δ.2.2 = -1 → (Δ.1 - ε') % 3 = 0)

instance (ε ε' : ℤ) (Δ : Z3) : Decidable (Residue ε ε' Δ) := by unfold Residue; infer_instance

theorem emod_three_of_cast {a b : ℤ} (h : (a : ZMod 3) = b) : (a - b) % 3 = 0 := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub b a 3).mp h.symm
  exact Int.emod_eq_zero_of_dvd (by exact_mod_cast h1)

theorem cast_of_emod_three {a b : ℤ} (h : (a - b) % 3 = 0) : (a : ZMod 3) = b :=
  ((ZMod.intCast_eq_intCast_iff_dvd_sub b a 3).mpr
    (by exact_mod_cast Int.dvd_of_emod_eq_zero h)).symm

theorem site_residue (h : Adj σ) (hP : P ∈ Site σ) (hQ : P + Δ ∈ Site σ) :
    Residue (up σ P) (dn σ P) Δ := by
  obtain ⟨h1, h2⟩ := (site_add_iff hP).mp hQ
  refine ⟨emod_three_of_cast (h1.trans h2.symm), fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [hk, add_zero, sub_self] at h1
    simpa using emod_three_of_cast (b := 0) (by simpa using h1)
  · rw [hk, ← cast_up h] at h1
    exact emod_three_of_cast h1
  · rw [hk, ← cast_dn h] at h1
    exact emod_three_of_cast h1

theorem site_of_residue (h : Adj σ) (hP : P ∈ Site σ) (hk : Δ.2.2 = 0 ∨ Δ.2.2 = 1 ∨ Δ.2.2 = -1)
    (hr : Residue (up σ P) (dn σ P) Δ) : P + Δ ∈ Site σ := by
  obtain ⟨h0, h1, h2, h3⟩ := hr
  have hpq := cast_of_emod_three h0
  rw [site_add_iff hP, ← hpq, and_self]
  rcases hk with hk | hk | hk
  · rw [hk, add_zero, sub_self]
    simpa using cast_of_emod_three (b := 0) (by simpa using h1 hk)
  · rw [hk, ← cast_up h]; exact cast_of_emod_three (h2 hk)
  · rw [hk, ← cast_dn h]; exact cast_of_emod_three (h3 hk)

theorem shell_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ k ∈ Finset.Icc (-2 : ℤ) 2, ∀ p ∈ Finset.Icc (-5 : ℤ) 5, ∀ q ∈ Finset.Icc (-5 : ℤ) 5,
    Residue ε ε' (p, q, k) → N (p, q, k) < 27 →
      (N (p, q, k) = 0 ∧ (p, q, k) = 0) ∨ (N (p, q, k) = 9 ∧ (p, q, k) ∈ Star ε ε') ∨
      (N (p, q, k) = 18 ∧ (p, q, k) ∈ Far ε ε') ∨
      (N (p, q, k) = 24 ∧ ((p, q, k) = (0, 0, 2) ∨ (p, q, k) = (0, 0, -2))) := by
  decide +kernel

theorem box_of_N_lt (h : N Δ < 27) : Δ.2.2 ∈ Finset.Icc (-2 : ℤ) 2 ∧
    Δ.1 ∈ Finset.Icc (-5 : ℤ) 5 ∧ Δ.2.1 ∈ Finset.Icc (-5 : ℤ) 5 := by
  obtain ⟨p, q, k⟩ := Δ
  simp only [N] at h
  have hk : k^2 < 3^2 := by nlinarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q]
  have hp : p^2 < 6^2 := by nlinarith [sq_nonneg (p + 2*q), sq_nonneg k]
  have hq : q^2 < 6^2 := by nlinarith [sq_nonneg (2*p + q), sq_nonneg k]
  have hk' := abs_lt_of_sq_lt_sq' hk (by norm_num)
  have hp' := abs_lt_of_sq_lt_sq' hp (by norm_num)
  have hq' := abs_lt_of_sq_lt_sq' hq (by norm_num)
  simp only [Finset.mem_Icc]
  omega

/-- The differences of a site to the sites within distance less than the square root of three. -/
theorem shells (h : Adj σ) (hP : P ∈ Site σ) (hQ : P + Δ ∈ Site σ) :
    (N Δ = 0 ∧ Δ = 0) ∨ (N Δ = 9 ∧ Δ ∈ Star (up σ P) (dn σ P)) ∨
    (N Δ = 18 ∧ Δ ∈ Far (up σ P) (dn σ P)) ∨
    (N Δ = 24 ∧ (Δ = (0, 0, 2) ∨ Δ = (0, 0, -2))) ∨ 27 ≤ N Δ := by
  rcases lt_or_ge (N Δ) 27 with h1 | h1
  · obtain ⟨hk, hp, hq⟩ := box_of_N_lt h1
    rcases shell_check _ (up_mem σ P) _ (dn_mem σ P) _ hk _ hp _ hq (site_residue h hP hQ) h1
      with h2 | h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

/-- The squared distances between sites, multiplied by nine. -/
theorem gaps (h : Adj σ) (hP : P ∈ Site σ) (hQ : P + Δ ∈ Site σ) :
    N Δ = 0 ∨ N Δ = 9 ∨ N Δ = 18 ∨ N Δ = 24 ∨ 27 ≤ N Δ := by
  rcases shells h hP hQ with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1.1
  · exact Or.inr (Or.inl h1.1)
  · exact Or.inr (Or.inr (Or.inl h1.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

theorem star_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ Δ ∈ Star ε ε', N Δ = 9 ∧ (Δ.2.2 = 0 ∨ Δ.2.2 = 1 ∨ Δ.2.2 = -1) ∧ Residue ε ε' Δ := by
  decide +kernel

theorem far_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ Δ ∈ Far ε ε', N Δ = 18 ∧ (Δ.2.2 = 0 ∨ Δ.2.2 = 1 ∨ Δ.2.2 = -1) ∧ Residue ε ε' Δ := by
  decide +kernel

theorem card_star : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (Star ε ε').card = 12 := by decide +kernel

theorem card_far : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (Far ε ε').card = 6 := by decide +kernel

/-- The twelve contacts of a site. -/
theorem contacts (h : Adj σ) (hP : P ∈ Site σ) :
    {Δ | P + Δ ∈ Site σ ∧ N Δ = 9} = (Star (up σ P) (dn σ P) : Set Z3) := by
  ext Δ
  simp only [mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hQ, hN⟩
    rcases shells h hP hQ with h1 | h1 | h1 | h1 | h1
    · omega
    · exact h1.2
    · omega
    · omega
    · omega
  · intro hΔ
    obtain ⟨hN, hk, hr⟩ := star_check _ (up_mem σ P) _ (dn_mem σ P) _ hΔ
    exact ⟨site_of_residue h hP hk hr, hN⟩

/-- The six sites at distance the square root of two. -/
theorem seconds (h : Adj σ) (hP : P ∈ Site σ) :
    {Δ | P + Δ ∈ Site σ ∧ N Δ = 18} = (Far (up σ P) (dn σ P) : Set Z3) := by
  ext Δ
  simp only [mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hQ, hN⟩
    rcases shells h hP hQ with h1 | h1 | h1 | h1 | h1
    · omega
    · omega
    · exact h1.2
    · omega
    · omega
  · intro hΔ
    obtain ⟨hN, hk, hr⟩ := far_check _ (up_mem σ P) _ (dn_mem σ P) _ hΔ
    exact ⟨site_of_residue h hP hk hr, hN⟩

theorem contacts_ncard (h : Adj σ) (hP : P ∈ Site σ) :
    {Δ | P + Δ ∈ Site σ ∧ N Δ = 9}.ncard = 12 := by
  rw [contacts h hP, ncard_coe_finset, card_star _ (up_mem σ P) _ (dn_mem σ P)]

theorem seconds_ncard (h : Adj σ) (hP : P ∈ Site σ) :
    {Δ | P + Δ ∈ Site σ ∧ N Δ = 18}.ncard = 6 := by
  rw [seconds h hP, ncard_coe_finset, card_far _ (up_mem σ P) _ (dn_mem σ P)]

/-- The distance `√(8/3)` occurs only between sites on one vertical line, two layers apart. -/
theorem third_shell (h : Adj σ) (hP : P ∈ Site σ) (hQ : P + Δ ∈ Site σ) (hN : N Δ = 24) :
    Δ = (0, 0, 2) ∨ Δ = (0, 0, -2) := by
  rcases shells h hP hQ with h1 | h1 | h1 | h1 | h1
  · omega
  · omega
  · omega
  · exact h1.2
  · omega

/-- Distances of sites: zero, one, `√2`, `√(8/3)`, or at least `√3`. -/
theorem bar_dist (h : Adj σ) {x y : E3} (hx : x ∈ Bar σ) (hy : y ∈ Bar σ) :
    x = y ∨ dist x y = 1 ∨ dist x y = √2 ∨ dist x y = √(8/3) ∨ √3 ≤ dist x y := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  have hQ' : P + (Q - P) ∈ Site σ := by rwa [add_sub_cancel]
  rw [dist_comm, dist_pos_eq]
  rcases gaps h hP hQ' with h1 | h1 | h1 | h1 | h1
  · left; rw [sub_eq_zero.mp (N_eq_zero.mp h1)]
  · right; left; rw [h1]; norm_num
  · right; right; left; rw [h1]; norm_num
  · right; right; right; left; rw [h1]; norm_num
  · right; right; right; right
    apply Real.sqrt_le_sqrt
    have : (27 : ℝ) ≤ N (Q - P) := by exact_mod_cast h1
    linarith

/-- The sites of a packing of layers have mutual distances at least one. -/
theorem bar_separated (h : Adj σ) : (Bar σ).Pairwise fun a b => 1 ≤ dist a b := by
  intro x hx y hy hne
  rcases bar_dist h hx hy with h1 | h1 | h1 | h1 | h1
  · exact absurd h1 hne
  · exact h1.ge
  · rw [h1]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [h1]; exact Real.one_le_sqrt.mpr (by norm_num)
  · exact (Real.one_le_sqrt.mpr (by norm_num)).trans h1

end Crystal.Geo
