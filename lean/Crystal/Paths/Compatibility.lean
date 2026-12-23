-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.MatchCharts

/-! Two labellings of the same point set with a common centre differ by one element of the space
group. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS E : ℝ} {X : Set E3} {n m : ℕ} {a b i₀ : Ix}
  {φ Ψ Ψ₁ Ψ₂ : Ix → E3} {π π' : Equiv.Perm Ix}

/-- A labelling of a graph ball is also a labelling of every graph ball contained in it. -/
theorem IsLab.restrict (h : IsLab q z X τ E i₀ m Ψ) (hB : B q a n ⊆ B q i₀ m) :
    IsLab q z X τ E a n Ψ := fun j hj => h j (hB hj)

/-- Two elements of the space group that agree on the common contacts of two labels in contact are
equal. -/
theorem sym_ext_edge (hπ : π ∈ Sym q) (hπ' : π' ∈ Sym q) (hab : dsq3 q a b = 3)
    (h : ∀ k, dsq3 q a k ≤ 3 → dsq3 q b k ≤ 3 → π k = π' k) : π = π' := by
  obtain ⟨s, t, has, hat, hbs, hbt, hst⟩ := tetra hab
  have fix : ∀ k, dsq3 q a k ≤ 3 → dsq3 q b k ≤ 3 → (π'⁻¹ * π) k = k := fun k h1 h2 => by
    rw [Equiv.Perm.mul_apply, h k h1 h2]
    exact π'.symm_apply_apply k
  have hba : dsq3 q b a = 3 := by rwa [dsq3_comm]
  have := sym_eq_one (mul_mem (inv_mem hπ') hπ) hab has hat hbs hbt hst
    (fix a (by simp) hba.le) (fix b hab.le (by simp)) (fix s has.le hbs.le) (fix t hat.le hbt.le)
  exact (inv_mul_eq_one.mp this).symm

/-- Two labellings of the same point set, both good at a label, differ on the star of this label by
an element of the space group. -/
theorem IsLab.star_match (hc : Ctx q z τ CS) {a₀ b₀ : Ix} {n₁ n₂ : ℕ}
    (h₁ : IsLab q z X τ E a₀ n₁ Ψ₁) (h₂ : IsLab q z X τ E b₀ n₂ Ψ₂) (ha : a ∈ B q a₀ n₁)
    (hb : b ∈ B q b₀ n₂) (h : Ψ₂ b = Ψ₁ a) :
    ∃ π ∈ Sym q, π b = a ∧ ∀ k ∈ star q b, Ψ₂ k = Ψ₁ (π k) := by
  obtain ⟨ψ₁, hψ₁, he₁⟩ := h₁ a ha
  obtain ⟨ψ₂, hψ₂, he₂⟩ := h₂ b hb
  have h12 : ∀ k ∈ star q b, dsq3 q b k ≤ 12 := fun k hk =>
    (mem_star.mp hk).trans (by norm_num)
  obtain ⟨g, hg⟩ := hψ₂.near
  obtain ⟨π, ⟨hπ, hπb, hπψ⟩, -⟩ := Paths.star_match (b := b) (ψ := Ψ₂) hc hψ₁
    (fun k hk => by rw [← he₂ k hk]; exact hψ₂.mem k (h12 k hk))
    ⟨g, fun k hk => by rw [← he₂ k hk]; exact hg k (h12 k hk)⟩
    (by rw [h, he₁ a (self_mem_star q a)])
  refine ⟨π, hπ, hπb, fun k hk => ?_⟩
  rw [hπψ k hk]
  refine he₁ _ ?_
  rwa [← hπb, mem_star_sym hπ]

/-- A labelling is injective on the star of every label of its ball. -/
theorem IsLab.injOn_star (hc : Ctx q z τ CS) (h : IsLab q z X τ E i₀ n Ψ) (ha : a ∈ B q i₀ n) :
    InjOn Ψ (star q a) := by
  obtain ⟨ψ, hψ, he⟩ := h a ha
  have h12 : ∀ k ∈ star q a, dsq3 q a k ≤ 12 := fun k hk =>
    (mem_star.mp hk).trans (by norm_num)
  intro k hk l hl hkl
  rw [← he k hk, ← he l hl] at hkl
  exact hψ.injOn hc.adm hc.t1 (h12 k hk) (h12 l hl) hkl

/-- Two labellings of the same point set whose centres have the same image differ, on the whole
labelled ball, by exactly one element of the space group. -/
theorem compat (hc : Ctx q z τ CS) (h₁ : IsLab q z X τ E a n Ψ₁) (h₂ : IsLab q z X τ E b n Ψ₂)
    (h : Ψ₁ a = Ψ₂ b) :
    ∃! π : Equiv.Perm Ix, π ∈ Sym q ∧ π b = a ∧ ∀ k ∈ B q b (n + 1), Ψ₂ k = Ψ₁ (π k) := by
  obtain ⟨π, hπ, hπb, hs⟩ := h₁.star_match hc h₂ (self_mem_B q a n) (self_mem_B q b n) h.symm
  have key : ∀ r ≤ n, ∀ k ∈ B q b r, ∀ l ∈ star q k, Ψ₂ l = Ψ₁ (π l) := by
    intro r
    induction r with
    | zero => intro _ k hk; rwa [mem_B_zero.mp hk]
    | succ r ih =>
      intro hr k' hk'
      obtain ⟨k, hk, hkk'⟩ := mem_B_succ.mp hk'
      have ihk := ih (by omega) k hk
      rcases mem_star_iff.mp hkk' with rfl | hd
      · exact ihk
      have hπk' : π k' ∈ B q a n := by
        rw [← hπb]
        exact B_mono q _ hr (map_mem_B hπ hk')
      obtain ⟨σ, hσ, hσk', hσs⟩ := h₁.star_match hc h₂ hπk' (B_mono q b hr hk') (ihk k' hkk')
      have hσπ : σ = π := by
        refine sym_ext_edge hσ hπ hd fun l h1 h2 => ?_
        have hl : l ∈ star q k' := mem_star.mpr h2
        refine h₁.injOn_star hc hπk' ?_ ?_ ((hσs l hl).symm.trans (ihk l (mem_star.mpr h1)))
        · rw [Finset.mem_coe, ← hσk', mem_star_sym hσ]; exact hl
        · rw [Finset.mem_coe, mem_star_sym hπ]; exact hl
      rw [← hσπ]
      exact hσs
  refine ⟨π, ⟨hπ, hπb, fun k hk => ?_⟩, fun π' ⟨hπ', hπ'b, hs'⟩ => ?_⟩
  · obtain ⟨j, hj, hk⟩ := mem_B_succ.mp hk
    exact key n le_rfl j hj k hk
  · refine sym_ext_star (i := b) hπ' hπ fun k hk => ?_
    have hk1 : k ∈ B q b (n + 1) := B_mono q b (by omega) (mem_B_one.mpr hk)
    refine h₁.injOn_star hc (self_mem_B q a n) ?_ ?_ ((hs' k hk1).symm.trans (hs k hk))
    · rw [Finset.mem_coe, ← hπ'b, mem_star_sym hπ']; exact hk
    · rw [Finset.mem_coe, ← hπb, mem_star_sym hπ]; exact hk

end Crystal.Paths
