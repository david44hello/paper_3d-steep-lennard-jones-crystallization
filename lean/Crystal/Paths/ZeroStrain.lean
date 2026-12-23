-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Cover

/-! A point set whose contact component has charts without strain is a rigid copy of the crystal. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS : ℝ} {X : Set E3} {g₀ : E3 ≃ᵢ E3} {n : ℕ} {j k : Ix}
  {x₀ : E3} {φ₀ : Ix → E3}

/-- Every ball in the contact graph of `X` around a point of `X` lies in `X`. -/
theorem XB_subset (hx : x₀ ∈ X) (n : ℕ) : XB X x₀ n ⊆ X := by
  cases n with
  | zero => rintro y rfl; exact hx
  | succ n => exact fun y hy => hy.1

/-- Every number is less than `1 + n / 10` for some `n`. -/
theorem exists_radius (d : ℝ) : ∃ n : ℕ, d < 1 + n / 10 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * d)
  exact ⟨n, by linarith⟩

/-- Without strain, a chart can be continued to every label, its centre stays in the contact
component of the first centre, and on the star of the label it is the restriction of one isometry. -/
theorem exists_exact_chart (hc : Ctx q z τ CS) (h0 : Inv q z X τ 0 CS g₀ 0 0 φ₀ g₀)
    (hG : ∀ n, ∀ y ∈ XB X (φ₀ 0) n, GoodAt q z X τ 0 y) (hj : j ∈ B q 0 n) :
    ∃ ψ, IsChart q z X τ 0 j ψ ∧ ψ j ∈ XB X (φ₀ 0) n ∧
      ∀ k ∈ star q j, ψ k = g₀ (pt q z k) := by
  suffices H : ∃ ψ g, Inv q z X τ 0 CS g₀ n j ψ g ∧ ψ j ∈ XB X (φ₀ 0) n by
    obtain ⟨ψ, g, h, hm⟩ := H
    refine ⟨ψ, h.chart, hm, fun k hk => ?_⟩
    have h1 := h.al k ((mem_star.mp hk).trans (by norm_num))
    have h2 := h.tele (pt q z k)
    simp only [mul_zero, zero_mul] at h1 h2
    rw [dist_le_zero.mp h1, dist_le_zero.mp h2]
  induction n generalizing j with
  | zero => rw [mem_B_zero.mp hj]; exact ⟨φ₀, g₀, h0, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, hij⟩ := mem_B_succ.mp hj
    obtain ⟨ψ, g, h, hm⟩ := ih hi
    have hj1 : ψ j ∈ XB X (φ₀ 0) (n + 1) := by
      refine ⟨h.chart.mem j (star_twelve hij), ψ i, hm, ?_⟩
      linarith [h.chart.dist_star hc.adm hc.t1 hij]
    obtain ⟨ψ', g', h', he⟩ := one_step hc le_rfl h hij (hG (n + 1) _ hj1)
    exact ⟨ψ', g', h', by rwa [he j (self_mem_star q j)]⟩

/-- If every point in the contact component of `x₀` is the centre of a chart without strain, then
one isometry maps all labels into the component and reaches every point of `X`. -/
theorem exists_exact_isometry (hc : Ctx q z τ CS) (hs : Step q z)
    (hG : ∀ n, ∀ y ∈ XB X x₀ n, GoodAt q z X τ 0 y) :
    ∃ g : E3 ≃ᵢ E3, (∀ j, ∃ n, g (pt q z j) ∈ XB X x₀ n) ∧ ∀ y ∈ X, ∃ k, g (pt q z k) = y := by
  obtain ⟨φ₀, hφ₀, rfl⟩ := hG 0 x₀ rfl
  obtain ⟨g₀, h0⟩ := inv_start hc le_rfl hφ₀
  refine ⟨g₀, fun j => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hn⟩ := exists_radius (dist (pt q z 0) (pt q z j))
    obtain ⟨ψ, -, hm, he⟩ := exists_exact_chart hc h0 hG (cover_ref hc.adm hs hn)
    exact ⟨n + 1, by rwa [← he j (self_mem_star q j)]⟩
  · obtain ⟨n, hn⟩ := exists_radius (dist (g₀.symm y) (pt q z 0))
    obtain ⟨l, hl, hd⟩ := greedy hs hn
    obtain ⟨ψ, hψ, -, he⟩ := exists_exact_chart hc h0 hG hl
    rw [← g₀.dist_eq, g₀.apply_symm_apply, ← he l (self_mem_star q l)] at hd
    obtain ⟨k, hk, rfl⟩ := hψ.onto y hy (by linarith)
    exact ⟨k, (he k hk).symm⟩

/-- If every point in the contact component of a point of `X` is the centre of a chart without
strain, then `X` is a rigid copy of the crystal. -/
theorem zero_strain (hc : Ctx q z τ CS) (hs : Step q z) (hx : x₀ ∈ X)
    (hG : ∀ n, ∀ y ∈ XB X x₀ n, GoodAt q z X τ 0 y) :
    ∃ g : E3 ≃ᵢ E3, X = g '' range (pt q z) := by
  obtain ⟨g, h1, h2⟩ := exists_exact_isometry hc hs hG
  refine ⟨g, Subset.antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨k, rfl⟩ := h2 y hy
    exact mem_image_of_mem _ (mem_range_self k)
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := h1 k
    exact XB_subset hx n hn

/-- Under the same hypothesis the contact component is all of `X`. -/
theorem zero_strain_connected (hc : Ctx q z τ CS) (hs : Step q z)
    (hG : ∀ n, ∀ y ∈ XB X x₀ n, GoodAt q z X τ 0 y) {y : E3} (hy : y ∈ X) :
    ∃ n, y ∈ XB X x₀ n := by
  obtain ⟨g, h1, h2⟩ := exists_exact_isometry hc hs hG
  obtain ⟨k, rfl⟩ := h2 y hy
  exact h1 k

end Crystal.Paths
