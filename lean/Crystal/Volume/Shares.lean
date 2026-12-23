-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Patch
public import Crystal.Volume.SharesTransfer
import Mathlib

/-!
# Transfers inside quasi-regular tetrahedra of an accurate patch

In an accurate patch two sites with distance at most 1.3 correspond to contacts of the ideal
layers. So a quasi-regular tetrahedron is nearly regular and its transfers are bounded by the
excess of the contacts.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory Filter Topology
open scoped Classical

/-! ### Distances in the ideal layers -/

theorem site_dist_sq (P Q : Geo.Z3) :
    dist (Geo.pos P) (Geo.pos Q) ^ 2 = (Geo.N (P - Q) : ℝ) / 9 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  simp only [Geo.pos, Geo.N, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub]
  push_cast
  linear_combination ((P.2.1 - Q.2.1 : ℝ)) ^ 2 / 36 * h3 + ((P.2.2 - Q.2.2 : ℝ)) ^ 2 * h23

/-- The two smallest values of the integer form on differences of sites. -/
theorem site_values {σ : ℤ → ZMod 3} (adj : Geo.Adj σ) {P Q : Geo.Z3} (hP : P ∈ Geo.Site σ)
    (hQ : Q ∈ Geo.Site σ) (ne : P ≠ Q) (le : Geo.N (P - Q) ≤ 18) :
    Geo.N (P - Q) = 9 ∨ Geo.N (P - Q) = 18 := by
  obtain ⟨p, q, k⟩ := P
  obtain ⟨p', q', k'⟩ := Q
  obtain ⟨h₁, h₂⟩ := hP
  obtain ⟨h₁', h₂'⟩ := hQ
  simp only at h₁ h₂ h₁' h₂'
  obtain ⟨a, rfl⟩ : ∃ a, p = p' + a := ⟨p - p', by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = q' + b := ⟨q - q', by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = k' + m := ⟨k - k', by ring⟩
  have form : Geo.N ((p' + a, q' + b, k' + m) - (p', q', k')) =
      a ^ 2 + a * b + b ^ 2 + 6 * m ^ 2 := by
    simp [Geo.N]
  rw [form] at le ⊢
  push_cast at h₁ h₂
  have ha : (a : ZMod 3) = σ (k' + m) - σ k' := by rw [← h₁, ← h₁']; ring
  have hb : (b : ZMod 3) = σ (k' + m) - σ k' := by rw [← h₂, ← h₂']; ring
  have hm : -1 ≤ m ∧ m ≤ 1 := by
    constructor <;> nlinarith only [le, sq_nonneg (2 * a + b), sq_nonneg b]
  have ha' : -4 ≤ a ∧ a ≤ 4 := by
    constructor <;> nlinarith only [le, sq_nonneg (a + 2 * b), sq_nonneg m]
  have hb' : -4 ≤ b ∧ b ≤ 4 := by
    constructor <;> nlinarith only [le, sq_nonneg (2 * a + b), sq_nonneg m]
  have same : (3 : ℤ) ∣ a - b := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
    push_cast
    rw [ha, hb, sub_self]
  have level : m = 0 → (3 : ℤ) ∣ a := by
    rintro rfl
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
    rw [ha, add_zero, sub_self]
  have other : m ≠ 0 → ¬ (3 : ℤ) ∣ a := by
    intro hne dvd
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr dvd
    rw [ha, sub_eq_zero] at zero
    have cases : m = 1 ∨ m = -1 := by omega
    rcases cases with rfl | rfl
    · exact adj k' zero.symm
    · have := adj (k' + -1)
      rw [show k' + -1 + 1 = k' by ring] at this
      exact this zero
  have nonzero : ¬ (a = 0 ∧ b = 0 ∧ m = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    simp at ne
  obtain ⟨m₁, m₂⟩ := hm
  obtain ⟨a₁, a₂⟩ := ha'
  obtain ⟨b₁, b₂⟩ := hb'
  interval_cases m <;> interval_cases a <;> interval_cases b <;> omega

/-- Two different sites of the layers with distance less than 7/5 are contacts. -/
theorem site_contact {σ : ℤ → ZMod 3} (adj : Geo.Adj σ) {x y : Point} (hx : x ∈ Geo.Bar σ)
    (hy : y ∈ Geo.Bar σ) (ne : x ≠ y) (lt : dist x y < 7 / 5) : dist x y = 1 := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  have value := site_dist_sq P Q
  have bound : dist (Geo.pos P) (Geo.pos Q) ^ 2 < (7 / 5) ^ 2 :=
    pow_lt_pow_left₀ lt dist_nonneg two_ne_zero
  have small : (Geo.N (P - Q) : ℝ) < 18 := by linarith only [value, bound]
  have small' : Geo.N (P - Q) < 18 := by exact_mod_cast small
  rcases site_values adj hP hQ (fun h => ne (by rw [h])) small'.le with h | h
  · rw [h] at value
    refine (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).mp ?_
    rw [value]
    norm_num
  · omega

/-! ### Accurate patches -/

/-- A chart changes distances by at most twice its tolerance. -/
theorem chart_dist {Λ : Set Point} {i : Point} {r ε : ℝ} {σ : ℤ → ZMod 3}
    {g : Geo.E3 ≃ₗᵢ[ℝ] Geo.E3} {A : Set Geo.E3} {f : Geo.E3 → Geo.E3}
    (chart : Geo.IsChart Λ i r ε σ g A f) {x y : Point} (hx : x ∈ A) (hy : y ∈ A) :
    |dist x y - dist (f x) (f y)| ≤ 2 * ε := by
  have eq : dist x y = dist (g (x - i)) (g (y - i)) := by
    rw [g.dist_map, dist_sub_right]
  have hx' := chart.disp x hx
  have hy' := chart.disp y hy
  have up := dist_triangle4_right (g (x - i)) (g (y - i)) (f x) (f y)
  have down := dist_triangle4_left (g (x - i)) (g (y - i)) (f x) (f y)
  rw [eq, abs_le]
  constructor <;> linarith only [up, down, hx', hy']

/-- Two sites of an accurate patch with distance at most 1.3 are nearly in contact. -/
theorem patch_contact {Λ : Set Point} {i : Point} {r ε : ℝ} (hε : ε ≤ 1 / 100)
    (acc : accurate Λ i r ε) {x y : Point} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxi : dist x i ≤ r)
    (hyi : dist y i ≤ r) (ne : x ≠ y) (near : dist x y ≤ 13 / 10) : dist x y ≤ 1 + 2 * ε := by
  obtain ⟨σ, g, A, f, chart⟩ := acc
  have hxA : x ∈ A := chart.full ⟨hx, hxi⟩
  have hyA : y ∈ A := chart.full ⟨hy, hyi⟩
  have close := abs_le.mp (chart_dist chart hxA hyA)
  have one := site_contact chart.adj (chart.cod ⟨x, hxA, rfl⟩).1 (chart.cod ⟨y, hyA, rfl⟩).1
    (fun h => ne (chart.inj hxA hyA h)) (by linarith only [close.1, near, hε])
  linarith only [close.2, one]

theorem packing_half {Λ : Set Point} (pack : Packing (double Λ)) {x y : Point} (hx : x ∈ Λ)
    (hy : y ∈ Λ) (ne : x ≠ y) : 1 ≤ dist x y := by
  by_contra lt
  refine ne (smul_right_injective Point (two_ne_zero' ℝ)
    (pack _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ?_))
  rw [dist_smul₀, Real.norm_ofNat]
  linarith only [not_le.mp lt]

theorem ball_finite {Λ : Set Point} (pack : Packing (double Λ)) (i : Point) (r : ℝ) :
    {x | x ∈ Λ ∧ dist x i ≤ r}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x : Point => (2 : ℝ) • x)
    ((pack.finite ((2 : ℝ) • i) (2 * r)).subset ?_)
    (smul_right_injective Point (two_ne_zero' ℝ)).injOn
  rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rw [dist_smul₀, Real.norm_ofNat]
  linarith only [hd]

/-- The length of one contact is bounded by the total excess. -/
theorem contact_le_excess {Λ : Set Point} (pack : Packing (double Λ)) {i x y : Point} {r : ℝ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxi : dist x i ≤ r) (ne : y ≠ x) (near : dist y x ≤ 11 / 10) :
    dist y x - 1 ≤ excess Λ i r := by
  have fin (z : Point) : (spokes Λ z).Finite :=
    (ball_finite pack z (11 / 10)).subset fun w hw => ⟨hw.1, hw.2.2⟩
  have inner (z : Point) : ∑ᶠ w ∈ spokes Λ z, (dist w z - 1) =
      ∑ w ∈ (fin z).toFinset, (dist w z - 1) := finsum_mem_eq_finite_toFinset_sum _ (fin z)
  have nonneg (z : Point) (hz : z ∈ Λ) : ∀ w ∈ (fin z).toFinset, 0 ≤ dist w z - 1 := by
    intro w hw
    have hw' := (fin z).mem_toFinset.mp hw
    exact sub_nonneg.mpr (packing_half pack hw'.1 hz hw'.2.1)
  have ball := ball_finite pack i r
  unfold excess
  simp only [inner]
  rw [finsum_mem_eq_finite_toFinset_sum _ ball]
  calc dist y x - 1 ≤ ∑ w ∈ (fin x).toFinset, (dist w x - 1) :=
        Finset.single_le_sum (f := fun w => dist w x - 1) (nonneg x hx)
          ((fin x).mem_toFinset.mpr ⟨hy, ne, near⟩)
    _ ≤ ∑ z ∈ ball.toFinset, ∑ w ∈ (fin z).toFinset, (dist w z - 1) :=
        Finset.single_le_sum (f := fun z => ∑ w ∈ (fin z).toFinset, (dist w z - 1))
          (fun z hz => Finset.sum_nonneg (nonneg z (ball.mem_toFinset.mp hz).1))
          (ball.mem_toFinset.mpr ⟨hx, hxi⟩)

/-- Transfers inside quasi-regular tetrahedra, uniformly in the radius and the tolerance. -/
theorem share_tetrahedron (ang : SolidAngle) (bal : TransferBalance) : ∃ ε₀ > 0, ∃ C : ℝ,
    ∀ r ε : ℝ, 2 ≤ r → ε ≤ ε₀ → ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ S ∈ simplices Λ i, Quasi (double Λ) S → |share Λ S i| ≤ C * excess Λ i r := by
  obtain ⟨K, hK, ε₁, hε₁, bound⟩ := transfer_bound ang bal
  refine ⟨min (ε₁ / 4) (1 / 100), lt_min (by positivity) (by norm_num), 3 * K,
    fun r ε hr hε Λ sat i hi acc S hS quasi => ?_⟩
  have hε' : ε ≤ ε₁ / 4 := hε.trans (min_le_left _ _)
  have hε'' : ε ≤ 1 / 100 := hε.trans (min_le_right _ _)
  obtain ⟨system, center⟩ := hS
  have card := (QSystem.basic system).2.1
  have near {x y : Point} (hx : (2 : ℝ) • x ∈ S) (hy : (2 : ℝ) • y ∈ S) :
      dist x y ≤ 13 / 10 := by
    have := quasi.2 _ hx _ hy
    rw [dist_smul₀, Real.norm_ofNat] at this
    unfold t₀ at this
    linarith only [this]
  have member {x : Point} (hx : (2 : ℝ) • x ∈ S) : x ∈ Λ := by
    obtain ⟨z, hz, eq⟩ := quasi.1 hx
    rwa [← smul_right_injective Point (two_ne_zero' ℝ) eq]
  have edge {x y : Point} (hx : (2 : ℝ) • x ∈ S) (hy : (2 : ℝ) • y ∈ S) (ne : x ≠ y) :
      dist x y ≤ 1 + 2 * ε :=
    patch_contact hε'' acc (member hx) (member hy) ((near hx center).trans (by linarith only [hr]))
      ((near hy center).trans (by linarith only [hr])) ne (near hx hy)
  have half (x : Point) : ∃ x', x = (2 : ℝ) • x' :=
    ⟨(2 : ℝ)⁻¹ • x, (smul_inv_smul₀ (two_ne_zero' ℝ) x).symm⟩
  have pos : 0 < ε₁ := hε₁
  have high : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 + ε₁ := by
    intro x hx y hy
    obtain ⟨x, rfl⟩ := half x
    obtain ⟨y, rfl⟩ := half y
    by_cases ne : x = y
    · rw [ne, dist_self]
      linarith only [pos]
    · rw [dist_smul₀, Real.norm_ofNat]
      linarith only [edge hx hy ne, hε']
  have term : ∀ x ∈ S, ∀ y ∈ S.erase x, dist x y - 2 ≤ 2 * excess Λ i r := by
    intro x hx y mem
    have ne := Finset.ne_of_mem_erase mem
    have hy := Finset.mem_of_mem_erase mem
    clear mem
    obtain ⟨x, rfl⟩ := half x
    obtain ⟨y, rfl⟩ := half y
    have ne' : x ≠ y := fun h => ne (by rw [h])
    have := contact_le_excess (r := r) sat.1 (member hy) (member hx)
      ((near hy center).trans (by linarith only [hr])) ne'
      ((edge hx hy ne').trans (by linarith only [hε'']))
    rw [dist_smul₀, Real.norm_ofNat]
    linarith only [this]
  have sum : ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2) ≤ 24 * excess Λ i r := by
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2)
        ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, 2 * excess Λ i r :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum (term x hx)
      _ = ∑ _x ∈ S, 3 * (2 * excess Λ i r) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, card, nsmul_eq_mul]
          norm_num
      _ = 24 * excess Λ i r := by
          rw [Finset.sum_const, card, nsmul_eq_mul]
          push_cast
          ring
  have main := bound _ sat S card quasi.1 high _ center
  have scaled := mul_le_mul_of_nonneg_left sum hK
  unfold share
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
  linarith only [main, scaled]

/-- Item (1) before Lemma 5.2 for quasi-regular tetrahedra. -/
theorem share_bound_tetrahedron (ang : SolidAngle) (bal : TransferBalance) :
    ∃ r ε C : ℝ, 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ S ∈ simplices Λ i, Quasi (double Λ) S → |share Λ S i| ≤ C * excess Λ i r := by
  obtain ⟨ε, hε, C, bound⟩ := share_tetrahedron ang bal
  exact ⟨2, ε, C, hε, bound 2 ε le_rfl le_rfl⟩

/-- A simplex of the Q-system is a quasi-regular tetrahedron or a strict quarter. -/
theorem quasi_or_quarter {Λ : Set Point} {S : Finset Point} (h : QSystem Λ S) :
    Quasi Λ S ∨ StrictQuarter Λ S := by
  cases h with
  | tetrahedron _ _ h => exact Or.inl h
  | free a b _ h _ => exact Or.inr ⟨a, b, h⟩
  | many a b _ h _ _ => exact Or.inr ⟨a, b, h⟩
  | octahedron a b O F h _ _ mem => exact Or.inr ⟨a, b, h.2.2.1 S mem⟩
  | three v₁ v₂ v₃ v₄ v₅ _ h => exact Or.inr ⟨v₁, v₃, h⟩

theorem excess_nonneg {Λ : Set Point} (pack : Packing (double Λ)) (i : Point) (r : ℝ) :
    0 ≤ excess Λ i r :=
  finsum_nonneg fun _ => finsum_nonneg fun hx => finsum_nonneg fun _ => finsum_nonneg fun hy =>
    sub_nonneg.mpr (packing_half pack hy.1 hx.1 hy.2.1)

/-- The bound for all simplices of the Q-system follows from the bound for strict quarters. -/
theorem share_bound_of_quarters (ang : SolidAngle) (bal : TransferBalance)
    (quarters : ∃ r₀ : ℝ, ∃ ε₀ > 0, ∃ C : ℝ, ∀ r ε : ℝ, r₀ ≤ r → ε ≤ ε₀ → ∀ Λ,
      Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε → ∀ S ∈ simplices Λ i,
        StrictQuarter (double Λ) S → |share Λ S i| ≤ C * excess Λ i r) :
    ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ S ∈ simplices Λ i, |share Λ S i| ≤ C * excess Λ i r := by
  obtain ⟨ε₁, hε₁, C₁, first⟩ := share_tetrahedron ang bal
  obtain ⟨r₀, ε₂, hε₂, C₂, second⟩ := quarters
  refine ⟨max 2 r₀, min ε₁ ε₂, max C₁ C₂, lt_max_of_lt_left two_pos, lt_min hε₁ hε₂, fun Λ sat i hi acc S hS => ?_⟩
  have nonneg := excess_nonneg sat.1 i (max 2 r₀)
  rcases quasi_or_quarter hS.1 with h | h
  · exact (first _ _ (le_max_left _ _) (min_le_left _ _) Λ sat i hi acc S hS h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg)
  · exact (second _ _ (le_max_right _ _) (min_le_right _ _) Λ sat i hi acc S hS h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg)

end Crystal.Volume
