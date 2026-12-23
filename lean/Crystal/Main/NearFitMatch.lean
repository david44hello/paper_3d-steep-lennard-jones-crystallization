-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Cover
public import Crystal.Defs.Limits
public import Crystal.Proofs.Dilation
public import Crystal.Proofs.Motion

/-!
# From a labelled ball to a matching in physical units

A labelling of a ball of sites by a pure crystal is carried to physical units by a similarity. It
gives a matching of a finite sample with a rigid copy of the physical crystal.
-/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Main
open Crystal.Branch (Ix Cr pt)
open Crystal.Paths (dsq3)

variable {a : ℝ} {x z : Point}

/-! ### The similarity -/

/-- The similarity with ratio `a` that sends `z` to `x`. -/
def carry (a : ℝ) (x z w : Point) : Point := x + a • (w - z)

theorem carry_centre (a : ℝ) (x z : Point) : carry a x z z = x := by simp [carry]

theorem carry_dist (ha : 0 < a) (w v : Point) :
    dist (carry a x z w) (carry a x z v) = a * dist w v := by
  rw [carry, carry, dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg ha.le]

theorem carry_injective (ha : 0 < a) : Function.Injective (carry a x z) := fun w v h => by
  have e := carry_dist (x := x) (z := z) ha w v
  rw [h, dist_self] at e
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := w) (y := v)])

theorem carry_back (ha : 0 < a) (q : Point) : carry a x z (z + a⁻¹ • (q - x)) = q := by
  rw [carry, add_sub_cancel_left, smul_inv_smul₀ ha.ne', add_sub_cancel]

theorem back_carry (ha : 0 < a) (w : Point) : z + a⁻¹ • (carry a x z w - x) = w := by
  rw [carry, add_sub_cancel_left, inv_smul_smul₀ ha.ne', add_sub_cancel]

/-- A dilated set moves by an isometry to the image of its original under the similarity. -/
theorem carry_congruent (a : ℝ) (x z : Point) (f : Point ≃ᵢ Point) (T : Set Point) :
    congruent (Dilate.cloud a T) (carry a x z '' (f '' T)) := by
  refine ⟨(Motion.rotation f).toIsometryEquiv.trans
    (IsometryEquiv.addRight (x + a • (f 0 - z))), ?_⟩
  rw [Dilate.cloud, image_image, image_image]
  refine image_congr fun y _ => ?_
  have e := Motion.map_sum f 0 y
  rw [zero_add] at e
  change Motion.rotation f (a • y) + (x + a • (f 0 - z)) = x + a • (f y - z)
  rw [e, map_smul, smul_sub, smul_sub, smul_add]
  abel

/-! ### Matchings -/

/-- Two labelled families give a bijection of their images. -/
theorem exists_bij {ι : Type*} [Nonempty ι] {α β : ι → Point} {s : Set ι} (hα : InjOn α s)
    (hβ : InjOn β s) : ∃ f, BijOn f (α '' s) (β '' s) ∧ ∀ k ∈ s, f (α k) = β k := by
  have key : ∀ k ∈ s, β (Function.invFunOn α s (α k)) = β k := fun k hk => by
    rw [hα.leftInvOn_invFunOn hk]
  refine ⟨fun y => β (Function.invFunOn α s y), ⟨?_, ?_, ?_⟩, key⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, (key k hk).symm⟩
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ e
    dsimp only at e
    rw [key k hk, key l hl] at e
    rw [hβ hk hl e]
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨α k, ⟨k, hk, rfl⟩, key k hk⟩

variable {q : Cr} {l : ℝ × ℝ} {τ CS E R ε r : ℝ} {X : Set Point} {m : ℕ} {φ Ψ : Ix → Point}
  {g : Point ≃ᵢ Point} {S : Finset Point} {T : Set Point}

/-- Labels reached in `n` steps are at distance at most `1.005 n`. -/
theorem dist_steps (hz : Paths.Adz q (1/1000) l) {n : ℕ} :
    ∀ k ∈ Paths.B q 0 n, dist (pt q l k) (pt q l 0) ≤ 1005/1000*n := by
  induction n with
  | zero => intro k hk; rw [Paths.mem_B_zero.mp hk]; simp
  | succ n ih =>
    intro k hk
    obtain ⟨j, hj, hjk⟩ := Paths.mem_B_succ.mp hk
    have h1 := Paths.dist_star hz (Paths.mem_star.mp hjk)
    rw [dist_comm] at h1
    push_cast
    linarith [ih j hj, dist_triangle (pt q l k) (pt q l j) (pt q l 0)]

/-- If the sites near `z` are labelled by a pure crystal with small displacements, and the sample
`S` near `x` is the image of these sites under the similarity, then `S` matches the physical
crystal near `x`. -/
theorem matches_of_labelled (hz : Paths.Adz q (1/1000) l) (hC : 0 ≤ CS) (hE : 0 ≤ E)
    (hs : Paths.Step q l) (hH : 72*CS*(m+2)^2*E ≤ 1/50)
    (hL : Paths.Labelled q l X τ E CS 0 m φ Ψ g) (h0 : φ 0 = z) (ha : 0 < a)
    (hR : R/a < 1 + m/10) (hε : a*(72*CS*(m+2)^2*E) < ε) (hr : 1005/1000*(m+1) + 1/50 ≤ r)
    (hS : ∀ y, dist y x ≤ a*r → (z + a⁻¹ • (y - x) ∈ X ↔ y ∈ S))
    (hT : congruent T (carry a x z '' (g '' range (pt q l)))) : matchesAt S x T R ε := by
  let α : Ix → Point := fun k => carry a x z (Ψ k)
  let β : Ix → Point := fun k => carry a x z (g (pt q l k))
  have centre : g (pt q l 0) = z := hL.base.trans h0
  have zero := Paths.self_mem_B q 0 (m+1)
  have disp : ∀ k ∈ Paths.B q 0 (m+1), dist (Ψ k) (g (pt q l k)) ≤ 72*CS*(m+2)^2*E := by
    intro k hk
    refine (hL.close _ le_rfl k hk).trans ?_
    push_cast
    gcongr
    norm_num
  have mR : (m:ℝ) + 1 ≤ 1005/1000*(m+1) := by nlinarith [m.cast_nonneg (α := ℝ)]
  have back : ∀ y : Point, dist y x ≤ R → dist (z + a⁻¹ • (y - x)) z ≤ R/a := fun y hy => by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← dist_eq_norm,
      inv_mul_eq_div]
    gcongr
  obtain ⟨f, bij, hf⟩ := exists_bij (α := α) (β := β) (s := (Paths.B q 0 (m+1) : Set Ix))
    (fun k hk k' hk' e => hL.inj hk hk' (carry_injective ha e))
    (fun k _ k' _ e => Paths.pt_injective hz (g.injective (carry_injective ha e)))
  have first : Ψ 0 = z := (hL.first 0 (Paths.self_mem_star q 0)).trans h0
  have α0 : α 0 = x := by simp only [α, first, carry_centre]
  have β0 : β 0 = x := by simp only [β, centre, carry_centre]
  refine ⟨_, hT, ⟨z, ⟨_, mem_range_self 0, centre⟩, carry_centre a x z⟩,
    α '' Paths.B q 0 (m+1), β '' Paths.B q 0 (m+1), ?_, ?_, ?_, ?_, f, bij, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hX : Ψ k ∈ X := by
      have := (hL.image _ le_rfl).subset (mem_image_of_mem Ψ hk)
      exact this.1
    have h1 := disp k hk
    have h2 := dist_steps hz k hk
    rw [← g.dist_eq, centre] at h2
    push_cast at h2
    refine (hS (α k) ?_).mp (by simp only [α]; rwa [back_carry ha])
    have : dist (Ψ k) z ≤ r := by linarith [dist_triangle (Ψ k) (g (pt q l k)) z]
    calc dist (α k) x = a * dist (Ψ k) z := by
          rw [← carry_dist (x := x) (z := z) ha, carry_centre]
      _ ≤ a * r := by gcongr
  · rintro _ ⟨k, -, rfl⟩
    exact ⟨_, ⟨_, mem_range_self k, rfl⟩, rfl⟩
  · rintro y ⟨hy, hyR⟩
    have hd := back y hyR
    have hyX : z + a⁻¹ • (y - x) ∈ X := by
      refine (hS y ?_).mpr hy
      have h1 : dist y x ≤ R := hyR
      have h2 : R ≤ a * r := by
        rw [div_lt_iff₀ ha] at hR
        have : 1 + (m:ℝ)/10 ≤ r := by linarith [m.cast_nonneg (α := ℝ)]
        nlinarith
      exact h1.trans h2
    obtain ⟨k, hk, e⟩ := Paths.cover_act hC hE hH hL hs le_rfl hyX (by rw [h0]; linarith)
    exact ⟨k, hk, by simp only [α, e, carry_back ha]⟩
  · rintro _ ⟨⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩, hyR⟩
    have hd := back _ hyR
    rw [back_carry ha, ← centre, g.dist_eq, dist_comm] at hd
    exact ⟨k, Paths.cover_ref hz hs (by linarith), rfl⟩
  · have := hf 0 zero
    rwa [α0, β0] at this
  · rintro _ ⟨k, hk, rfl⟩
    rw [hf k hk]
    calc dist (α k) (β k) = a * dist (Ψ k) (g (pt q l k)) := carry_dist ha _ _
      _ ≤ a * (72*CS*(m+2)^2*E) := by gcongr; exact disp k hk
      _ < ε := hε

end Crystal.Main
