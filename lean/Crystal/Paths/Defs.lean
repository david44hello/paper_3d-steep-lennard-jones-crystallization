-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs

/-! Labelled graph balls, charts and first variations in a pure crystal. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

/-- Three times the squared distance of two labels in the unit crystal, as an integer. -/
def dsq3 (q : Cr) (i k : Ix) : ℤ :=
  let a := k.1 - i.1
  let b := k.2.1 - i.2.1
  let c := k.2.2 - i.2.2
  let e := off q k.2.2 - off q i.2.2
  3 * (a ^ 2 + a * b + b ^ 2) + 3 * e * (a + b) + e ^ 2 + 2 * c ^ 2

/-- Both spacings are within `κ` of `1`, and they are equal in the cubic crystal. -/
def Adz (q : Cr) (κ : ℝ) (z : ℝ × ℝ) : Prop :=
  |z.1 - 1| ≤ κ ∧ |z.2 - 1| ≤ κ ∧ (q = .F → z.1 = z.2)

/-- A label together with its twelve contacts. -/
def star (q : Cr) (i : Ix) : Finset Ix :=
  ((Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3).image (i + ·)).filter
    (dsq3 q i · ≤ 3)

/-- The ball of given radius around a label in the contact graph. -/
def B (q : Cr) (i : Ix) : ℕ → Finset Ix
  | 0 => {i}
  | n + 1 => (B q i n).biUnion (star q)

/-- The ball of given radius around a point in the contact graph of a point set, where points at
distance less than `1.1` are in contact. -/
def XB (X : Set E3) (x : E3) : ℕ → Set E3
  | 0 => {x}
  | n + 1 => {y ∈ X | ∃ y₀ ∈ XB X x n, dist y y₀ < 11 / 10}

/-- The space group of a pure crystal, acting on the labels. A permutation belongs to it when it is
induced by an isometry for each admissible pair of spacings. -/
def Sym (q : Cr) : Subgroup (Equiv.Perm Ix) where
  carrier := {π | ∀ z : ℝ × ℝ, 0 < z.1 → z.1 ^ 2 < 3 * z.2 ^ 2 → (q = .F → z.1 = z.2) →
    ∃ A : E3 ≃ᵢ E3, ∀ k, A (pt q z k) = pt q z (π k)}
  mul_mem' {π ρ} hπ hρ z h1 h2 h3 := by
    obtain ⟨A, hA⟩ := hπ z h1 h2 h3
    obtain ⟨A', hA'⟩ := hρ z h1 h2 h3
    exact ⟨A'.trans A, fun k => by simp [hA, hA']⟩
  one_mem' _ _ _ _ := ⟨IsometryEquiv.refl E3, fun _ => rfl⟩
  inv_mem' {π} hπ z h1 h2 h3 := by
    obtain ⟨A, hA⟩ := hπ z h1 h2 h3
    refine ⟨A.symm, fun k => ?_⟩
    rw [IsometryEquiv.symm_apply_eq, hA]
    exact congrArg (pt q z) (π.apply_symm_apply k).symm

/-- A chart at the label `i`: labels at unit-crystal distance at most `2` from `i` are sent into
`X`, within `τ` of a rigid copy of the crystal, with contact lengths wrong by at most `E`, and every
point of `X` in contact with the centre is the image of a contact of `i`. -/
structure IsChart (q : Cr) (z : ℝ × ℝ) (X : Set E3) (τ E : ℝ) (i : Ix) (φ : Ix → E3) : Prop where
  mem : ∀ k, dsq3 q i k ≤ 12 → φ k ∈ X
  near : ∃ g : E3 ≃ᵢ E3, ∀ k, dsq3 q i k ≤ 12 → dist (φ k) (g (pt q z k)) ≤ τ
  onto : ∀ y ∈ X, dist y (φ i) < 11 / 10 → ∃ k ∈ star q i, φ k = y
  strain : ∀ k l, dsq3 q i k ≤ 12 → dsq3 q i l ≤ 12 → dsq3 q k l = 3 →
    |dist (φ k) (φ l) - dist (pt q z k) (pt q z l)| ≤ E

/-- The point `y` is the centre of a chart. -/
def GoodAt (q : Cr) (z : ℝ × ℝ) (X : Set E3) (τ E : ℝ) (y : E3) : Prop :=
  ∃ φ, IsChart q z X τ E 0 φ ∧ φ 0 = y

/-- `Ψ` labels the ball of radius `n` around `i`: on the star of every label of this ball it agrees
with a chart. -/
def IsLab (q : Cr) (z : ℝ × ℝ) (X : Set E3) (τ E : ℝ) (i : Ix) (n : ℕ) (Ψ : Ix → E3) : Prop :=
  ∀ j ∈ B q i n, ∃ ψ, IsChart q z X τ E j ψ ∧ ∀ k ∈ star q j, ψ k = Ψ k

/-- The first variation of the distance of two labels under a displacement field. -/
def Lin (q : Cr) (z : ℝ × ℝ) (u : Ix → E3) (k l : Ix) : ℝ :=
  inner ℝ (pt q z l - pt q z k) (u l - u k) / ‖pt q z l - pt q z k‖

/-- The ordered contacts inside a graph ball. -/
def EP (q : Cr) (x : Ix) (r : ℕ) : Finset (Ix × Ix) :=
  (B q x r ×ˢ B q x r).filter (fun e => dsq3 q e.1 e.2 = 3)

/-- Infinitesimal rigid motions. -/
def IsInf (W : E3 →ᵃ[ℝ] E3) : Prop := ∀ p p', inner ℝ (p - p') (W p - W p') = 0

/-- Rigidity of the cells at one label: a map close to a rigid copy whose contact lengths are wrong
by at most `E` is within `CS * E` of a rigid copy. -/
def Rig (q : Cr) (z : ℝ × ℝ) (τ CS : ℝ) : Prop :=
  ∀ i (φ : Ix → E3) (g₀ : E3 ≃ᵢ E3) (E : ℝ), 0 ≤ E →
  (∀ k, dsq3 q i k ≤ 6 → dist (φ k) (g₀ (pt q z k)) ≤ τ) →
  (∀ k l, dsq3 q i k ≤ 6 → dsq3 q i l ≤ 6 → dsq3 q k l = 3 →
    |dist (φ k) (φ l) - dist (pt q z k) (pt q z l)| ≤ E) →
  ∃ g : E3 ≃ᵢ E3, ∀ k, dsq3 q i k ≤ 6 → dist (φ k) (g (pt q z k)) ≤ CS * E

/-- Infinitesimal rigidity of the cells at one label. -/
def RigInf (q : Cr) (z : ℝ × ℝ) (CI : ℝ) : Prop :=
  ∀ i (u : Ix → E3) (M : ℝ), 0 ≤ M →
  (∀ k l, dsq3 q i k ≤ 6 → dsq3 q i l ≤ 6 → dsq3 q k l = 3 → |Lin q z u k l| ≤ M) →
  ∃ W : E3 →ᵃ[ℝ] E3, IsInf W ∧ ∀ k, dsq3 q i k ≤ 6 → ‖u k - W (pt q z k)‖ ≤ CI * M

/-- From every label, some contact is closer to a given target by at least `1/10`, as long as the
target is at distance at least `1`. -/
def Step (q : Cr) (z : ℝ × ℝ) : Prop :=
  ∀ i (p : E3), 1 ≤ dist p (pt q z i) →
    ∃ k ∈ star q i, dist p (pt q z k) ≤ dist p (pt q z i) - 1 / 10

/-- Every congruence of two complete stars extends to an element of the space group. -/
def StarExt (q : Cr) : Prop :=
  ∀ a b (ρ : Ix → Ix), ρ b = a → (∀ k ∈ star q b, ρ k ∈ star q a) →
  (∀ k ∈ star q b, ∀ l ∈ star q b, dsq3 q (ρ k) (ρ l) = dsq3 q k l) →
  ∃ π ∈ Sym q, ∀ k ∈ star q b, π k = ρ k

/-- The standing assumptions on the spacings, the tolerance and the rigidity constant. -/
structure Ctx (q : Cr) (z : ℝ × ℝ) (τ CS : ℝ) : Prop where
  adm : Adz q (1 / 1000) z
  t0 : 0 ≤ τ
  t1 : τ ≤ 1 / 200
  c1 : 1 ≤ CS
  rig : Rig q z τ CS
  ext : StarExt q

end Crystal.Paths
