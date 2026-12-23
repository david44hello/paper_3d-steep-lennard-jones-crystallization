-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.DistanceTable

/-! The surroundings of the origin in an ideal stacking: normalized words and finite checks for the
four possible words on three layers. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Regular
open Crystal.Branch

/-- Four sites of an ideal stacking in mutual contact. -/
def idTet (a : ℤ → ℤ) (S : Finset Ix) : Prop :=
  S.card = 4 ∧ ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → q3 a k k' = 3
/-- Six sites of an ideal stacking, each in contact with all others but one. -/
def idOct (a : ℤ → ℤ) (S : Finset Ix) : Prop :=
  S.card = 6 ∧ ∀ k ∈ S, ∃! k', k' ∈ S ∧ k' ≠ k ∧ q3 a k k' ≠ 3
/-- The number of ordered contacts of a set of sites inside the layers. -/
def flatPairs (a : ℤ → ℤ) (S : Finset Ix) : ℕ :=
  ((S ×ˢ S).filter fun e => q3 a e.1 e.2 = 3 ∧ e.1.2.2 = e.2.2.2).card
/-- The number of ordered contacts of a set of sites between adjacent layers. -/
def steepPairs (a : ℤ → ℤ) (S : Finset Ix) : ℕ :=
  ((S ×ˢ S).filter fun e => q3 a e.1 e.2 = 3 ∧ |e.2.2.2 - e.1.2.2| = 1).card

/-! ### Normalized words -/

/-- The word seen from a site, with letters `0`, `1`, `2` and the letter `0` at the site. -/
def red (a : ℤ → ℤ) (i : Ix) (j : ℤ) : ℤ := (a (i.2.2 + j) - a i.2.2) % 3

/-- The change of indices that moves a site to the origin and normalizes the letters. -/
def mv (a : ℤ → ℤ) (i : Ix) : Ix ≃ Ix where
  toFun k := (k.1 - i.1 + (a k.2.2 - a i.2.2)/3, k.2.1 - i.2.1 + (a k.2.2 - a i.2.2)/3,
    k.2.2 - i.2.2)
  invFun k := (k.1 + i.1 - (a (i.2.2 + k.2.2) - a i.2.2)/3,
    k.2.1 + i.2.1 - (a (i.2.2 + k.2.2) - a i.2.2)/3, i.2.2 + k.2.2)
  left_inv k := by ext <;> simp <;> ring
  right_inv k := by ext <;> simp <;> ring

theorem mv_layer (a : ℤ → ℤ) (i k : Ix) : (mv a i k).2.2 = k.2.2 - i.2.2 := rfl

theorem mv_self (a : ℤ → ℤ) (i : Ix) : mv a i i = 0 := by
  simp [mv]

theorem q3_mv (a : ℤ → ℤ) (i k k' : Ix) :
    q3 (red a i) (mv a i k) (mv a i k') = q3 a k k' := by
  unfold q3 red p3
  simp only [mv, Equiv.coe_fn_mk, add_sub_cancel, Int.emod_def]
  ring

theorem red_zero (a : ℤ → ℤ) (i : Ix) : red a i 0 = 0 := by simp [red]

theorem red_one {a : ℤ → ℤ} (ha : IsWord a) (i : Ix) : red a i 1 ∈ ({1,2} : Finset ℤ) := by
  have h := ha i.2.2
  simp only [red, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem red_neg_one {a : ℤ → ℤ} (ha : IsWord a) (i : Ix) :
    red a i (-1) ∈ ({1,2} : Finset ℤ) := by
  have h := ha (i.2.2 + -1)
  rw [show i.2.2 + -1 + 1 = i.2.2 by ring] at h
  simp only [red, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The letters agree above and below a site exactly when the site is hexagonal. -/
theorem red_eq_iff (a : ℤ → ℤ) (i : Ix) :
    red a i 1 = red a i (-1) ↔ (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1) := by
  simp only [red, ← sub_eq_add_neg]
  omega

/-- A word that is prescribed on the three central layers. -/
def cw (x y : ℤ) (j : ℤ) : ℤ := if j = 1 then x else if j = -1 then y else 0

/-- The twelve contacts of the origin. -/
def star (x y : ℤ) : Finset Ix :=
  {(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(1,-1,0),(-1,1,0),
   (1-x,1-x,1),(-1,0,1),(0,-1,1),(1-y,1-y,-1),(-1,0,-1),(0,-1,-1)}
/-- The indices close to the origin. -/
def nearBox : Finset Ix := Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2 ×ˢ Finset.Icc (-1) 1
/-- The six octahedral partners of the origin. -/
def six (x y : ℤ) : Finset Ix := nearBox.filter fun k => q3 (cw x y) 0 k = 6

theorem q3_congr {a a' : ℤ → ℤ} {i k : Ix} (hi : a i.2.2 = a' i.2.2) (hk : a k.2.2 = a' k.2.2) :
    q3 a i k = q3 a' i k := by unfold q3; rw [hi, hk]

theorem cw_eq {c : ℤ → ℤ} (h0 : c 0 = 0) {j : ℤ} (hj : |j| ≤ 1) : c j = cw (c 1) (c (-1)) j := by
  have h : j = 0 ∨ j = 1 ∨ j = -1 := by rw [abs_le] at hj; omega
  rcases h with rfl | rfl | rfl <;> simp [cw, h0]

theorem q3_cw {c : ℤ → ℤ} (h0 : c 0 = 0) {k k' : Ix} (hk : |k.2.2| ≤ 1) (hk' : |k'.2.2| ≤ 1) :
    q3 c k k' = q3 (cw (c 1) (c (-1))) k k' := q3_congr (cw_eq h0 hk) (cw_eq h0 hk')

/-- Index bounds for two sites at short distance. -/
theorem index_bounds {a : ℤ → ℤ} {i k : Ix} (hc : |a k.2.2 - a i.2.2| ≤ 2) (h : q3 a i k ≤ 6) :
    |k.1 - i.1| ≤ 2 ∧ |k.2.1 - i.2.1| ≤ 2 ∧ |k.2.2 - i.2.2| ≤ 1 ∧
      (q3 a i k ≤ 3 → |k.1 - i.1| ≤ 1 ∧ |k.2.1 - i.2.1| ≤ 1) := by
  unfold q3 at h ⊢
  generalize a k.2.2 - a i.2.2 = c at *
  generalize k.1 - i.1 = m at *
  generalize k.2.1 - i.2.1 = n at *
  generalize k.2.2 - i.2.2 = j at *
  have h1 := p3_nonneg c m n
  have hj : j^2 ≤ 3 := by linarith
  have hj1 : j ≤ 1 := by nlinarith
  have hj2 : -1 ≤ j := by nlinarith
  have hm : (3*m+c)^2 ≤ 4*p3 c m n := by
    unfold p3; nlinarith [sq_nonneg (2*(3*n+c) + (3*m+c))]
  have hn : (3*n+c)^2 ≤ 4*p3 c m n := by
    unfold p3; nlinarith [sq_nonneg (2*(3*m+c) + (3*n+c))]
  have hj0 := sq_nonneg j
  have hs : ∀ t : ℤ, t^2 ≤ 24 → |t| ≤ 4 := fun t ht => by
    rw [abs_le]; constructor <;> nlinarith
  have hs' : ∀ t : ℤ, t^2 ≤ 12 → |t| ≤ 3 := fun t ht => by
    rw [abs_le]; constructor <;> nlinarith
  have em := hs _ (hm.trans (by linarith))
  have en := hs _ (hn.trans (by linarith))
  rw [abs_le] at hc em en
  refine ⟨abs_le.2 (by omega), abs_le.2 (by omega), abs_le.2 ⟨hj2, hj1⟩, fun h3 => ?_⟩
  have em' := abs_le.1 (hs' _ (hm.trans (by linarith)))
  have en' := abs_le.1 (hs' _ (hn.trans (by linarith)))
  exact ⟨abs_le.2 (by omega), abs_le.2 (by omega)⟩

/-! ### Finite checks for the four local words -/

theorem check_star : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    ∀ k ∈ nearBox, q3 (cw x y) 0 k = 3 ↔ k ∈ star x y := by decide +kernel

theorem check_star_card : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    (star x y).card = 12 ∧ (six x y).card = 6 ∧ star x y ⊆ nearBox ∧ 0 ∉ star x y := by
  decide +kernel

/-- The triples of contacts of the origin that are in mutual contact. -/
def triples (x y : ℤ) : Finset (Finset Ix) :=
  ((star x y).powersetCard 3).filter fun T => ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → q3 (cw x y) k k' = 3

theorem check_triples : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    (triples x y).card = 8 ∧ ∀ T ∈ triples x y,
      flatPairs (cw x y) (insert 0 T) = 6 ∧ steepPairs (cw x y) (insert 0 T) = 6 := by
  decide +kernel

/-- The common contacts of the origin and another site. -/
def waist (x y : ℤ) (o : Ix) : Finset Ix := (star x y).filter fun k => q3 (cw x y) o k = 3
/-- The octahedron spanned by the origin and its partner. -/
def octAt (x y : ℤ) (o : Ix) : Finset Ix := insert 0 (insert o (waist x y o))

theorem check_waist : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    ∀ o ∈ nearBox, o ≠ 0 → q3 (cw x y) 0 o ≠ 3 → 4 ≤ (waist x y o).card →
      o ∈ six x y ∧ (waist x y o).card = 4 := by decide +kernel

theorem check_layers : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    ((star x y).filter fun k => k.2.2 = 1).card = 3 ∧
    ((star x y).filter fun k => k.2.2 = -1).card = 3 := by decide +kernel

theorem check_oct : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ), ∀ o ∈ six x y,
    (octAt x y o).card = 6 ∧ (∀ o' ∈ six x y, o' ∈ octAt x y o → o' = o) ∧
    (∀ k ∈ octAt x y o, ∃ k' ∈ octAt x y o, k' ≠ k ∧ q3 (cw x y) k k' ≠ 3 ∧
      ∀ l ∈ octAt x y o, l ≠ k → q3 (cw x y) k l ≠ 3 → l = k') ∧
    flatPairs (cw x y) (octAt x y o) = 12 ∧ steepPairs (cw x y) (octAt x y o) = 12 ∧
    ∀ k ∈ octAt x y o, ∀ k' ∈ octAt x y o, k ≠ k' → q3 (cw x y) k k' ≠ 3 →
      q3 (cw x y) k k' = 6 ∧ |k'.2.2 - k.2.2| = 1 := by decide +kernel

end Crystal.Regular
