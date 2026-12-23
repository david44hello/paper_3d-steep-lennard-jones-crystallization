-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Exchange of the two sums over pairs of points, counted per period. -/

@[expose] public section
noncomputable section
open Set Function Metric
namespace Crystal.Geo

/-- `D` is a finite system of representatives of the `Λ`-invariant set `Z` modulo `Λ`. -/
structure Reps {V : Type*} [AddCommGroup V] (Λ : AddSubgroup V) (Z : Set V) (D : Finset V) :
    Prop where
  sub : ↑D ⊆ Z
  inv : ∀ l ∈ Λ, ∀ y ∈ Z, l + y ∈ Z
  rep : ∀ y ∈ Z, ∃! d, d ∈ D ∧ y - d ∈ Λ

section General
variable {V M : Type*} [AddCommGroup V] {Λ : AddSubgroup V} {Z : Set V} {D : Finset V}

/-- Pairs with first point in `D` correspond to pairs with second point in `D`, by a translation
in `Λ` of each pair. -/
theorem Reps.exists_bijOn (hR : Reps Λ Z D) : ∃ T : V × V → V × V,
    BijOn T {p | p.1 ∈ D ∧ p.2 ∈ Z} {p | p.1 ∈ Z ∧ p.2 ∈ D} ∧
      ∀ p : V × V, p.1 ∈ D ∧ p.2 ∈ Z → ∃ l ∈ Λ, p.1 = l + (T p).1 ∧ p.2 = l + (T p).2 := by
  have hex : ∀ y, y ∈ Z → ∃ d, d ∈ D ∧ y - d ∈ Λ := fun y hy => (hR.rep y hy).exists
  choose! r hrD hrL using hex
  have huniq : ∀ y ∈ Z, ∀ d ∈ D, y - d ∈ Λ → r y = d := fun y hy d hd hl =>
    (hR.rep y hy).unique ⟨hrD y hy, hrL y hy⟩ ⟨hd, hl⟩
  have hshift : ∀ y ∈ Z, ∀ l ∈ Λ, y - l ∈ Z := fun y hy l hl => by
    have := hR.inv (-l) (neg_mem hl) y hy
    rwa [neg_add_eq_sub] at this
  refine ⟨fun p => (p.1 - (p.2 - r p.2), r p.2), ?_, ?_⟩
  · refine InvOn.bijOn (f' := fun p => (r p.1, p.2 - (p.1 - r p.1))) ⟨?_, ?_⟩ ?_ ?_
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hrx : r (x - (y - r y)) = x := by
        refine huniq _ (hshift x (hR.sub hx) _ (hrL y hy)) x hx ?_
        rw [sub_sub_cancel_left]
        exact neg_mem (hrL y hy)
      simp only [hrx, Prod.mk.injEq, true_and]
      abel
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hry : r (y - (x - r x)) = y := by
        refine huniq _ (hshift y (hR.sub hy) _ (hrL x hx)) y hy ?_
        rw [sub_sub_cancel_left]
        exact neg_mem (hrL x hx)
      simp only [hry, Prod.mk.injEq, and_true]
      abel
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨hshift x (hR.sub hx) _ (hrL y hy), hrD y hy⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨hrD x hx, hshift y (hR.sub hy) _ (hrL x hx)⟩
  · rintro ⟨x, y⟩ ⟨_, hy⟩
    exact ⟨y - r y, hrL y hy, by simp, by simp⟩

/-- An invariant pair function has the same value at two pairs that differ by a translation. -/
theorem eq_of_translate {u : V → V → M} (hinv : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y)
    {p q : V × V} (h : ∃ l ∈ Λ, p.1 = l + q.1 ∧ p.2 = l + q.2) : u p.1 p.2 = u q.1 q.2 := by
  obtain ⟨l, hl, h1, h2⟩ := h
  rw [h1, h2]
  exact hinv l hl _ _

/-- Exchange of root sums for an invariant pair function with finitely many nonzero values in
each row over `D`; the values may lie in any commutative monoid. -/
theorem mass_transport_of_finite [AddCommMonoid M] {u : V → V → M} (hR : Reps Λ Z D)
    (hinv : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y)
    (hs : ∀ x y, u x y ≠ 0 → x ∈ Z ∧ y ∈ Z) (hf : ∀ x ∈ D, {y | u x y ≠ 0}.Finite) :
    (∀ y ∈ D, {x | u x y ≠ 0}.Finite) ∧
      ∑ x ∈ D, ∑ᶠ y, u x y = ∑ y ∈ D, ∑ᶠ x, u x y := by
  classical
  obtain ⟨T, hT, hTu⟩ := hR.exists_bijOn
  have huT : ∀ p : V × V, p.1 ∈ D ∧ p.2 ∈ Z → u p.1 p.2 = u (T p).1 (T p).2 :=
    fun p hp => eq_of_translate hinv (hTu p hp)
  have hA : {p : V × V | p.1 ∈ D ∧ u p.1 p.2 ≠ 0}.Finite := by
    refine (D.finite_toSet.biUnion (t := fun x => Prod.mk x '' {y | u x y ≠ 0})
      fun x hx => (hf x hx).image _).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact mem_biUnion hx ⟨y, hy, rfl⟩
  have hB : {p : V × V | p.2 ∈ D ∧ u p.1 p.2 ≠ 0}.Finite := by
    refine (hA.image T).subset ?_
    rintro p ⟨hp, hu⟩
    obtain ⟨q, hq, rfl⟩ := hT.surjOn ⟨(hs _ _ hu).1, hp⟩
    exact ⟨q, ⟨hq.1, by rwa [huT q hq]⟩, rfl⟩
  refine ⟨fun y hy => (hB.image Prod.fst).subset fun x hx => ⟨(x, y), ⟨hy, hx⟩, rfl⟩, ?_⟩
  -- a sum over the rows in `D` is a sum over pairs
  have rows : ∀ w : V → V → M, {p : V × V | p.1 ∈ D ∧ w p.1 p.2 ≠ 0}.Finite →
      ∑ x ∈ D, ∑ᶠ y, w x y = ∑ᶠ p : V × V, if p.1 ∈ D then w p.1 p.2 else 0 := fun w hw => by
    rw [finsum_curry]
    · rw [finsum_eq_sum_of_support_subset (s := D)]
      · exact Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x hx
        by_contra h
        simp only [Finset.mem_coe] at h
        simp [h] at hx
    · refine hw.subset fun p hp => ?_
      by_cases h : p.1 ∈ D
      · exact ⟨h, by simpa [h] using hp⟩
      · simp [h] at hp
  have hB' : {p : V × V | p.1 ∈ D ∧ u p.2 p.1 ≠ 0}.Finite :=
    (hB.image Prod.swap).subset fun p hp => ⟨p.swap, hp, by simp⟩
  rw [rows u hA, rows (fun x y => u y x) hB']
  have e1 : ∑ᶠ p : V × V, (if p.1 ∈ D then u p.1 p.2 else 0)
      = ∑ᶠ p ∈ {p : V × V | p.1 ∈ D ∧ p.2 ∈ Z}, u p.1 p.2 := by
    rw [finsum_mem_def]
    refine finsum_congr fun p => ?_
    by_cases h : p.1 ∈ D <;> by_cases h' : u p.1 p.2 = 0
    · simp [indicator, h']
    · simp [indicator, h, (hs _ _ h').2]
    · simp [h]
    · simp [h]
  have e2 : ∑ᶠ p : V × V, (if (Equiv.prodComm V V p).1 ∈ D then
        u (Equiv.prodComm V V p).2 (Equiv.prodComm V V p).1 else 0)
      = ∑ᶠ p ∈ {p : V × V | p.1 ∈ Z ∧ p.2 ∈ D}, u p.1 p.2 := by
    rw [finsum_mem_def]
    refine finsum_congr fun p => ?_
    by_cases h : p.2 ∈ D <;> by_cases h' : u p.1 p.2 = 0
    · simp [indicator, h']
    · simp [indicator, h, (hs _ _ h').1]
    · simp [h]
    · simp [h]
  have e3 := finsum_comp_equiv (Equiv.prodComm V V)
    (f := fun p : V × V => if p.1 ∈ D then u p.2 p.1 else 0)
  have e4 := finsum_mem_eq_of_bijOn (f := fun p : V × V => u p.1 p.2)
    (g := fun p : V × V => u p.1 p.2) T hT huT
  exact e1.trans (e4.trans (e2.symm.trans e3))

/-- Exchange of root sums for an invariant pair function whose rows over `D` are summable; the
columns over `D` are then summable too. -/
theorem mass_transport_tsum [NormedAddCommGroup M] [CompleteSpace M] {u : V → V → M}
    (hR : Reps Λ Z D) (hinv : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y)
    (hs : ∀ x y, u x y ≠ 0 → x ∈ Z ∧ y ∈ Z) (hf : ∀ x ∈ D, Summable (u x)) :
    (∀ y ∈ D, Summable fun x => u x y) ∧
      ∑ x ∈ D, ∑' y, u x y = ∑ y ∈ D, ∑' x, u x y := by
  classical
  obtain ⟨T, hT, hTu⟩ := hR.exists_bijOn
  -- a sum over the rows in `D` is a sum over pairs
  have rows : ∀ w : V → V → M, (∀ x ∈ D, Summable (w x)) →
      HasSum (fun p : V × V => if p.1 ∈ D then w p.1 p.2 else 0) (∑ x ∈ D, ∑' y, w x y) :=
    fun w hw => by
      have h1 : ∀ x ∈ D, HasSum (fun p : V × V => if p.1 = x then w x p.2 else 0)
          (∑' y, w x y) := fun x hx => by
        refine ((Prod.mk_right_injective x).hasSum_iff ?_).mp ?_
        · rintro ⟨a, b⟩ hab
          have : a ≠ x := by
            rintro rfl
            exact hab ⟨b, rfl⟩
          simp [this]
        · simpa [comp_def] using (hw x hx).hasSum
      have h2 := hasSum_sum h1
      have h3 : (fun p : V × V => ∑ x ∈ D, if p.1 = x then w x p.2 else 0)
          = fun p => if p.1 ∈ D then w p.1 p.2 else 0 := by
        ext p
        rw [Finset.sum_ite_eq]
      rwa [h3] at h2
  have hrow := rows u hf
  have key : HasSum (fun p : V × V => if p.2 ∈ D then u p.1 p.2 else 0)
      (∑ x ∈ D, ∑' y, u x y) := by
    have e1 : (fun p : V × V => if p.1 ∈ D then u p.1 p.2 else 0)
        = indicator {p : V × V | p.1 ∈ D ∧ p.2 ∈ Z} fun p => u p.1 p.2 := by
      ext p
      by_cases h : p.1 ∈ D <;> by_cases h' : u p.1 p.2 = 0
      · simp [indicator, h']
      · simp [indicator, h, (hs _ _ h').2]
      · simp [indicator, h]
      · simp [indicator, h]
    have e2 : (fun p : V × V => if p.2 ∈ D then u p.1 p.2 else 0)
        = indicator {p : V × V | p.1 ∈ Z ∧ p.2 ∈ D} fun p => u p.1 p.2 := by
      ext p
      by_cases h : p.2 ∈ D <;> by_cases h' : u p.1 p.2 = 0
      · simp [indicator, h']
      · simp [indicator, h, (hs _ _ h').1]
      · simp [indicator, h]
      · simp [indicator, h]
    rw [e1, ← hasSum_subtype_iff_indicator] at hrow
    rw [e2, ← hasSum_subtype_iff_indicator, ← (hT.equiv T).hasSum_iff]
    have e3 : ((fun p : V × V => u p.1 p.2) ∘ Subtype.val) ∘ (hT.equiv T)
        = (fun p : V × V => u p.1 p.2) ∘
          (Subtype.val : {p : V × V | p.1 ∈ D ∧ p.2 ∈ Z} → V × V) := by
      ext p
      exact (eq_of_translate hinv (hTu p.1 p.2)).symm
    rwa [e3]
  have hcol : ∀ y ∈ D, Summable fun x => u x y := fun y hy => by
    have := key.summable.comp_injective (Prod.mk_left_injective y)
    simpa [comp_def, hy] using this
  have hswap := (Equiv.prodComm V V).hasSum_iff.mpr key
  exact ⟨hcol, hswap.unique (rows (fun y x => u x y) hcol)⟩

end General

/-- For a `Λ`-invariant function `u` of pairs of points of `Z` at distance at most `ρ`, the sum
over all pairs whose first point lies in `D` equals the sum over all pairs whose second point
lies in `D`. -/
theorem mass_transport {M : Type*} [AddCommMonoid M] {Λ : AddSubgroup E3} {Z : Set E3}
    {D : Finset E3} {u : E3 → E3 → M} {ρ : ℝ} (hR : Reps Λ Z D)
    (hf : ∀ x, (Z ∩ closedBall x ρ).Finite) (hinv : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y)
    (hs : ∀ x y, u x y ≠ 0 → x ∈ Z ∧ y ∈ Z ∧ dist x y ≤ ρ) :
    ∑ x ∈ D, ∑ᶠ y, u x y = ∑ y ∈ D, ∑ᶠ x, u x y := by
  refine (mass_transport_of_finite hR hinv (fun x y h => ⟨(hs x y h).1, (hs x y h).2.1⟩)
    fun x _ => (hf x).subset fun y hy => ?_).2
  obtain ⟨_, hy', hd⟩ := hs x y hy
  exact ⟨hy', by rwa [mem_closedBall, dist_comm]⟩

end Crystal.Geo
