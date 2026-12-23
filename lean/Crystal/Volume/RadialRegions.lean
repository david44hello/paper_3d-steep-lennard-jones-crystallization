-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.RadialFrame
public import Crystal.Volume.RadialScore
import Mathlib

/-!
# Triangular regions of an accurate patch

A triangular standard region is the closed triangle over three mutual contacts of the center.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module MeasureTheory
open scoped Classical

/-- Three mutual contacts in a star. -/
structure Mutual (e e' : ℤ) (a b c : Geo.Z3) : Prop where
  ha : a ∈ Geo.Star e e'
  hb : b ∈ Geo.Star e e'
  hc : c ∈ Geo.Star e e'
  ab : Geo.N (a - b) = 9
  bc : Geo.N (b - c) = 9
  ca : Geo.N (c - a) = 9

theorem star_mem_shell {e e' : ℤ} {a : Geo.Z3} (ha : a ∈ Geo.Star e e') : a ∈ shell e e' :=
  Finset.mem_union_left _ ha

theorem ne_of_N {a b : Geo.Z3} (h : Geo.N (a - b) = 9) : a ≠ b := by
  rintro rfl
  rw [sub_self, Geo.N_eq_zero.mpr rfl] at h
  norm_num at h

theorem Mutual.mem {e e' : ℤ} {a b c : Geo.Z3} (h : Mutual e e' a b c) :
    ({a, b, c} : Finset Geo.Z3) ∈ triangles e e' := by
  have ab := ne_of_N h.ab
  have bc := ne_of_N h.bc
  have ca := ne_of_N h.ca
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.ha
    · exact h.hb
    · exact h.hc
  · exact Finset.card_eq_three.mpr ⟨a, b, c, ab, ca.symm, bc, rfl⟩
  · intro x hx z hz ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact h.ab
    · rw [Geo.N_sub_comm]; exact h.ca
    · rw [Geo.N_sub_comm]; exact h.ab
    · exact absurd rfl ne
    · exact h.bc
    · exact h.ca
    · rw [Geo.N_sub_comm]; exact h.bc
    · exact absurd rfl ne

theorem exists_mutual {e e' : ℤ} {F : Finset Geo.Z3} (hF : F ∈ triangles e e') :
    ∃ a b c, Mutual e e' a b c ∧ F = {a, b, c} := by
  obtain ⟨mem, edge⟩ := Finset.mem_filter.mp hF
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp mem
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.mp card
  have ha : a ∈ ({a, b, c} : Finset Geo.Z3) := by simp
  have hb : b ∈ ({a, b, c} : Finset Geo.Z3) := by simp
  have hc : c ∈ ({a, b, c} : Finset Geo.Z3) := by simp
  exact ⟨a, b, c, ⟨sub ha, sub hb, sub hc, edge a ha b hb ab, edge b hb c hc bc,
    edge c hc a ha ac.symm⟩, rfl⟩

/-- The unit vectors in the cone spanned by the labelled vertices of `F`. -/
def spanned (y : Geo.Z3 → Point) (v : Point) (F : Finset Geo.Z3) : Set Sphere :=
  {e | ∃ w : Geo.Z3 → ℝ, (∀ a, 0 ≤ w a) ∧ e.val = ∑ a ∈ F, w a • (y a - v)}

/-- A basis given by three mutual contacts, for which every other near vertex has a negative
coordinate. -/
structure Corner (y : Geo.Z3 → Point) (v : Point) (e e' : ℤ) (a b c : Geo.Z3)
    (B : Basis (Fin 3) ℝ Point) : Prop where
  zero : B 0 = y a - v
  one : B 1 = y b - v
  two : B 2 = y c - v
  beyond : ∀ p ∈ shell e e', p ∉ ({a, b, c} : Finset Geo.Z3) → ∃ k, B.coord k (y p - v) < 0

theorem Corner.closedTri_eq {y : Geo.Z3 → Point} {v : Point} {e e' : ℤ} {a b c : Geo.Z3}
    {B : Basis (Fin 3) ℝ Point} (h : Corner y v e e' a b c B) (m : Mutual e e' a b c) :
    closedTri B = spanned y v {a, b, c} := by
  have ab := ne_of_N m.ab
  have bc := ne_of_N m.bc
  have ca := ne_of_N m.ca
  have sum (w : Geo.Z3 → ℝ) : ∑ x ∈ ({a, b, c} : Finset Geo.Z3), w x • (y x - v) =
      w a • B 0 + w b • B 1 + w c • B 2 := by
    rw [Finset.sum_insert (by simp [ab, ca.symm]), Finset.sum_pair bc, h.zero, h.one, h.two,
      add_assoc]
  ext u
  constructor
  · intro hu
    refine ⟨fun x => if x = a then B.coord 0 u.val else if x = b then B.coord 1 u.val else
      B.coord 2 u.val, fun x => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hu 0
      · exact hu 1
      · exact hu 2
    · rw [sum]
      simp only [↓reduceIte, ab.symm, ca, bc.symm]
      exact expand B u.val
  · rintro ⟨w, hw, eq⟩ k
    rw [sum] at eq
    obtain ⟨h₀, h₁, h₂⟩ := coord_combination B (w a) (w b) (w c)
    rw [eq]
    fin_cases k
    · exact (hw a).trans_eq h₀.symm
    · exact (hw b).trans_eq h₁.symm
    · exact (hw c).trans_eq h₂.symm

section
variable {M : Set Point} {v : Point} {τ : ℝ} {e e' : ℤ} {y : Geo.Z3 → Point}
  (frame : Frame M v τ e e' y)
include frame

/-- Every triangle of contacts gives a basis. -/
theorem Frame.corner {a b c : Geo.Z3} (m : Mutual e e' a b c) :
    ∃ B : Basis (Fin 3) ℝ Point, Corner y v e e' a b c B := by
  obtain ⟨g, signs⟩ := frame.signs
  have sa := star_mem_shell m.ha
  have sb := star_mem_shell m.hb
  have sc := star_mem_shell m.hc
  obtain ⟨ne, others⟩ := triangle_signs e frame.up e' frame.dn a m.ha b m.hb m.ab c m.hc m.bc m.ca
  have main := signs a sa b sb c sc ne
  set D := det (g (y a - v)) (g (y b - v)) (g (y c - v)) with hD
  have hD' : D ≠ 0 := fun h => by simp [h] at main
  have moved := independent_of_det hD'
  have free : LinearIndependent ℝ ![y a - v, y b - v, y c - v] := by
    refine LinearIndependent.of_comp g.toLinearEquiv.toLinearMap ?_
    convert moved using 1
    ext n
    fin_cases n <;> rfl
  let B : Basis (Fin 3) ℝ Point := basisOfLinearIndependentOfCardEqFinrank free (by simp)
  have value (n : Fin 3) : B n = ![y a - v, y b - v, y c - v] n := by
    simp [B]
  have h₀ : B 0 = y a - v := value 0
  have h₁ : B 1 = y b - v := value 1
  have h₂ : B 2 = y c - v := value 2
  refine ⟨B, h₀, h₁, h₂, fun p hp not => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at not
  have eq : g (y p - v) = B.coord 0 (y p - v) • g (y a - v) +
      B.coord 1 (y p - v) • g (y b - v) + B.coord 2 (y p - v) • g (y c - v) := by
    have := congrArg g (expand B (y p - v))
    rwa [map_add, map_add, map_smul, map_smul, map_smul, h₀, h₁, h₂] at this
  -- opposite integer signs force a negative coordinate
  have key {s : ℤ} {α : ℝ} (opposite : s * idet a b c < 0) (h : 0 < (s : ℝ) * (α * D)) :
      α < 0 := by
    have opposite' : (s : ℝ) * idet a b c < 0 := by exact_mod_cast opposite
    by_contra not
    have prod := mul_pos h main
    have square : 0 ≤ α * D ^ 2 := mul_nonneg (not_lt.mp not) (sq_nonneg D)
    have := mul_nonpos_of_nonpos_of_nonneg opposite'.le square
    have same : (s : ℝ) * (α * D) * ((idet a b c : ℝ) * D) =
        (s : ℝ) * idet a b c * (α * D ^ 2) := by ring
    linarith only [prod, this, same]
  have nonzero {s : ℤ} (h : s * idet a b c < 0) : s ≠ 0 := by
    rintro rfl
    simp at h
  rcases others p hp with h | h | h | h | h | h
  · exact absurd h not.1
  · exact absurd h not.2.1
  · exact absurd h not.2.2
  · refine ⟨0, key h ?_⟩
    have := signs p hp b sb c sc (nonzero h)
    rwa [eq, det_first, ← hD] at this
  · refine ⟨1, key h ?_⟩
    have := signs a sa p hp c sc (nonzero h)
    rwa [eq, det_second, ← hD] at this
  · refine ⟨2, key h ?_⟩
    have := signs a sa b sb p hp (nonzero h)
    rwa [eq, det_third, ← hD] at this

omit frame in
theorem short_iff {x w : Point} (ne : x ≠ w) {pair : Finset Point}
    (mem : ∀ z, z ∈ pair ↔ z = x ∨ z = w) :
    pair ∈ (index M).short ↔ x ∈ M ∧ w ∈ M ∧ dist x w ≤ 2 * t₀ := by
  constructor
  · rintro ⟨x', hx, w', hw, -, rfl, d⟩
    have h₁ := (mem x).mpr (Or.inl rfl)
    have h₂ := (mem w).mpr (Or.inr rfl)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl ne
    · exact ⟨hx, hw, d⟩
    · exact ⟨hw, hx, by rwa [dist_comm]⟩
    · exact absurd rfl ne
  · rintro ⟨hx, hw, d⟩
    refine ⟨x, hx, w, hw, ne, ?_, d⟩
    ext z
    rw [mem, Finset.mem_insert, Finset.mem_singleton]

/-- Contacts in the star are joined. -/
theorem Frame.joined (hτ : τ ≤ 1 / 2) {a b : Geo.Z3} (ha : a ∈ Geo.Star e e')
    (hb : b ∈ Geo.Star e e') (n : Geo.N (a - b) = 9) : (index M).joined v (y a) (y b) := by
  have sa := star_mem_shell ha
  have sb := star_mem_shell hb
  have ne : y a ≠ y b := fun h => ne_of_N n (frame.inj sa sb h)
  have two : 2 + τ ≤ 2 * t₀ := by
    unfold t₀
    linarith only [hτ]
  have na := (frame.mem a sa).2
  have nb := (frame.mem b sb).2
  refine ⟨na, nb, ne,
    (short_iff na.symm fun z => by simp).mpr ⟨frame.center, (frame.mem a sa).1, ?_⟩,
    (short_iff nb.symm fun z => by simp).mpr ⟨frame.center, (frame.mem b sb).1, ?_⟩,
    (short_iff ne fun z => by simp).mpr
      ⟨(frame.mem a sa).1, (frame.mem b sb).1, (frame.near a ha b hb n).trans two⟩⟩
  · rw [dist_comm]
    exact (frame.star a ha).trans two
  · rw [dist_comm]
    exact (frame.star b hb).trans two

/-- Vertices at distance at most `2 t₀` from the center are labelled by the star. -/
theorem Frame.label {x : Point} (hx : x ∈ M) (ne : x ≠ v) (d : dist x v ≤ 2 * t₀) :
    ∃ a ∈ Geo.Star e e', y a = x := by
  obtain ⟨a, ha, eq⟩ := frame.cover x hx ne (d.trans two_t₀_lt.le)
  rcases Finset.mem_union.mp ha with h | h
  · exact ⟨a, h, eq⟩
  · have := frame.far a h
    rw [eq] at this
    exact absurd d (not_le.mpr this)

/-- Joined vertices are contacts in the star. -/
theorem Frame.of_joined {x w : Point} (h : (index M).joined v x w) :
    ∃ a ∈ Geo.Star e e', ∃ b ∈ Geo.Star e e', y a = x ∧ y b = w ∧ Geo.N (a - b) = 9 := by
  obtain ⟨nx, nw, ne, sx, sw, s⟩ := h
  obtain ⟨-, hx, dx⟩ := (short_iff nx.symm fun z => by simp).mp sx
  obtain ⟨-, hw, dw⟩ := (short_iff nw.symm fun z => by simp).mp sw
  obtain ⟨-, -, d⟩ := (short_iff ne fun z => by simp).mp s
  rw [dist_comm] at dx dw
  obtain ⟨a, ha, rfl⟩ := frame.label hx nx dx
  obtain ⟨b, hb, rfl⟩ := frame.label hw nw dw
  refine ⟨a, ha, b, hb, rfl, rfl, ?_⟩
  by_contra not
  exact absurd d (not_le.mpr (frame.apart a ha b hb (fun h => ne (by rw [h])) not))

/-- The sides of every triangle of contacts belong to the web. -/
theorem Frame.sides_web (hτ : τ ≤ 1 / 2) {a b c : Geo.Z3} (m : Mutual e e' a b c)
    {B : Basis (Fin 3) ℝ Point} (corner : Corner y v e e' a b c B) :
    sides B ⊆ (index M).web id v := by
  unfold sides
  rw [corner.zero, corner.one, corner.two]
  rintro u ((h | h) | h)
  · exact ⟨_, _, frame.joined hτ m.ha m.hb m.ab, h⟩
  · exact ⟨_, _, frame.joined hτ m.hb m.hc m.bc, h⟩
  · exact ⟨_, _, frame.joined hτ m.hc m.ha m.ca, h⟩

/-- A triangular region is the closed triangle over three mutual contacts. -/
theorem Frame.triangular (hτ : τ ≤ 1 / 2) {R : Set Sphere} (region : (index M).region id v R)
    (triangular : (index M).triangular id v R) :
    ∃ a b c B, Mutual e e' a b c ∧ Corner y v e e' a b c B ∧ R = closedTri B := by
  obtain ⟨u, hu, rfl⟩ := region
  set C := connectedComponentIn ((index M).web id v)ᶜ u with hC
  have conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have nonempty : C.Nonempty := ⟨u, mem_connectedComponentIn hu⟩
  have off : C ⊆ ((index M).web id v)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨i, j, k, ij, jk, ki, front⟩ := triangular
  obtain ⟨a, ha, b, hb, rfl, rfl, ab⟩ := frame.of_joined ij
  obtain ⟨b', hb', c, hc, eqb, rfl, bc⟩ := frame.of_joined jk
  obtain ⟨c', hc', a', ha', eqc, eqa, ca⟩ := frame.of_joined ki
  obtain rfl := frame.inj (star_mem_shell hb') (star_mem_shell hb) eqb
  obtain rfl := frame.inj (star_mem_shell hc') (star_mem_shell hc) eqc
  obtain rfl := frame.inj (star_mem_shell ha') (star_mem_shell ha) eqa
  have m : Mutual e e' a' b' c' := ⟨ha, hb, hc, ab, bc, ca⟩
  obtain ⟨B, corner⟩ := frame.corner m
  have front' : frontier (closure C) = sides B := by
    unfold sides
    rw [corner.zero, corner.one, corner.two]
    exact front
  have avoid {a b c : Geo.Z3} (m : Mutual e e' a b c) {B : Basis (Fin 3) ℝ Point}
      (corner : Corner y v e e' a b c B) : Disjoint C (sides B) :=
    Set.disjoint_left.mpr fun x hx hs => off hx (frame.sides_web hτ m corner hs)
  refine ⟨a', b', c', B, m, corner, ?_⟩
  rcases inside_or_outside B conn (avoid m corner) with inside | outside
  · exact closure_inside B nonempty inside front'
  · exfalso
    have dense := closure_outside B nonempty outside front'
    -- a second triangle
    have many : 1 < (triangles e e').card := by
      rw [card_triangles e frame.up e' frame.dn]
      norm_num
    obtain ⟨F, hF, ne⟩ := Finset.exists_mem_ne many ({a', b', c'} : Finset Geo.Z3)
    obtain ⟨p, q, r, m₂, rfl⟩ := exists_mutual hF
    obtain ⟨B₂, corner₂⟩ := frame.corner m₂
    have three {a b c : Geo.Z3} (m : Mutual e e' a b c) : ({a, b, c} : Finset Geo.Z3).card = 3 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp m.mem).1).2
    -- one of its vertices is not a vertex of the first
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ ({p, q, r} : Finset Geo.Z3), x ∉ ({a', b', c'} : Finset Geo.Z3) := by
      by_contra! sub
      exact ne (Finset.eq_of_subset_of_card_le sub (by rw [three m, three m₂]))
    have vertex : ∃ k n, B.coord k (B₂ n) < 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · obtain ⟨k, hk⟩ := corner.beyond _ (star_mem_shell m₂.ha) hx'
        exact ⟨k, 0, by rwa [corner₂.zero]⟩
      · obtain ⟨k, hk⟩ := corner.beyond _ (star_mem_shell m₂.hb) hx'
        exact ⟨k, 1, by rwa [corner₂.one]⟩
      · obtain ⟨k, hk⟩ := corner.beyond _ (star_mem_shell m₂.hc) hx'
        exact ⟨k, 2, by rwa [corner₂.two]⟩
    -- a vertex of the star outside both triangles
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ Geo.Star e e',
        z ∉ ({a', b', c'} : Finset Geo.Z3) ∪ {p, q, r} := by
      refine Finset.exists_mem_notMem_of_card_lt_card ?_
      refine (Finset.card_union_le _ _).trans_lt ?_
      rw [three m, three m₂, Geo.card_star e frame.up e' frame.dn]
      norm_num
    rw [Finset.mem_union, not_or] at hz'
    obtain ⟨k₁, h₁⟩ := corner.beyond z (star_mem_shell hz) hz'.1
    obtain ⟨k₂, h₂⟩ := corner₂.beyond z (star_mem_shell hz) hz'.2
    obtain ⟨k, n, hkn⟩ := vertex
    exact not_dense_outside B conn (avoid m₂ corner₂) dense hkn h₁ h₂

/-- The only simplex of the Q-system at the center in the cone over a triangle. -/
theorem Frame.sole {a b c : Geo.Z3} {B : Basis (Fin 3) ℝ Point}
    (corner : Corner y v e e' a b c B) {S : Finset Point} (system : QSystem M S) (hv : v ∈ S)
    (cone : ∀ x ∈ S, ∀ m, 0 ≤ B.coord m (x - v)) : S = {v, y a, y b, y c} := by
  have basic := QSystem.basic system
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · by_cases ne : x = v
    · simp [ne]
    · obtain ⟨p, hp, rfl⟩ := frame.cover x (basic.1 hx) ne (basic.2.2 x hx v hv)
      by_cases mem : p ∈ ({a, b, c} : Finset Geo.Z3)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at mem
        rcases mem with rfl | rfl | rfl <;> simp
      · obtain ⟨k, hk⟩ := corner.beyond p hp mem
        exact absurd (cone _ hx k) (not_le.mpr hk)
  · rw [basic.2.1]
    exact Finset.card_le_four

end

end Crystal.Volume
