-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuadComponent
public import Crystal.Volume.QuadHalf
public import Crystal.Volume.QuadPlanes
public import Crystal.Volume.QuadPlanesTri
public import Crystal.Volume.RadialRegions
import Mathlib

/-!
# Regions of an accurate patch

Every standard region at the center of an accurate patch is a triangle or a quadrilateral.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module
open scoped Classical

section
variable {g : Point ≃ₗᵢ[ℝ] Point} {w : Geo.Z3 → Point} {e e' : ℤ}

/-- A plane with a face above and a contact below separates them. -/
theorem separated (signed : Signed g w (Geo.Star e e')) {r s p q : Geo.Z3}
    (hr : r ∈ Geo.Star e e') (hs : s ∈ Geo.Star e e') (hp : p ∈ Geo.Star e e')
    (hq : q ∈ Geo.Star e e') (bp : Below r s p) (bq : Below r s q) {x : Sphere}
    (pos : 0 < vol g w r s x.val) : x ∉ arc (w p) (w q) := by
  rintro ⟨α, β, hα, hβ, eq⟩
  rw [eq, vol_comb] at pos
  have := mul_nonpos_of_nonneg_of_nonpos hα (signed.below hr hs hp bp)
  have := mul_nonpos_of_nonneg_of_nonpos hβ (signed.below hr hs hq bq)
  linarith

/-- The sides of a triangle. -/
def triSides (a b c : Geo.Z3) : Finset (Geo.Z3 × Geo.Z3) := {(a, b), (b, c), (c, a)}

/-- The sides of a square. -/
def quadSides (a b c d : Geo.Z3) : Finset (Geo.Z3 × Geo.Z3) := {(a, b), (b, c), (c, d), (d, a)}

variable (up : e ∈ ({1, -1} : Finset ℤ)) (dn : e' ∈ ({1, -1} : Finset ℤ))
  (signed : Signed g w (Geo.Star e e'))
include up dn signed

/-- Three mutual contacts bound a face. -/
theorem tri_face {a b c : Geo.Z3} (ha : a ∈ Geo.Star e e') (hb : b ∈ Geo.Star e e')
    (hc : c ∈ Geo.Star e e') (tri : IsTri a b c) :
    Face g w (Geo.Star e e') (triSides a b c) := by
  obtain ⟨ab, bc, ca, pos⟩ := id tri
  have pos₁ : 0 < idet b c a := by rwa [idet_cycle]
  have pos₂ : 0 < idet c a b := by rwa [idet_cycle]
  constructor
  · exact ⟨(a, b), by simp [triSides]⟩
  · simp only [triSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨ha, hb⟩, ⟨hb, hc⟩, hc, ha⟩
  · simp only [triSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨ab, bc, ca⟩
  · simp only [triSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨c, by simp, pos⟩, ⟨a, by simp, pos₁⟩, ⟨b, by simp, pos₂⟩⟩
  · simp only [triSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨c, by simp, pos₂⟩, ⟨a, by simp, pos⟩, ⟨b, by simp, pos₁⟩⟩
  · simp only [triSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Above]
    simp [pos, pos₁, pos₂]
  · intro p hp q hq n x hx
    simp only [triSides, openFace, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Set.mem_ofPred_eq] at hx
    obtain ⟨xab, xbc, xca⟩ := hx
    obtain ⟨r, hr, s, hs, ra, rb, rc, bp, bq, strict⟩ :=
      tri_separate e up e' dn a ha b hb ab c hc tri p hp q hq n
    refine separated signed hr hs hp hq bp bq ?_
    have main := signed.pos ha hb hc pos
    have rule := congrArg (vol g w r s) (cramer g w a b c x.val)
    rw [vol_smul, ← one_smul ℝ (_ • w a + _ • w b), vol_comb, vol_comb, one_mul] at rule
    have la := signed.above hr hs ha ra
    have lb := signed.above hr hs hb rb
    have lc := signed.above hr hs hc rc
    have ta := mul_nonneg xbc.le la
    have tb := mul_nonneg xca.le lb
    have tc := mul_nonneg xab.le lc
    refine pos_of_mul_pos_right (a := vol g w a b (w c)) ?_ main.le
    rw [rule]
    rcases strict with h | h | h
    · have := mul_pos xbc (signed.pos hr hs ha h)
      linarith only [this, tb, tc]
    · have := mul_pos xca (signed.pos hr hs hb h)
      linarith only [this, ta, tc]
    · have := mul_pos xab (signed.pos hr hs hc h)
      linarith only [this, ta, tb]

/-- Four contacts around a square bound a face. -/
theorem quad_face {a b c d : Geo.Z3} (ha : a ∈ Geo.Star e e') (hb : b ∈ Geo.Star e e')
    (hc : c ∈ Geo.Star e e') (hd : d ∈ Geo.Star e e') (quad : IsQuad a b c d) :
    Face g w (Geo.Star e e') (quadSides a b c d) := by
  obtain ⟨ab, bc, cd, da, -, -, pos⟩ := id quad
  obtain ⟨pos₁, pos₂, pos₃⟩ := quad_signs e up e' dn a ha b hb ab c hc bc d hd quad
  have acd : 0 < idet a c d := by rwa [← idet_cycle]
  have abd : 0 < idet a b d := by rwa [← idet_cycle, ← idet_cycle]
  have bca : 0 < idet b c a := by rwa [idet_cycle]
  have cdb : 0 < idet c d b := by rwa [idet_cycle]
  have dac : 0 < idet d a c := by rwa [idet_cycle]
  constructor
  · exact ⟨(a, b), by simp [quadSides]⟩
  · simp only [quadSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨ha, hb⟩, ⟨hb, hc⟩, ⟨hc, hd⟩, hd, ha⟩
  · simp only [quadSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨ab, bc, cd, da⟩
  · simp only [quadSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨c, by simp, pos⟩, ⟨d, by simp, pos₁⟩, ⟨a, by simp, pos₂⟩, ⟨b, by simp, pos₃⟩⟩
  · simp only [quadSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨d, by simp, pos₃⟩, ⟨a, by simp, pos⟩, ⟨b, by simp, pos₁⟩, ⟨c, by simp, pos₂⟩⟩
  · simp only [quadSides, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Above]
    simp [pos, pos₁, pos₂, pos₃, abd, bca, cdb, dac]
  · intro p hp q hq n x hx
    simp only [quadSides, openFace, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      Set.mem_ofPred_eq] at hx
    obtain ⟨xab, xbc, xcd, xda⟩ := hx
    obtain ⟨r, hr, s, hs, ra, rb, rc, rd, bp, bq, strict⟩ :=
      quad_separate e up e' dn a ha b hb ab c hc bc d hd quad p hp q hq n
    refine separated signed hr hs hp hq bp bq ?_
    have la := signed.above hr hs ha ra
    have lb := signed.above hr hs hb rb
    have lc := signed.above hr hs hc rc
    have ld := signed.above hr hs hd rd
    -- the diagonal divides the square into two triangles
    rcases le_total 0 (vol g w c a x.val) with side | side
    · have main := signed.pos ha hb hc pos
      have rule := congrArg (vol g w r s) (cramer g w a b c x.val)
      rw [vol_smul, ← one_smul ℝ (_ • w a + _ • w b), vol_comb, vol_comb, one_mul] at rule
      refine pos_of_mul_pos_right (a := vol g w a b (w c)) ?_ main.le
      rw [rule]
      have tb := mul_nonneg side lb
      rcases strict with h | h
      · have := mul_pos xbc (signed.pos hr hs ha h)
        have := mul_nonneg xab.le lc
        linarith
      · have := mul_pos xab (signed.pos hr hs hc h)
        have := mul_nonneg xbc.le la
        linarith
    · have main := signed.pos ha hc hd acd
      have rule := congrArg (vol g w r s) (cramer g w a c d x.val)
      rw [vol_smul, ← one_smul ℝ (_ • w a + _ • w c), vol_comb, vol_comb, one_mul] at rule
      refine pos_of_mul_pos_right (a := vol g w a c (w d)) ?_ main.le
      rw [rule]
      have side' : 0 ≤ vol g w a c x.val := by
        rw [vol_swap]
        exact neg_nonneg.mpr side
      have td := mul_nonneg side' ld
      rcases strict with h | h
      · have := mul_pos xcd (signed.pos hr hs ha h)
        have := mul_nonneg xda.le lc
        linarith
      · have := mul_pos xda (signed.pos hr hs hc h)
        have := mul_nonneg xcd.le la
        linarith

/-- The sides of the faces of the star. -/
def StarFace (e e' : ℤ) (S : Finset (Geo.Z3 × Geo.Z3)) : Prop :=
  (∃ a ∈ Geo.Star e e', ∃ b ∈ Geo.Star e e', ∃ c ∈ Geo.Star e e', IsTri a b c ∧
    S = triSides a b c) ∨
  ∃ a ∈ Geo.Star e e', ∃ b ∈ Geo.Star e e', ∃ c ∈ Geo.Star e e', ∃ d ∈ Geo.Star e e',
    IsQuad a b c d ∧ S = quadSides a b c d

/-- Every oriented contact is a side of a face. -/
theorem star_faces : ∀ a ∈ Geo.Star e e', ∀ b ∈ Geo.Star e e', Geo.N (a - b) = 9 →
    ∃ S, StarFace e e' S ∧ Face g w (Geo.Star e e') S ∧ (a, b) ∈ S := by
  intro a ha b hb n
  rcases exists_face e up e' dn a ha b hb n with ⟨c, hc, tri⟩ | ⟨c, hc, -, d, hd, quad⟩
  · exact ⟨_, Or.inl ⟨a, ha, b, hb, c, hc, tri, rfl⟩, tri_face up dn signed ha hb hc tri,
      by simp [triSides]⟩
  · exact ⟨_, Or.inr ⟨a, ha, b, hb, c, hc, d, hd, quad, rfl⟩,
      quad_face up dn signed ha hb hc hd quad, by simp [quadSides]⟩

end

section
variable {M : Set Point} {v : Point} {τ : ℝ} {e e' : ℤ} {y : Geo.Z3 → Point}
  (frame : Frame M v τ e e' y)
include frame

/-- The web consists of the arcs between contacts in the star. -/
theorem Frame.web_eq (hτ : τ ≤ 1 / 2) :
    (index M).web id v = net (fun a => y a - v) (Geo.Star e e') := by
  ext x
  constructor
  · rintro ⟨i, j, joined, mem⟩
    obtain ⟨a, ha, b, hb, rfl, rfl, n⟩ := frame.of_joined joined
    exact ⟨a, ha, b, hb, n, mem⟩
  · rintro ⟨a, ha, b, hb, n, mem⟩
    exact ⟨y a, y b, frame.joined hτ ha hb n, mem⟩

/-- Every region is a triangle or a quadrilateral. -/
theorem Frame.triangular_or_quadrilateral (hτ : τ ≤ 1 / 2) {R : Set Sphere}
    (region : (index M).region id v R) :
    (index M).triangular id v R ∨ (index M).quadrilateral id v R := by
  obtain ⟨u, hu, rfl⟩ := region
  obtain ⟨g, signs⟩ := frame.signs
  have signed : Signed g (fun a => y a - v) (Geo.Star e e') := fun a ha b hb c hc ne =>
    signs a (star_mem_shell ha) b (star_mem_shell hb) c (star_mem_shell hc) ne
  have card : 0 < (Geo.Star e e').card := by
    rw [Geo.card_star e frame.up e' frame.dn]
    norm_num
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp card
  obtain ⟨b₀, hb₀, n₀⟩ := exists_contact e frame.up e' frame.dn a₀ ha₀
  rw [frame.web_eq hτ] at hu ⊢
  obtain ⟨S, shape, face, eq⟩ := component_face (star_faces frame.up frame.dn signed) signed
    ha₀ hb₀ n₀ hu
  have nonempty : (openFace g (fun a => y a - v) S).Nonempty :=
    eq ▸ ⟨u, mem_connectedComponentIn hu⟩
  have front := face.frontier_eq signed nonempty
  have half := face.half_sphere signed
  rw [← face.closure_open nonempty] at half
  rw [eq]
  have differ {a b : Geo.Z3} (ha : a ∈ Geo.Star e e') (hb : b ∈ Geo.Star e e')
      (n : Geo.N (a - b) = 18) : y a ≠ y b := by
    intro h
    rw [frame.inj (star_mem_shell ha) (star_mem_shell hb) h, sub_self,
      Geo.N_eq_zero.mpr rfl] at n
    norm_num at n
  rcases shape with ⟨a, ha, b, hb, c, hc, ⟨ab, bc, ca, -⟩, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, d, hd, ⟨ab, bc, cd, da, ac, bd, -⟩, rfl⟩
  · refine Or.inl ⟨y a, y b, y c, frame.joined hτ ha hb ab, frame.joined hτ hb hc bc,
      frame.joined hτ hc ha ca, front.trans ?_⟩
    simp only [triSides, Finset.set_biUnion_insert, Finset.set_biUnion_singleton, id,
      Set.union_assoc]
  · refine Or.inr ⟨y a, y b, y c, y d, differ ha hc ac, differ hb hd bd,
      frame.joined hτ ha hb ab, frame.joined hτ hb hc bc, frame.joined hτ hc hd cd,
      frame.joined hτ hd ha da, front.trans ?_, half⟩
    simp only [quadSides, Finset.set_biUnion_insert, Finset.set_biUnion_singleton, id,
      Set.union_assoc]

/-- A region that is not a triangle is a quadrilateral. -/
theorem Frame.quadrilateral (hτ : τ ≤ 1 / 2) {R : Set Sphere} (region : (index M).region id v R)
    (not : ¬ (index M).triangular id v R) : (index M).quadrilateral id v R :=
  (frame.triangular_or_quadrilateral hτ region).resolve_left not

end

end Crystal.Volume
