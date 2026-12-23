-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuadSigns
public import Crystal.Volume.QuadSphere
import Mathlib

/-!
# Faces on the sphere

A face is given by its oriented sides. Its open cone consists of the points on the positive side
of every side. The face is connected and its frontier is the union of its sides.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module Filter Topology
open scoped Classical

/-- The determinant of the labelled vectors `a`, `b` and the vector `x`, after an isometry. -/
def vol (g : Point ≃ₗᵢ[ℝ] Point) (w : Geo.Z3 → Point) (a b : Geo.Z3) (x : Point) : ℝ :=
  det (g (w a)) (g (w b)) (g x)

/-- Nonzero determinants of labelled vectors have the signs of the ideal star. -/
def Signed (g : Point ≃ₗᵢ[ℝ] Point) (w : Geo.Z3 → Point) (I : Finset Geo.Z3) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, idet a b c ≠ 0 → 0 < (idet a b c : ℝ) * vol g w a b (w c)

section
variable (g : Point ≃ₗᵢ[ℝ] Point) (w : Geo.Z3 → Point)

theorem vol_comb (a b : Geo.Z3) (α β : ℝ) (x z : Point) :
    vol g w a b (α • x + β • z) = α * vol g w a b x + β * vol g w a b z := by
  simp only [vol, det, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vol_smul (a b : Geo.Z3) (α : ℝ) (x : Point) :
    vol g w a b (α • x) = α * vol g w a b x := by
  simp only [vol, det, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vol_zero (a b : Geo.Z3) : vol g w a b 0 = 0 := by simp [vol, det]

theorem vol_left (a b : Geo.Z3) : vol g w a b (w a) = 0 := by
  simp only [vol, det]
  ring

theorem vol_right (a b : Geo.Z3) : vol g w a b (w b) = 0 := by
  simp only [vol, det]
  ring

theorem vol_swap (a b : Geo.Z3) (x : Point) : vol g w b a x = -vol g w a b x := by
  simp only [vol, det]
  ring

theorem vol_cycle (a b c : Geo.Z3) : vol g w b c (w a) = vol g w a b (w c) := by
  simp only [vol, det]
  ring

theorem vol_continuous (a b : Geo.Z3) : Continuous (vol g w a b) := by
  unfold vol det
  fun_prop

/-- Cramer's rule. -/
theorem cramer (a b c : Geo.Z3) (x : Point) : vol g w a b (w c) • x =
    vol g w b c x • w a + vol g w c a x • w b + vol g w a b x • w c := by
  apply g.injective
  simp only [map_add, map_smul]
  ext n
  fin_cases n <;>
    simp only [vol, det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem idet_cycle (a b c : Geo.Z3) : idet b c a = idet a b c := by
  unfold idet
  ring

theorem idet_swap (a b c : Geo.Z3) : idet b a c = -idet a b c := by
  unfold idet
  ring

variable {g w} {I : Finset Geo.Z3}

theorem Signed.pos (signed : Signed g w I) {a b c : Geo.Z3} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (h : 0 < idet a b c) : 0 < vol g w a b (w c) :=
  (pos_iff_pos_of_mul_pos (signed a ha b hb c hc h.ne')).mp (by exact_mod_cast h)

theorem Signed.neg (signed : Signed g w I) {a b c : Geo.Z3} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (h : idet a b c < 0) : vol g w a b (w c) < 0 :=
  (neg_iff_neg_of_mul_pos (signed a ha b hb c hc h.ne)).mp (by exact_mod_cast h)

theorem Signed.above (signed : Signed g w I) {a b c : Geo.Z3} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (h : Above a b c) : 0 ≤ vol g w a b (w c) := by
  rcases h with rfl | rfl | h
  · exact (vol_left g w _ _).ge
  · exact (vol_right g w _ _).ge
  · exact (signed.pos ha hb hc h).le

theorem Signed.below (signed : Signed g w I) {a b c : Geo.Z3} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (h : Below a b c) : vol g w a b (w c) ≤ 0 := by
  rcases h with rfl | rfl | h
  · exact (vol_left g w _ _).le
  · exact (vol_right g w _ _).le
  · exact (signed.neg ha hb hc h).le

variable (g w)

/-- The open face with the oriented sides `S`. -/
def openFace (S : Finset (Geo.Z3 × Geo.Z3)) : Set Sphere :=
  {x | ∀ s ∈ S, 0 < vol g w s.1 s.2 x.val}

/-- The closed face with the oriented sides `S`. -/
def closedFace (S : Finset (Geo.Z3 × Geo.Z3)) : Set Sphere :=
  {x | ∀ s ∈ S, 0 ≤ vol g w s.1 s.2 x.val}

/-- Oriented sides that bound a face of labelled vectors. -/
structure Face (I : Finset Geo.Z3) (S : Finset (Geo.Z3 × Geo.Z3)) : Prop where
  nonempty : S.Nonempty
  mem : ∀ s ∈ S, s.1 ∈ I ∧ s.2 ∈ I
  contact : ∀ s ∈ S, Geo.N (s.1 - s.2) = 9
  next : ∀ s ∈ S, ∃ c, (s.2, c) ∈ S ∧ 0 < idet s.1 s.2 c
  prev : ∀ s ∈ S, ∃ d, (d, s.1) ∈ S ∧ 0 < idet d s.1 s.2
  above : ∀ s ∈ S, ∀ t ∈ S, Above t.1 t.2 s.1 ∧ Above t.1 t.2 s.2
  apart : ∀ p ∈ I, ∀ q ∈ I, Geo.N (p - q) = 9 → ∀ x ∈ openFace g w S, x ∉ arc (w p) (w q)

variable {g w} {S : Finset (Geo.Z3 × Geo.Z3)}

theorem openFace_subset : openFace g w S ⊆ closedFace g w S := fun _ hx s hs => (hx s hs).le

theorem isOpen_openFace : IsOpen (openFace g w S) := by
  have : openFace g w S = ⋂ s ∈ S, {x : Sphere | 0 < vol g w s.1 s.2 x.val} := by
    ext x
    simp [openFace]
  rw [this]
  exact isOpen_biInter_finset fun s _ =>
    isOpen_lt continuous_const ((vol_continuous g w s.1 s.2).comp continuous_subtype_val)

theorem isClosed_closedFace : IsClosed (closedFace g w S) := by
  have : closedFace g w S = ⋂ s ∈ S, {x : Sphere | 0 ≤ vol g w s.1 s.2 x.val} := by
    ext x
    simp [closedFace]
  rw [this]
  exact isClosed_biInter fun s _ =>
    isClosed_le continuous_const ((vol_continuous g w s.1 s.2).comp continuous_subtype_val)

theorem vol_ray (a b : Geo.Z3) (x : Point) (hx : x ≠ 0) :
    vol g w a b (ray x hx).val = ‖x‖⁻¹ * vol g w a b x := vol_smul g w a b _ x

theorem openFace_preconnected (nonempty : S.Nonempty) : IsPreconnected (openFace g w S) := by
  refine trace_preconnected (U := {x | ∀ s ∈ S, 0 < vol g w s.1 s.2 x}) ?_ ?_ ?_
  · intro x hx z hz α β hα hβ sum s hs
    rw [vol_comb]
    rcases hα.eq_or_lt with rfl | hα
    · obtain rfl : β = 1 := by linarith only [sum]
      linarith only [hz s hs]
    · exact add_pos_of_pos_of_nonneg (mul_pos hα (hx s hs)) (mul_nonneg hβ (hz s hs).le)
  · intro h
    obtain ⟨s, hs⟩ := nonempty
    exact (h s hs).ne' (vol_zero g w _ _)
  · intro x hx α hα s hs
    rw [vol_smul]
    exact mul_pos hα (hx s hs)

namespace Face
variable (face : Face g w I S) (signed : Signed g w I)
include face

/-- The opposite of a side is not a side. -/
theorem no_reverse {a b : Geo.Z3} (h : (a, b) ∈ S) : (b, a) ∉ S := by
  intro h'
  obtain ⟨c, hc, sign⟩ := face.next _ h
  rcases (face.above _ hc _ h').2 with eq | eq | pos
  · simp only at eq sign
    subst eq
    unfold idet at sign
    ring_nf at sign
    exact lt_irrefl _ sign
  · simp only at eq sign
    subst eq
    unfold idet at sign
    ring_nf at sign
    exact lt_irrefl _ sign
  · simp only at pos sign
    rw [idet_swap] at pos
    omega

include signed

/-- The interior of a side lies strictly inside all other sides. -/
theorem strict {s t : Geo.Z3 × Geo.Z3} (hs : s ∈ S) (ht : t ∈ S) (ne : t ≠ s) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : 0 < vol g w t.1 t.2 (α • w s.1 + β • w s.2) := by
  obtain ⟨m₁, m₂⟩ := face.mem s hs
  obtain ⟨n₁, n₂⟩ := face.mem t ht
  obtain ⟨h₁, h₂⟩ := face.above s hs t ht
  have low₁ := signed.above n₁ n₂ m₁ h₁
  have low₂ := signed.above n₁ n₂ m₂ h₂
  have differ : s.1 ≠ s.2 := by
    intro h
    have := face.contact s hs
    rw [h, sub_self, Geo.N_eq_zero.mpr rfl] at this
    norm_num at this
  rw [vol_comb]
  by_cases p₁ : 0 < idet t.1 t.2 s.1
  · exact add_pos_of_pos_of_nonneg (mul_pos hα (signed.pos n₁ n₂ m₁ p₁)) (mul_nonneg hβ.le low₂)
  by_cases p₂ : 0 < idet t.1 t.2 s.2
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα.le low₁) (mul_pos hβ (signed.pos n₁ n₂ m₂ p₂))
  exfalso
  have h₁ : s.1 = t.1 ∨ s.1 = t.2 := by
    rcases h₁ with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h p₁]
  have h₂ : s.2 = t.1 ∨ s.2 = t.2 := by
    rcases h₂ with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h p₂]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact differ (h₁.trans h₂.symm)
  · exact ne (Prod.ext h₁.symm h₂.symm)
  · refine face.no_reverse (a := s.1) (b := s.2) hs ?_
    rw [h₁, h₂]
    exact ht
  · exact differ (h₁.trans h₂.symm)

/-- A side is the part of the closed face in its plane. -/
theorem arc_eq {s : Geo.Z3 × Geo.Z3} (hs : s ∈ S) : arc (w s.1) (w s.2) =
    closedFace g w S ∩ {x | vol g w s.1 s.2 x.val = 0} := by
  obtain ⟨m₁, m₂⟩ := face.mem s hs
  ext x
  constructor
  · rintro ⟨α, β, hα, hβ, eq⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨n₁, n₂⟩ := face.mem t ht
      obtain ⟨h₁, h₂⟩ := face.above s hs t ht
      rw [eq, vol_comb]
      exact add_nonneg (mul_nonneg hα (signed.above n₁ n₂ m₁ h₁))
        (mul_nonneg hβ (signed.above n₁ n₂ m₂ h₂))
    · change vol g w s.1 s.2 x.val = 0
      rw [eq, vol_comb, vol_left, vol_right, mul_zero, mul_zero, add_zero]
  · rintro ⟨inside, zero⟩
    change vol g w s.1 s.2 x.val = 0 at zero
    obtain ⟨c, hc, sign⟩ := face.next s hs
    obtain ⟨d, hd, sign'⟩ := face.prev s hs
    have mc := (face.mem _ hc).2
    have md := (face.mem _ hd).1
    have pos := signed.pos m₁ m₂ mc sign
    have pos' := signed.pos md m₁ m₂ sign'
    have rule := cramer g w s.1 s.2 c x.val
    rw [zero, zero_smul, add_zero] at rule
    set D := vol g w s.1 s.2 (w c)
    have eq : x.val = (D⁻¹ * vol g w s.2 c x.val) • w s.1 +
        (D⁻¹ * vol g w c s.1 x.val) • w s.2 := by
      rw [mul_smul, mul_smul, ← smul_add, ← rule, smul_smul, inv_mul_cancel₀ pos.ne', one_smul]
    refine ⟨_, _, mul_nonneg (inv_pos.mpr pos).le (inside _ hc), ?_, eq⟩
    have side := inside _ hd
    simp only at side
    rw [eq, vol_comb, vol_right, mul_zero, zero_add] at side
    exact nonneg_of_mul_nonneg_left side pos'

theorem closed_diff_open : closedFace g w S \ openFace g w S = ⋃ s ∈ S, arc (w s.1) (w s.2) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨inside, not⟩
    simp only [openFace, Set.mem_ofPred_eq, not_forall, not_lt] at not
    obtain ⟨s, hs, le⟩ := not
    exact ⟨s, hs, (face.arc_eq signed hs).ge ⟨inside, le_antisymm le (inside s hs)⟩⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨inside, zero⟩ := (face.arc_eq signed hs).le hx
    exact ⟨inside, fun h => (h s hs).ne' zero⟩

omit signed in
theorem closure_open (nonempty : (openFace g w S).Nonempty) :
    closure (openFace g w S) = closedFace g w S := by
  refine (closure_minimal openFace_subset isClosed_closedFace).antisymm fun x hx => ?_
  obtain ⟨p, hp⟩ := nonempty
  have pos {α : ℝ} (hα : 0 < α) (s) (hs : s ∈ S) : 0 < vol g w s.1 s.2 (x.val + α • p.val) := by
    have := vol_comb g w s.1 s.2 1 α x.val p.val
    rw [one_smul, one_mul] at this
    rw [this]
    exact add_pos_of_nonneg_of_pos (hx s hs) (mul_pos hα (hp s hs))
  obtain ⟨s, hs⟩ := face.nonempty
  have ne (α : ℝ) (hα : 0 < α) : x.val + α • p.val ≠ 0 := by
    intro zero
    have := pos hα s hs
    rw [zero, vol_zero] at this
    exact lt_irrefl _ this
  refine mem_closure_of_segment ne fun α hα t ht => ?_
  rw [vol_ray]
  exact mul_pos (inv_norm_pos (ne α hα)) (pos hα t ht)

omit face signed in
theorem interior_closed (nonempty : (openFace g w S).Nonempty) :
    interior (closedFace g w S) = openFace g w S := by
  refine Set.Subset.antisymm (fun x hx => ?_) (interior_maximal openFace_subset isOpen_openFace)
  by_contra not
  simp only [openFace, Set.mem_ofPred_eq, not_forall, not_lt] at not
  obtain ⟨s, hs, le⟩ := not
  obtain ⟨p, hp⟩ := nonempty
  have neg {α : ℝ} (hα : 0 < α) : vol g w s.1 s.2 (x.val + α • -p.val) < 0 := by
    have := vol_comb g w s.1 s.2 1 (-α) x.val p.val
    rw [one_smul, one_mul, neg_smul, ← smul_neg] at this
    rw [this]
    have := mul_pos hα (hp s hs)
    linarith only [this, le]
  have ne (α : ℝ) (hα : 0 < α) : x.val + α • -p.val ≠ 0 := by
    intro zero
    have := neg hα
    rw [zero, vol_zero] at this
    exact lt_irrefl _ this
  have out : x ∈ closure (closedFace g w S)ᶜ := by
    refine mem_closure_of_segment ne fun α hα inside => ?_
    have := inside s hs
    rw [vol_ray] at this
    exact absurd this (not_le.mpr (mul_neg_of_pos_of_neg (inv_norm_pos (ne α hα)) (neg hα)))
  rw [closure_compl] at out
  exact out hx

/-- The frontier of the closure of an open face is the union of the sides. -/
theorem frontier_eq (nonempty : (openFace g w S).Nonempty) :
    frontier (closure (openFace g w S)) = ⋃ s ∈ S, arc (w s.1) (w s.2) := by
  rw [face.closure_open nonempty, isClosed_closedFace.frontier_eq, interior_closed nonempty,
    face.closed_diff_open signed]

end Face

end

end Crystal.Volume
