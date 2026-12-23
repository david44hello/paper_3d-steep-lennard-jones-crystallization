-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Basic
import Mathlib

/-!
# A uniform bound for the simplex transfers

The polynomials in the denominators of the analytic Voronoi volume are concave in each squared
edge length, so on the box of admissible edges they are at least their smallest value at a
corner. All other terms of the transfers are bounded by volumes of fixed balls and by areas on
the unit sphere.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-! ### Denominators -/

/-- The square of `2 t₀`. -/
def side : ℝ := 63001 / 10000

theorem side_eq : (2 * t₀) ^ 2 = side := by
  unfold t₀ side
  norm_num

/-- A concave quadratic function is bounded below by its values at the ends of an interval. -/
theorem concave_low {g : ℝ → ℝ} {α u x m : ℝ} (hx : 4 ≤ x ∧ x ≤ u) (hα : 0 ≤ α)
    (quad : ∀ y, g y = -α * y ^ 2 + (g 1 - g 0 + α) * y + g 0) (h₁ : m ≤ g 4) (h₂ : m ≤ g u) :
    m ≤ g x := by
  rcases (hx.1.trans hx.2).eq_or_lt with eq | lt
  · rwa [le_antisymm (hx.2.trans eq.ge) hx.1]
  have key : (u - 4) * (g x - m) = (u - x) * (g 4 - m) + (x - 4) * (g u - m) +
      α * ((u - 4) * ((x - 4) * (u - x))) := by
    rw [quad x, quad 4, quad u]
    ring
  have a₁ := sub_nonneg.mpr hx.1
  have a₂ := sub_nonneg.mpr hx.2
  have a₃ := sub_pos.mpr lt
  have nonneg : 0 ≤ (u - 4) * (g x - m) := by
    rw [key]
    exact add_nonneg (add_nonneg (mul_nonneg a₂ (sub_nonneg.mpr h₁))
      (mul_nonneg a₁ (sub_nonneg.mpr h₂)))
      (mul_nonneg hα (mul_nonneg a₃.le (mul_nonneg a₁ a₂)))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg a₃)

/-- The value is an end of the interval from four to `u`. -/
def End (u y : ℝ) : Prop := y = 4 ∨ y = u

theorem End.nonneg {u y : ℝ} (hu : 0 ≤ u) (h : End u y) : 0 ≤ y := by
  rcases h with rfl | rfl
  · norm_num
  · exact hu

theorem side_nonneg : 0 ≤ side := by
  unfold side
  norm_num

theorem Delta_low {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (h₁ : 4 ≤ x₁ ∧ x₁ ≤ 8) (h₂ : 4 ≤ x₂ ∧ x₂ ≤ side)
    (h₃ : 4 ≤ x₃ ∧ x₃ ≤ side) (h₄ : 4 ≤ x₄ ∧ x₄ ≤ side) (h₅ : 4 ≤ x₅ ∧ x₅ ≤ side)
    (h₆ : 4 ≤ x₆ ∧ x₆ ≤ side) : 1 ≤ Delta x₁ x₂ x₃ x₄ x₅ x₆ := by
  have c₆ : ∀ y₁ y₂ y₃ y₄ y₅ y₆, End 8 y₁ → End side y₂ → End side y₃ → End side y₄ →
      End side y₅ → End side y₆ → 1 ≤ Delta y₁ y₂ y₃ y₄ y₅ y₆ := by
    rintro _ _ _ _ _ _ (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;>
      norm_num [Delta, side]
  have c₅ : ∀ y₁ y₂ y₃ y₄ y₅, End 8 y₁ → End side y₂ → End side y₃ → End side y₄ →
      End side y₅ → 1 ≤ Delta y₁ y₂ y₃ y₄ y₅ x₆ := fun y₁ y₂ y₃ y₄ y₅ e₁ e₂ e₃ e₄ e₅ =>
    concave_low (g := fun y => Delta y₁ y₂ y₃ y₄ y₅ y) (α := y₃) h₆ (e₃.nonneg side_nonneg)
      (fun y => by simp only [Delta]; ring) (c₆ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ (Or.inl rfl))
      (c₆ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ (Or.inr rfl))
  have c₄ : ∀ y₁ y₂ y₃ y₄, End 8 y₁ → End side y₂ → End side y₃ → End side y₄ →
      1 ≤ Delta y₁ y₂ y₃ y₄ x₅ x₆ := fun y₁ y₂ y₃ y₄ e₁ e₂ e₃ e₄ =>
    concave_low (g := fun y => Delta y₁ y₂ y₃ y₄ y x₆) (α := y₂) h₅ (e₂.nonneg side_nonneg)
      (fun y => by simp only [Delta]; ring) (c₅ _ _ _ _ _ e₁ e₂ e₃ e₄ (Or.inl rfl))
      (c₅ _ _ _ _ _ e₁ e₂ e₃ e₄ (Or.inr rfl))
  have c₃ : ∀ y₁ y₂ y₃, End 8 y₁ → End side y₂ → End side y₃ →
      1 ≤ Delta y₁ y₂ y₃ x₄ x₅ x₆ := fun y₁ y₂ y₃ e₁ e₂ e₃ =>
    concave_low (g := fun y => Delta y₁ y₂ y₃ y x₅ x₆) (α := y₁) h₄ (e₁.nonneg (by norm_num))
      (fun y => by simp only [Delta]; ring) (c₄ _ _ _ _ e₁ e₂ e₃ (Or.inl rfl))
      (c₄ _ _ _ _ e₁ e₂ e₃ (Or.inr rfl))
  have c₂ : ∀ y₁ y₂, End 8 y₁ → End side y₂ → 1 ≤ Delta y₁ y₂ x₃ x₄ x₅ x₆ :=
    fun y₁ y₂ e₁ e₂ =>
    concave_low (g := fun y => Delta y₁ y₂ y x₄ x₅ x₆) (α := x₆) h₃ (by linarith only [h₆.1])
      (fun y => by simp only [Delta]; ring) (c₃ _ _ _ e₁ e₂ (Or.inl rfl))
      (c₃ _ _ _ e₁ e₂ (Or.inr rfl))
  have c₁ : ∀ y₁, End 8 y₁ → 1 ≤ Delta y₁ x₂ x₃ x₄ x₅ x₆ := fun y₁ e₁ =>
    concave_low (g := fun y => Delta y₁ y x₃ x₄ x₅ x₆) (α := x₅) h₂ (by linarith only [h₅.1])
      (fun y => by simp only [Delta]; ring) (c₂ _ _ e₁ (Or.inl rfl)) (c₂ _ _ e₁ (Or.inr rfl))
  exact concave_low (g := fun y => Delta y x₂ x₃ x₄ x₅ x₆) (α := x₄) h₁ (by linarith only [h₄.1])
    (fun y => by simp only [Delta]; ring) (c₁ _ (Or.inl rfl)) (c₁ _ (Or.inr rfl))

theorem heron_low {x y z : ℝ} (hx : 4 ≤ x ∧ x ≤ 8) (hy : 4 ≤ y ∧ y ≤ side)
    (hz : 4 ≤ z ∧ z ≤ side) : 1 ≤ heron x y z := by
  have c₃ : ∀ a b c, End 8 a → End side b → End side c → 1 ≤ heron a b c := by
    rintro _ _ _ (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num [heron, side]
  have c₂ : ∀ a b, End 8 a → End side b → 1 ≤ heron a b z := fun a b ea eb =>
    concave_low (g := fun c => heron a b c) (α := 1) hz zero_le_one
      (fun c => by simp only [heron]; ring) (c₃ _ _ _ ea eb (Or.inl rfl))
      (c₃ _ _ _ ea eb (Or.inr rfl))
  have c₁ : ∀ a, End 8 a → 1 ≤ heron a y z := fun a ea =>
    concave_low (g := fun b => heron a b z) (α := 1) hy zero_le_one
      (fun b => by simp only [heron]; ring) (c₂ _ _ ea (Or.inl rfl)) (c₂ _ _ ea (Or.inr rfl))
  exact concave_low (g := fun a => heron a y z) (α := 1) hx zero_le_one
    (fun a => by simp only [heron]; ring) (c₁ _ (Or.inl rfl)) (c₁ _ (Or.inr rfl))

/-! ### Edges of the simplices -/

/-- Four points with squared distances between 4 and 8, all but one at most `(2 t₀)²`. -/
structure Slim (S : Finset Point) (a b : Point) : Prop where
  card : S.card = 4
  left : a ∈ S
  right : b ∈ S
  ne : a ≠ b
  range : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 4 ≤ dist v w ^ 2 ∧ dist v w ^ 2 ≤ 8
  short : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ({v, w} : Finset Point) ≠ {a, b} → dist v w ^ 2 ≤ side

theorem exists_slim {M : Set Point} (pack : Packing M) {S : Finset Point} (h : QSystem M S) :
    ∃ a b, Slim S a b := by
  obtain ⟨sub, card, edge⟩ := QSystem.basic h
  have range : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 4 ≤ dist v w ^ 2 ∧ dist v w ^ 2 ≤ 8 := by
    intro v hv w hw ne
    have low : 2 ≤ dist v w := not_lt.mp fun lt => ne (pack v (sub hv) w (sub hw) lt)
    refine ⟨by nlinarith only [low], ?_⟩
    have := pow_le_pow_left₀ dist_nonneg (edge v hv w hw) 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have square {v w : Point} (d : dist v w ≤ 2 * t₀) : dist v w ^ 2 ≤ side := by
    rw [← side_eq]
    exact pow_le_pow_left₀ dist_nonneg d 2
  have quarter {a b : Point} (q : QuarterAlong M a b S) : ∃ a b, Slim S a b := by
    obtain ⟨-, -, ha, hb, long, short⟩ := q
    refine ⟨a, b, card, ha, hb, ?_, range, fun v hv w hw _ ne => square (short v hv w hw ne)⟩
    rintro rfl
    have := long.1
    rw [dist_self] at this
    unfold t₀ at this
    norm_num at this
  cases h with
  | tetrahedron _ card h =>
    obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (by rw [card]; norm_num : 1 < S.card)
    exact ⟨a, b, card, ha, hb, ne, range, fun v hv w hw _ _ => square (h.2 v hv w hw)⟩
  | free a b _ h _ => exact quarter h
  | many a b _ h _ _ => exact quarter h
  | octahedron a b O F h _ _ mem => exact quarter (h.2.2.1 S mem)
  | three v₁ v₂ v₃ v₄ v₅ _ h => exact quarter h

theorem pair_ne {a b u v w : Point} (hu : u ∈ ({v, w} : Finset Point)) (ha : u ≠ a)
    (hb : u ≠ b) : ({v, w} : Finset Point) ≠ {a, b} := by
  intro eq
  rw [eq, Finset.mem_insert, Finset.mem_singleton] at hu
  exact hu.elim ha hb

section
variable {S : Finset Point} {a b : Point} (h : Slim S a b)
include h

theorem Slim.first {c d : Point} (hc : c ∈ S) (hd : d ∈ S) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    1 ≤ Delta (dist a b ^ 2) (dist a c ^ 2) (dist a d ^ 2) (dist c d ^ 2) (dist b d ^ 2)
      (dist b c ^ 2) := by
  have edge {u v : Point} (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (off : ({u, v} : Finset Point) ≠ {a, b}) : 4 ≤ dist u v ^ 2 ∧ dist u v ^ 2 ≤ side :=
    ⟨(h.range u hu v hv ne).1, h.short u hu v hv ne off⟩
  exact Delta_low (h.range a h.left b h.right h.ne)
    (edge h.left hc ac (pair_ne (u := c) (by simp) ac.symm bc.symm))
    (edge h.left hd ad (pair_ne (u := d) (by simp) ad.symm bd.symm))
    (edge hc hd cd (pair_ne (u := c) (by simp) ac.symm bc.symm))
    (edge h.right hd bd (pair_ne (u := d) (by simp) ad.symm bd.symm))
    (edge h.right hc bc (pair_ne (u := c) (by simp) ac.symm bc.symm))

theorem Slim.Delta_low {v p q r : Point} (hv : v ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (vp : v ≠ p) (vq : v ≠ q) (vr : v ≠ r) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    1 ≤ Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2) (dist p r ^ 2)
      (dist p q ^ 2) := by
  have all : S = {v, p, q, r} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [h.card, Finset.card_insert_of_notMem (by simp [vp, vq, vr]),
        Finset.card_insert_of_notMem (by simp [pq, pr]), Finset.card_pair qr]
  have ha := h.left
  have hb := h.right
  have ne := h.ne
  rw [all] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have goal {t : ℝ} (ht : 1 ≤ t) (eq : t = Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2)
      (dist q r ^ 2) (dist p r ^ 2) (dist p q ^ 2)) : 1 ≤ Delta (dist v p ^ 2) (dist v q ^ 2)
      (dist v r ^ 2) (dist q r ^ 2) (dist p r ^ 2) (dist p q ^ 2) := eq ▸ ht
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact absurd rfl ne
  · exact h.first hq hr vq vr pq pr qr
  · refine goal (h.first hp hr vp vr pq.symm qr pr) ?_
    simp only [Delta, dist_comm b p]
    ring
  · refine goal (h.first hp hq vp vq pr.symm qr.symm pq) ?_
    simp only [Delta, dist_comm b p, dist_comm b q]
    ring
  · refine goal (h.first hq hr pq pr vq vr qr) ?_
    simp only [Delta, dist_comm a b]
    ring
  · exact absurd rfl ne
  · refine goal (h.first hv hr vp.symm pr vq.symm qr vr) ?_
    simp only [Delta, dist_comm a v, dist_comm b v]
    ring
  · refine goal (h.first hv hq vp.symm pq vr.symm qr.symm vq) ?_
    simp only [Delta, dist_comm a v, dist_comm b v, dist_comm b q]
    ring
  · refine goal (h.first hp hr pq.symm qr vp vr pr) ?_
    simp only [Delta, dist_comm a b, dist_comm a p]
    ring
  · refine goal (h.first hv hr vq.symm qr vp.symm pr vr) ?_
    simp only [Delta, dist_comm a v, dist_comm b v, dist_comm a b]
    ring
  · exact absurd rfl ne
  · refine goal (h.first hv hp vq.symm pq.symm vr.symm pr.symm vp) ?_
    simp only [Delta, dist_comm a v, dist_comm b v, dist_comm a p, dist_comm b p]
    ring
  · refine goal (h.first hp hq pr.symm qr.symm vp vq pq) ?_
    simp only [Delta, dist_comm a b, dist_comm a p, dist_comm a q]
    ring
  · refine goal (h.first hv hq vr.symm qr.symm vp.symm pq vq) ?_
    simp only [Delta, dist_comm a v, dist_comm b v, dist_comm a b, dist_comm a q]
    ring
  · refine goal (h.first hv hp vr.symm pr.symm vq.symm pq.symm vp) ?_
    simp only [Delta, dist_comm a v, dist_comm b v, dist_comm a b, dist_comm a p, dist_comm b p]
    ring
  · exact absurd rfl ne

theorem Slim.heron_low {v p q : Point} (hv : v ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (vp : v ≠ p) (vq : v ≠ q) (pq : p ≠ q) :
    1 ≤ heron (dist v p ^ 2) (dist v q ^ 2) (dist p q ^ 2) := by
  have b₁ := h.range v hv p hp vp
  have b₂ := h.range v hv q hq vq
  have b₃ := h.range p hp q hq pq
  by_cases e₁ : ({v, p} : Finset Point) = {a, b}
  · have s₂ := h.short v hv q hq vq (e₁ ▸ pair_ne (u := q) (by simp) vq.symm pq.symm)
    have s₃ := h.short p hp q hq pq (e₁ ▸ pair_ne (u := q) (by simp) vq.symm pq.symm)
    exact Volume.heron_low b₁ ⟨b₂.1, s₂⟩ ⟨b₃.1, s₃⟩
  have s₁ := h.short v hv p hp vp e₁
  by_cases e₂ : ({v, q} : Finset Point) = {a, b}
  · have s₃ := h.short p hp q hq pq (e₂ ▸ pair_ne (u := p) (by simp) vp.symm pq)
    have := Volume.heron_low b₂ ⟨b₁.1, s₁⟩ ⟨b₃.1, s₃⟩
    refine this.trans_eq ?_
    simp only [heron]
    ring
  · have s₂ := h.short v hv q hq vq e₂
    have := Volume.heron_low b₃ ⟨b₁.1, s₁⟩ ⟨b₂.1, s₂⟩
    refine this.trans_eq ?_
    simp only [heron]
    ring

end

/-! ### The terms of the score -/

theorem abs_sum_le {s : Finset Point} {f : Point → ℝ} {B : ℝ} {n : ℕ} (card : s.card = n)
    (bound : ∀ x ∈ s, |f x| ≤ B) : |∑ x ∈ s, f x| ≤ n * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun x => |f x|) B bound
  rwa [card, nsmul_eq_mul] at this

theorem orderings_bound {S : Finset Point} (card : S.card = 4) {v : Point} (hv : v ∈ S)
    {g : Point → Point → Point → ℝ} {B : ℝ}
    (bound : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, v ≠ p → v ≠ q → v ≠ r → p ≠ q → p ≠ r → q ≠ r →
      |g p q r| ≤ B) : |orderings S v g| ≤ 6 * B := by
  have c₁ : (S.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, card]
  have := abs_sum_le (B := 2 * B) c₁ (f := fun p => ∑ q ∈ (S.erase v).erase p,
      ∑ r ∈ ((S.erase v).erase p).erase q, g p q r) fun p hp => by
    have c₂ : ((S.erase v).erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, c₁]
    refine abs_sum_le c₂ fun q hq => ?_
    have c₃ : (((S.erase v).erase p).erase q).card = 1 := by rw [Finset.card_erase_of_mem hq, c₂]
    have := abs_sum_le (B := B) c₃ (f := fun r => g p q r) fun r hr => by
      simp only [Finset.mem_erase] at hp hq hr
      exact bound p hp.2 q hq.2.2 r hr.2.2.2 (Ne.symm hp.1) (Ne.symm hq.2.1) (Ne.symm hr.2.2.1)
        (Ne.symm hq.1) (Ne.symm hr.2.1) (Ne.symm hr.1)
    rwa [Nat.cast_one, one_mul] at this
  refine this.trans_eq ?_
  push_cast
  ring

theorem chi_bound {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (h₁ : 4 ≤ x₁ ∧ x₁ ≤ 8) (h₂ : 4 ≤ x₂ ∧ x₂ ≤ 8)
    (h₃ : 4 ≤ x₃ ∧ x₃ ≤ 8) (h₄ : 4 ≤ x₄ ∧ x₄ ≤ 8) (h₅ : 4 ≤ x₅ ∧ x₅ ≤ 8)
    (h₆ : 4 ≤ x₆ ∧ x₆ ≤ 8) : |chi x₁ x₂ x₃ x₄ x₅ x₆| ≤ 5632 := by
  have cube {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 8) :
      0 ≤ a * b * c ∧ a * b * c ≤ 512 := by
    have a0 : 0 ≤ a := by linarith only [ha.1]
    have b0 : 0 ≤ b := by linarith only [hb.1]
    have c0 : 0 ≤ c := by linarith only [hc.1]
    refine ⟨by positivity, ?_⟩
    calc a * b * c ≤ 8 * 8 * 8 :=
          mul_le_mul (mul_le_mul ha.2 hb.2 b0 (by norm_num)) hc.2 c0 (by norm_num)
      _ = 512 := by norm_num
  have m₁ := cube h₁ h₄ h₅
  have m₂ := cube h₁ h₆ h₄
  have m₃ := cube h₂ h₆ h₅
  have m₄ := cube h₂ h₄ h₅
  have m₅ := cube h₅ h₃ h₆
  have m₆ := cube h₃ h₄ h₆
  have m₇ := cube h₅ h₆ h₄
  have m₈ := cube h₁ h₄ h₄
  have m₉ := cube h₂ h₅ h₅
  have m₀ := cube h₃ h₆ h₆
  unfold chi
  rw [abs_le]
  constructor
  · linarith only [m₁.1, m₂.1, m₃.1, m₄.1, m₅.1, m₆.1, m₇.2, m₈.2, m₉.2, m₀.2]
  · linarith only [m₁.2, m₂.2, m₃.2, m₄.2, m₅.2, m₆.2, m₇.1, m₈.1, m₉.1, m₀.1]

theorem Slim.rogers_bound {S : Finset Point} {a b : Point} (h : Slim S a b) {v p q r : Point}
    (hv : v ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (vp : v ≠ p) (vq : v ≠ q) (vr : v ≠ r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : |rogers v p q r| ≤ 720896 := by
  have b₁ := h.range v hv p hp vp
  have b₂ := h.range v hv q hq vq
  have b₃ := h.range v hv r hr vr
  have b₄ := h.range q hq r hr qr
  have b₅ := h.range p hp r hr pr
  have b₆ := h.range p hp q hq pq
  have low := h.Delta_low hv hp hq hr vp vq vr pq pr qr
  have low' := h.heron_low hv hp hq vp vq pq
  have root := Real.one_le_sqrt.mpr low
  have den : 1 ≤ 48 * heron (dist v p ^ 2) (dist v q ^ 2) (dist p q ^ 2) *
      Real.sqrt (Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2)
        (dist p r ^ 2) (dist p q ^ 2)) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [low']) root
  unfold rogers
  rw [abs_div, abs_of_pos (one_pos.trans_le den)]
  refine (div_le_self (abs_nonneg _) den).trans ?_
  rw [abs_mul, abs_mul]
  have f₁ : |dist v p ^ 2| ≤ 8 := by rw [abs_of_nonneg (by positivity)]; exact b₁.2
  have f₂ : |dist v q ^ 2 + dist p q ^ 2 - dist v p ^ 2| ≤ 16 := by
    rw [abs_le]
    constructor
    · linarith only [b₁.2, b₂.1, b₆.1]
    · linarith only [b₁.1, b₂.2, b₆.2]
  have f₃ := chi_bound b₄ b₅ b₃ b₁ b₂ b₆
  calc _ ≤ (8:ℝ) * 16 * 5632 :=
        mul_le_mul (mul_le_mul f₁ f₂ (abs_nonneg _) (by norm_num)) f₃ (abs_nonneg _) (by norm_num)
    _ = 720896 := by norm_num

/-- The area of the unit sphere. -/
def area : ℝ := (volume : Measure Point).toSphere.real Set.univ

theorem sol_bound (X : Set Point) (v : Point) : 0 ≤ sol X v ∧ sol X v ≤ area :=
  ⟨ENNReal.toReal_nonneg, measureReal_mono (Set.subset_univ _)⟩

theorem ball_volume (v : Point) (r : ℝ) :
    volume.real (Metric.closedBall v r) = volume.real (Metric.closedBall (0 : Point) r) := by
  rw [measureReal_def, Measure.addHaar_closedBall_center, ← measureReal_def]

theorem quoin_bound (a b : ℝ) {c : ℝ} (hc : 0 < c) : |quoin a b c| ≤ 3 * c ^ 3 := by
  unfold quoin
  split_ifs with h
  · obtain ⟨ha, hab, hbc⟩ := h
    have hu : 0 < b ^ 2 - a ^ 2 := by nlinarith only [ha, hab]
    have hw : 0 < c ^ 2 - b ^ 2 := by nlinarith only [ha, hab, hbc]
    have hs := Real.sq_sqrt (div_pos hw hu).le
    rw [eq_div_iff hu.ne'] at hs
    generalize Real.sqrt ((c ^ 2 - b ^ 2) / (b ^ 2 - a ^ 2)) = s at *
    have angle (x : ℝ) : |Real.arctan x| ≤ 2 := by
      have p4 := Real.pi_le_four
      rw [abs_le]
      constructor
      · linarith only [Real.neg_pi_div_two_lt_arctan x, p4]
      · linarith only [Real.arctan_lt_pi_div_two x, p4]
    have t₁ : |(a + 2 * c) * (c - a) ^ 2 * Real.arctan s| ≤ 3 * c * c ^ 2 * 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul (mul_le_mul (by linarith only [hab, hbc]) ?_ (by positivity)
        (by positivity)) (angle s) (abs_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (by linarith only [hab, hbc]) (by linarith only [ha]) 2
    have t₂ : |a * (b ^ 2 - a ^ 2) * s| ≤ c * c ^ 2 := by
      rw [mul_assoc, abs_mul, abs_of_pos ha]
      refine mul_le_mul (by linarith only [hab, hbc]) ?_ (abs_nonneg _) hc.le
      rw [abs_le]
      constructor <;> nlinarith only [hs, hu, hw, mul_nonneg hu.le (sq_nonneg (s - 1)),
        mul_nonneg hu.le (sq_nonneg (s + 1)), sq_nonneg a, sq_nonneg c]
    have t₃ : |4 * c ^ 3 * Real.arctan (s * (b - a) / (b + c))| ≤ 4 * c ^ 3 * 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (angle _) (by positivity)
    have c3 : 0 ≤ c ^ 3 := by positivity
    rw [abs_le] at t₁ t₂ t₃ ⊢
    constructor
    · linarith only [t₁.1, t₂.1, t₃.2, c3]
    · linarith only [t₁.2, t₂.2, t₃.1, c3]
  · rw [abs_zero]
    positivity

/-- All local scores of a simplex are bounded by one constant. -/
theorem local_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ S a b, Slim S a b → ∀ v ∈ S,
    |sVor S v| ≤ B ∧ |sVor₀ S v| ≤ B := by
  have ht : (0:ℝ) < t₀ := by
    unfold t₀
    norm_num
  let V : ℝ := volume.real (Metric.closedBall (0 : Point) t₀)
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ area := measureReal_nonneg
  have hd := δoct_pos
  let T : ℝ := t₀ ^ 3 * area / 3 + 6 * V / 2 + 6 * (3 * t₀ ^ 3)
  refine ⟨4 * (δoct * (6 * 720896 + T) + area / 3), by positivity, fun S a b h v hv => ?_⟩
  have solid := sol_bound (convexHull ℝ (S : Set Point)) v
  have score {x : ℝ} (hx : |x| ≤ 6 * 720896 + T) :
      |4 * (-δoct * x + sol (convexHull ℝ (S : Set Point)) v / 3)| ≤
        4 * (δoct * (6 * 720896 + T) + area / 3) := by
    have := mul_le_mul_of_nonneg_left hx hd.le
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_le] at this
    rw [abs_le]
    constructor
    · linarith only [this.2, solid.1, hA]
    · linarith only [this.1, solid.2]
  have T0 : 0 ≤ T := by positivity
  constructor
  · refine score ?_
    have : |volAnalytic S v| ≤ 6 * 720896 :=
      orderings_bound h.card hv fun p hp q hq r hr => h.rogers_bound hv hp hq hr
    linarith only [this, T0]
  · refine score ?_
    have cap_le (p : Point) : 0 ≤ cap v p t₀ ∧ cap v p t₀ ≤ V := by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      refine le_of_le_of_eq ?_ (ball_volume v t₀)
      exact measureReal_mono (fun x hx => hx.1) measure_closedBall_lt_top.ne
    have o₁ : |orderings S v fun p q r => dih v p q r / (2 * Real.pi) * cap v p t₀| ≤ 6 * V := by
      refine orderings_bound h.card hv fun p _ q _ r _ _ _ _ _ _ _ => ?_
      have low : 0 ≤ dih v p q r := InnerProductGeometry.angle_nonneg _ _
      have high : dih v p q r ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
      have pos := Real.pi_pos
      have quot : dih v p q r / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [high, pos]
      rw [abs_of_nonneg (mul_nonneg (by positivity) (cap_le p).1)]
      calc _ ≤ 1 * V := mul_le_mul quot (cap_le p).2 (cap_le p).1 zero_le_one
        _ = V := one_mul V
    have o₂ : |orderings S v fun p q _ => quoin (dist v p / 2) (circum {v, p, q}) t₀| ≤
        6 * (3 * t₀ ^ 3) :=
      orderings_bound h.card hv fun p _ q _ r _ _ _ _ _ _ _ => quoin_bound _ _ ht
    have t3 : 0 ≤ t₀ ^ 3 := by positivity
    have first := mul_le_mul_of_nonneg_left solid.2 t3
    have first' := mul_nonneg t3 solid.1
    unfold volTruncated
    rw [abs_le] at o₁ o₂ ⊢
    simp only [T]
    constructor
    · linarith only [o₁.2, o₂.1, first', mul_nonneg t3 hA]
    · linarith only [o₁.1, o₂.2, first]

/-- The transfers of all simplices of all packings are bounded by one constant. -/
theorem transfer_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, Packing M → ∀ S, QSystem M S → ∀ i ∈ S,
    |(index M).transfer id S i| ≤ B := by
  obtain ⟨B, hB, bound⟩ := local_bounded
  let V : ℝ := volume.real (Metric.closedBall (0 : Point) (Real.sqrt 8))
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ area := measureReal_nonneg
  have hd := δoct_pos
  refine ⟨V + area / (3 * δoct) + 2 * B / (4 * δoct), by positivity, fun M pack S hS i hi => ?_⟩
  obtain ⟨a, b, slim⟩ := exists_slim pack hS
  have opp : (index M).opposite S i ∈ S := by
    unfold Index.opposite
    split_ifs with h
    · exact h.choose_spec.1
    · exact hi
  have comp : |compression S| ≤ B := by
    have := abs_sum_le slim.card (f := fun v => sVor S v) fun v hv => (bound S a b slim v hv).1
    unfold compression
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_iff₀ (by norm_num)]
    refine this.trans_eq ?_
    push_cast
    ring
  have score : |(index M).simplexScore id S i| ≤ 2 * B := by
    have e₁ := abs_le.mp (bound S a b slim i hi).1
    have e₂ := abs_le.mp (bound S a b slim i hi).2
    have e₃ := abs_le.mp (bound S a b slim _ opp).1
    have e₄ := abs_le.mp (bound S a b slim _ opp).2
    have e₅ := abs_le.mp comp
    unfold Index.simplexScore
    simp only [Finset.image_id, id]
    rw [abs_le]
    split_ifs <;> constructor <;>
      linarith only [e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, e₄.1, e₄.2, e₅.1, e₅.2, hB]
  have cell : 0 ≤ (volume (Index.simplexCell id S i)).toReal ∧
      (volume (Index.simplexCell id S i)).toReal ≤ V := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    refine le_of_le_of_eq ?_ (ball_volume i (Real.sqrt 8))
    refine measureReal_mono (fun x hx => ?_) measure_closedBall_lt_top.ne
    refine convexHull_min ?_ (convex_closedBall i (Real.sqrt 8)) hx.1
    rintro _ ⟨w, hw, rfl⟩
    exact (QSystem.basic hS).2.2 w hw i hi
  have solid := sol_bound (convexHull ℝ (id '' (S : Set Point))) i
  have s₁ : 0 ≤ sol (convexHull ℝ (id '' (S : Set Point))) (id i) / (3 * δoct) :=
    div_nonneg solid.1 (by positivity)
  have s₂ : sol (convexHull ℝ (id '' (S : Set Point))) (id i) / (3 * δoct) ≤
      area / (3 * δoct) := div_le_div_of_nonneg_right solid.2 (by positivity)
  have s₃ : |(index M).simplexScore id S i / (4 * δoct)| ≤ 2 * B / (4 * δoct) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * δoct)]
    exact div_le_div_of_nonneg_right score (by positivity)
  have s₄ : 0 ≤ area / (3 * δoct) := by positivity
  unfold Index.transfer
  rw [abs_le] at s₃ ⊢
  constructor
  · linarith only [cell.2, s₁, s₃.2, s₄]
  · linarith only [cell.1, s₂, s₃.1, hV]

end Crystal.Volume
