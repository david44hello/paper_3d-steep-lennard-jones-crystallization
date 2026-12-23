-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Basic
public import Crystal.Volume.SolidAngle
import Mathlib

/-!
# Metric functions of the six edge lengths

The four analytic Voronoi volumes of a simplex add up to its volume, so the compression is an
explicit function of the six edge lengths.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical

/-! ### Functions of the edge lengths -/

/-- The polynomial Δ as a function of the edge lengths. -/
def gram (y : Fin 6 → ℝ) : ℝ :=
  Delta (y 0 ^ 2) (y 1 ^ 2) (y 2 ^ 2) (y 3 ^ 2) (y 4 ^ 2) (y 5 ^ 2)

/-- The polynomial a of Sphere packings I, (8.4.1). -/
def corner (y : Fin 6 → ℝ) : ℝ :=
  y 0 * y 1 * y 2 + y 0 * (y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) / 2 +
    y 1 * (y 0 ^ 2 + y 2 ^ 2 - y 4 ^ 2) / 2 + y 2 * (y 0 ^ 2 + y 1 ^ 2 - y 5 ^ 2) / 2

/-- The solid angle at the first vertex as a function of the edge lengths. -/
def angle (y : Fin 6 → ℝ) : ℝ :=
  2 * (Real.pi / 2 - Real.arctan (2 * corner y / Real.sqrt (gram y)))

/-- The edge lengths seen from the first vertex. -/
def edges (v p q r : Point) : Fin 6 → ℝ :=
  ![dist v p, dist v q, dist v r, dist q r, dist p r, dist p q]

/-- The edge lengths after an exchange of the first two vertices, and so on. -/
def turn₁ (y : Fin 6 → ℝ) : Fin 6 → ℝ := ![y 0, y 5, y 4, y 3, y 2, y 1]
def turn₂ (y : Fin 6 → ℝ) : Fin 6 → ℝ := ![y 1, y 5, y 3, y 4, y 2, y 0]
def turn₃ (y : Fin 6 → ℝ) : Fin 6 → ℝ := ![y 2, y 4, y 3, y 5, y 1, y 0]

/-- The compression as a function of the edge lengths. -/
def press (y : Fin 6 → ℝ) : ℝ :=
  -δoct * (Real.sqrt (gram y) / 12) +
    (angle y + angle (turn₁ y) + angle (turn₂ y) + angle (turn₃ y)) / 3

/-- The regular tetrahedron of edge two. -/
def two : Fin 6 → ℝ := fun _ => 2

theorem edges_turn₁ (v p q r : Point) : edges p v q r = turn₁ (edges v p q r) := by
  ext k; fin_cases k <;> simp [edges, turn₁, dist_comm]

theorem edges_turn₂ (v p q r : Point) : edges q v p r = turn₂ (edges v p q r) := by
  ext k; fin_cases k <;> simp [edges, turn₂, dist_comm]

theorem edges_turn₃ (v p q r : Point) : edges r v p q = turn₃ (edges v p q r) := by
  ext k; fin_cases k <;> simp [edges, turn₃, dist_comm]

theorem gram_turn₁ (y : Fin 6 → ℝ) : gram (turn₁ y) = gram y := by
  simp [gram, turn₁, Delta]; ring

theorem gram_turn₂ (y : Fin 6 → ℝ) : gram (turn₂ y) = gram y := by
  simp [gram, turn₂, Delta]; ring

theorem gram_turn₃ (y : Fin 6 → ℝ) : gram (turn₃ y) = gram y := by
  simp [gram, turn₃, Delta]; ring

/-! ### The analytic volumes add up to the volume -/

theorem orderings_eq {v p q r : Point} (vp : v ≠ p) (vq : v ≠ q) (vr : v ≠ r) (pq : p ≠ q)
    (pr : p ≠ r) (qr : q ≠ r) (g : Point → Point → Point → ℝ) :
    orderings {v, p, q, r} v g =
      g p q r + g p r q + g q p r + g q r p + g r p q + g r q p := by
  have e : ({v, p, q, r} : Finset Point).erase v = {p, q, r} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have ep : ({p, q, r} : Finset Point).erase p = {q, r} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have eq : ({p, q, r} : Finset Point).erase q = {p, r} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have er : ({p, q, r} : Finset Point).erase r = {p, q} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have pair {a b : Point} (h : a ≠ b) : ({a, b} : Finset Point).erase a = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have pair' {a b : Point} (h : a ≠ b) : ({a, b} : Finset Point).erase b = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  unfold orderings
  rw [e, Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]),
    Finset.sum_singleton, ep, eq, er, Finset.sum_pair qr, Finset.sum_pair pr, Finset.sum_pair pq,
    pair qr, pair' qr, pair pr, pair' pr, pair pq, pair' pq]
  simp only [Finset.sum_singleton]
  ring

/-- The contribution of one face to the sum of the signed volumes. -/
theorem face_sum {a b c x s : ℝ} (h : heron a b c ≠ 0) :
    2 * (a * (b + c - a) * x / (48 * heron a b c * s) + b * (a + c - b) * x / (48 * heron a b c * s)
      + c * (a + b - c) * x / (48 * heron a b c * s)) = x / (24 * s) := by
  by_cases hs : s = 0
  · simp [hs]
  · field_simp
    unfold heron
    ring

/-- The signed volume of a Rogers simplex as a function of the squared edge lengths. -/
def piece (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) : ℝ :=
  x₁ * (x₂ + x₆ - x₁) * chi x₄ x₅ x₃ x₁ x₂ x₆ /
    (48 * heron x₁ x₂ x₆ * Real.sqrt (Delta x₁ x₂ x₃ x₄ x₅ x₆))

theorem piece_face {x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (h : heron x₁ x₂ x₆ ≠ 0) :
    piece x₁ x₂ x₃ x₄ x₅ x₆ + piece x₂ x₁ x₃ x₅ x₄ x₆ + piece x₁ x₆ x₅ x₄ x₃ x₂ +
      piece x₆ x₁ x₅ x₃ x₄ x₂ + piece x₂ x₆ x₄ x₅ x₃ x₁ + piece x₆ x₂ x₄ x₃ x₅ x₁ =
        chi x₄ x₅ x₃ x₁ x₂ x₆ / (24 * Real.sqrt (Delta x₁ x₂ x₃ x₄ x₅ x₆)) := by
  rw [← face_sum h]
  unfold piece
  rw [show Delta x₂ x₁ x₃ x₅ x₄ x₆ = Delta x₁ x₂ x₃ x₄ x₅ x₆ by unfold Delta; ring,
    show Delta x₁ x₆ x₅ x₄ x₃ x₂ = Delta x₁ x₂ x₃ x₄ x₅ x₆ by unfold Delta; ring,
    show Delta x₆ x₁ x₅ x₃ x₄ x₂ = Delta x₁ x₂ x₃ x₄ x₅ x₆ by unfold Delta; ring,
    show Delta x₂ x₆ x₄ x₅ x₃ x₁ = Delta x₁ x₂ x₃ x₄ x₅ x₆ by unfold Delta; ring,
    show Delta x₆ x₂ x₄ x₃ x₅ x₁ = Delta x₁ x₂ x₃ x₄ x₅ x₆ by unfold Delta; ring,
    show heron x₂ x₁ x₆ = heron x₁ x₂ x₆ by unfold heron; ring,
    show heron x₁ x₆ x₂ = heron x₁ x₂ x₆ by unfold heron; ring,
    show heron x₆ x₁ x₂ = heron x₁ x₂ x₆ by unfold heron; ring,
    show heron x₂ x₆ x₁ = heron x₁ x₂ x₆ by unfold heron; ring,
    show heron x₆ x₂ x₁ = heron x₁ x₂ x₆ by unfold heron; ring,
    show chi x₅ x₄ x₃ x₂ x₁ x₆ = chi x₄ x₅ x₃ x₁ x₂ x₆ by unfold chi; ring,
    show chi x₄ x₃ x₅ x₁ x₆ x₂ = chi x₄ x₅ x₃ x₁ x₂ x₆ by unfold chi; ring,
    show chi x₃ x₄ x₅ x₆ x₁ x₂ = chi x₄ x₅ x₃ x₁ x₂ x₆ by unfold chi; ring,
    show chi x₅ x₃ x₄ x₂ x₆ x₁ = chi x₄ x₅ x₃ x₁ x₂ x₆ by unfold chi; ring,
    show chi x₃ x₅ x₄ x₆ x₂ x₁ = chi x₄ x₅ x₃ x₁ x₂ x₆ by unfold chi; ring]
  ring

/-- The six Rogers simplices over one face. -/
theorem rogers_face {v p q r : Point}
    (h : heron (dist v p ^ 2) (dist v q ^ 2) (dist p q ^ 2) ≠ 0) :
    rogers v p q r + rogers v q p r + rogers p v q r + rogers p q v r + rogers q v p r +
      rogers q p v r =
        chi (dist q r ^ 2) (dist p r ^ 2) (dist v r ^ 2) (dist v p ^ 2) (dist v q ^ 2)
          (dist p q ^ 2) / (24 * Real.sqrt (gram (edges v p q r))) := by
  have := piece_face (x₃ := dist v r ^ 2) (x₄ := dist q r ^ 2) (x₅ := dist p r ^ 2) h
  refine Eq.trans ?_ this
  unfold rogers piece
  simp only [dist_comm p v, dist_comm q v, dist_comm q p]

/-- The volume and the areas of the faces do not vanish. -/
def proper (y : Fin 6 → ℝ) : Prop :=
  0 < gram y ∧ heron (y 0 ^ 2) (y 1 ^ 2) (y 5 ^ 2) ≠ 0 ∧ heron (y 0 ^ 2) (y 2 ^ 2) (y 4 ^ 2) ≠ 0 ∧
    heron (y 1 ^ 2) (y 2 ^ 2) (y 3 ^ 2) ≠ 0 ∧ heron (y 5 ^ 2) (y 4 ^ 2) (y 3 ^ 2) ≠ 0

theorem card_four {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) :
    v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have key (a b c : Point) (e : ({v, p, q, r} : Finset Point) = {a, b, c}) : False := by
    have := Finset.card_le_three (a := a) (b := b) (c := c)
    rw [← e] at this
    omega
  exact ⟨fun e => key v q r (by grind), fun e => key v p r (by grind),
    fun e => key v p q (by grind), fun e => key v p r (by grind),
    fun e => key v p q (by grind), fun e => key v p q (by grind)⟩

theorem sum_four {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4)
    (g : Point → ℝ) : ∑ x ∈ ({v, p, q, r} : Finset Point), g x = g v + g p + g q + g r := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  rw [Finset.sum_insert (by simp [vp, vq, vr]), Finset.sum_insert (by simp [pq, pr]),
    Finset.sum_pair qr]
  ring

/-- The analytic Voronoi volumes of a simplex add up to its volume. -/
theorem volAnalytic_sum {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4)
    (hy : proper (edges v p q r)) :
    ∑ x ∈ ({v, p, q, r} : Finset Point), volAnalytic {v, p, q, r} x =
      Real.sqrt (gram (edges v p q r)) / 12 := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  obtain ⟨pos, h₁, h₂, h₃, h₄⟩ := hy
  rw [sum_four h]
  unfold volAnalytic
  rw [orderings_eq vp vq vr pq pr qr,
    show ({v, p, q, r} : Finset Point) = {p, v, q, r} by grind,
    orderings_eq vp.symm pq pr vq vr qr,
    show ({p, v, q, r} : Finset Point) = {q, v, p, r} by grind,
    orderings_eq vq.symm pq.symm qr vp vr pr,
    show ({q, v, p, r} : Finset Point) = {r, v, p, q} by grind,
    orderings_eq vr.symm pr.symm qr.symm vp vq pq]
  have f₁ := rogers_face (v := v) (p := p) (q := q) (r := r) h₁
  have f₂ := rogers_face (v := v) (p := p) (q := r) (r := q) h₂
  have f₃ := rogers_face (v := v) (p := q) (q := r) (r := p) h₃
  have f₄ := rogers_face (v := p) (p := q) (q := r) (r := v) h₄
  have g₂ : gram (edges v p r q) = gram (edges v p q r) := by
    simp [gram, edges, Delta, dist_comm r q]; ring
  have g₃ : gram (edges v q r p) = gram (edges v p q r) := by
    simp [gram, edges, Delta, dist_comm r p, dist_comm q p]; ring
  have g₄ : gram (edges p q r v) = gram (edges v p q r) := by
    simp [gram, edges, Delta, dist_comm r v, dist_comm q v, dist_comm p v]; ring
  rw [g₂] at f₂
  rw [g₃] at f₃
  rw [g₄] at f₄
  have total : chi (dist q r ^ 2) (dist p r ^ 2) (dist v r ^ 2) (dist v p ^ 2) (dist v q ^ 2)
        (dist p q ^ 2) + chi (dist r q ^ 2) (dist p q ^ 2) (dist v q ^ 2) (dist v p ^ 2)
        (dist v r ^ 2) (dist p r ^ 2) + chi (dist r p ^ 2) (dist q p ^ 2) (dist v p ^ 2)
        (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2) + chi (dist r v ^ 2) (dist q v ^ 2)
        (dist p v ^ 2) (dist p q ^ 2) (dist p r ^ 2) (dist q r ^ 2) =
        2 * gram (edges v p q r) := by
    simp [gram, edges, Delta, chi, dist_comm r q, dist_comm r p, dist_comm q p, dist_comm r v,
      dist_comm q v, dist_comm p v]
    ring
  have root := Real.mul_self_sqrt pos.le
  have rpos := Real.sqrt_pos.mpr pos
  have final : Real.sqrt (gram (edges v p q r)) / 12 =
      2 * gram (edges v p q r) / (24 * Real.sqrt (gram (edges v p q r))) := by
    field_simp
    linarith only [root]
  rw [final, ← total, add_div, add_div, add_div, ← f₁, ← f₂, ← f₃, ← f₄]
  ring

end Crystal.Volume
