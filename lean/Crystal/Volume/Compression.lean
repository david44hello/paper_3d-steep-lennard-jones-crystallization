-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.CompressionCalculus
import Mathlib

/-!
# The compression of a nearly regular tetrahedron

For edge lengths at least two and close to two the compression lies below that of the regular
tetrahedron by a positive multiple of the total excess of the edges.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Filter Topology
open scoped Classical

/-- A property that holds near the regular tetrahedron holds on a box of edge lengths. -/
theorem box_of_near {P : (Fin 6 → ℝ) → Prop} (h : ∀ᶠ y in 𝓝 two, P y) :
    ∃ ε > 0, ∀ y : Fin 6 → ℝ, (∀ k, 2 ≤ y k ∧ y k ≤ 2 + ε) → P y := by
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, half_pos hε, fun y box => near ?_⟩
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun k => ?_) (half_lt_self hε)
  rw [Real.dist_eq, abs_le]
  unfold two
  constructor <;> linarith only [(box k).1, (box k).2, hε]

/-- Above the regular tetrahedron the norm of the displacement is at most its total. -/
theorem norm_le_total {y : Fin 6 → ℝ} (low : ∀ k, 2 ≤ y k) :
    ‖y - two‖ ≤ total (y - two) := by
  have nonneg (k : Fin 6) : 0 ≤ (y - two) k := sub_nonneg.mpr (low k)
  have eq : total (y - two) = ∑ k, (y - two) k := by simp [total]
  rw [eq]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => nonneg k)).mpr fun k => ?_
  rw [Real.norm_of_nonneg (nonneg k)]
  exact Finset.single_le_sum (f := y - two) (fun k _ => nonneg k) (Finset.mem_univ k)

/-- The linear upper bound for the compression near the regular tetrahedron. -/
theorem press_bound : ∃ κ > 0, ∃ ε > 0, ∀ y : Fin 6 → ℝ, (∀ k, 2 ≤ y k ∧ y k ≤ 2 + ε) →
    press y ≤ pt - κ * total (y - two) := by
  set κ := 8 / 3 * δoct / Real.sqrt 128 with hκ
  have pos : 0 < κ := div_pos (mul_pos (by norm_num) δoct_pos) (by positivity)
  obtain ⟨ε, hε, near⟩ := box_of_near (press_deriv.isLittleO.bound (half_pos pos))
  refine ⟨κ / 2, half_pos pos, ε, hε, fun y box => ?_⟩
  have bound := near y box
  have size := norm_le_total fun k => (box k).1
  rw [press_two, Real.norm_eq_abs, smul_apply, smul_eq_mul] at bound
  have upper := (abs_le.mp bound).2
  have := mul_le_mul_of_nonneg_left size (half_pos pos).le
  linarith only [upper, this]

/-- Nearly regular simplices are proper. -/
theorem proper_near : ∀ᶠ y in 𝓝 two, proper y := by
  have h₀ : ∀ᶠ y in 𝓝 two, 0 < gram y := by
    refine gram_deriv.continuousAt.eventually_const_lt ?_
    rw [gram_two]; norm_num
  have h (i j k : Fin 6) : ∀ᶠ y in 𝓝 two, heron (y i ^ 2) (y j ^ 2) (y k ^ 2) ≠ 0 := by
    have cont : Continuous fun y : Fin 6 → ℝ => heron (y i ^ 2) (y j ^ 2) (y k ^ 2) := by
      unfold heron; fun_prop
    refine cont.continuousAt.eventually_ne ?_
    norm_num [heron, two]
  filter_upwards [h₀, h 0 1 5, h 0 2 4, h 1 2 3, h 5 4 3] with y a b c d e
  exact ⟨a, b, c, d, e⟩

/-! ### The compression of a simplex -/

theorem sol_eq (ang : SolidAngle) {v p q r : Point} (pos : 0 < gram (edges v p q r)) :
    sol (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) v = angle (edges v p q r) := by
  simp only [Finset.coe_insert, Finset.coe_singleton]
  exact ang v p q r pos

/-- The other three solid angles in terms of the edge lengths. -/
theorem sol_all (ang : SolidAngle) {v p q r : Point} (pos : 0 < gram (edges v p q r)) :
    sol (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) p =
        angle (turn₁ (edges v p q r)) ∧
      sol (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) q =
        angle (turn₂ (edges v p q r)) ∧
      sol (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) r =
        angle (turn₃ (edges v p q r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← edges_turn₁, show ({v, p, q, r} : Finset Point) = {p, v, q, r} by grind]
    exact sol_eq ang (by rwa [edges_turn₁, gram_turn₁])
  · rw [← edges_turn₂, show ({v, p, q, r} : Finset Point) = {q, v, p, r} by grind]
    exact sol_eq ang (by rwa [edges_turn₂, gram_turn₂])
  · rw [← edges_turn₃, show ({v, p, q, r} : Finset Point) = {r, v, p, q} by grind]
    exact sol_eq ang (by rwa [edges_turn₃, gram_turn₃])

/-- The compression is the volume term plus a third of the sum of the solid angles. -/
theorem compression_eq (ang : SolidAngle) {v p q r : Point}
    (card : ({v, p, q, r} : Finset Point).card = 4) (hy : proper (edges v p q r)) :
    compression {v, p, q, r} = press (edges v p q r) := by
  have vol := volAnalytic_sum card hy
  obtain ⟨hp, hq, hr⟩ := sol_all ang hy.1
  have hv := sol_eq ang hy.1
  rw [sum_four card] at vol
  unfold compression sVor press
  rw [sum_four card, hv, hp, hq, hr, ← vol]
  ring

/-- The sum over ordered pairs of vertices is twice the sum over the six edges. -/
theorem pair_sum {v p q r : Point} (card : ({v, p, q, r} : Finset Point).card = 4) :
    ∑ x ∈ ({v, p, q, r} : Finset Point), ∑ y ∈ ({v, p, q, r} : Finset Point).erase x,
      (dist x y - 2) = 2 * total (edges v p q r - two) := by
  have full (x : Point) (hx : x ∈ ({v, p, q, r} : Finset Point)) :
      ∑ y ∈ ({v, p, q, r} : Finset Point).erase x, (dist x y - 2) =
        dist x v + dist x p + dist x q + dist x r - 6 := by
    have := Finset.add_sum_erase _ (fun y => dist x y - 2) hx
    rw [sum_four card, dist_self] at this
    linarith only [this]
  rw [Finset.sum_congr rfl full, sum_four card, total_apply]
  simp only [dist_self, edges, two, Pi.sub_apply, Matrix.cons_val]
  rw [dist_comm p v, dist_comm q v, dist_comm r v, dist_comm q p, dist_comm r p, dist_comm r q]
  ring

/-- The edge lengths of a simplex lie in the box given by bounds for the distances. -/
theorem edges_mem {v p q r : Point} (card : ({v, p, q, r} : Finset Point).card = 4) {ε : ℝ}
    (low : ∀ x ∈ ({v, p, q, r} : Finset Point), ∀ y ∈ ({v, p, q, r} : Finset Point), x ≠ y →
      2 ≤ dist x y)
    (high : ∀ x ∈ ({v, p, q, r} : Finset Point), ∀ y ∈ ({v, p, q, r} : Finset Point),
      dist x y ≤ 2 + ε) (k : Fin 6) :
    2 ≤ edges v p q r k ∧ edges v p q r k ≤ 2 + ε := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four card
  have hv : v ∈ ({v, p, q, r} : Finset Point) := by simp
  have hp : p ∈ ({v, p, q, r} : Finset Point) := by simp
  have hq : q ∈ ({v, p, q, r} : Finset Point) := by simp
  have hr : r ∈ ({v, p, q, r} : Finset Point) := by simp
  fin_cases k
  · exact ⟨low v hv p hp vp, high v hv p hp⟩
  · exact ⟨low v hv q hq vq, high v hv q hq⟩
  · exact ⟨low v hv r hr vr, high v hv r hr⟩
  · exact ⟨low q hq r hr qr, high q hq r hr⟩
  · exact ⟨low p hp r hr pr, high p hp r hr⟩
  · exact ⟨low p hp q hq pq, high p hp q hq⟩

/-- The linear bound for four points of a packing. -/
theorem compression_linear (ang : SolidAngle) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ Λ, Packing Λ → ∀ S : Finset Point, S.card = 4 →
      ↑S ⊆ Λ → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 + ε) →
        compression S ≤ pt - c * ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2) := by
  obtain ⟨κ, hκ, ε₁, hε₁, bound⟩ := press_bound
  obtain ⟨ε₂, hε₂, prop⟩ := box_of_near proper_near
  refine ⟨min ε₁ ε₂, κ / 2, lt_min hε₁ hε₂, half_pos hκ, fun Λ sat S card sub high => ?_⟩
  obtain ⟨v, p, q, r, -, -, -, -, -, -, rfl⟩ := Finset.card_eq_four.mp card
  have low : ∀ x ∈ ({v, p, q, r} : Finset Point), ∀ y ∈ ({v, p, q, r} : Finset Point), x ≠ y →
      2 ≤ dist x y := fun x hx y hy ne =>
    not_lt.mp fun lt => ne (sat x (sub hx) y (sub hy) lt)
  have box := edges_mem card low high
  have m₁ := min_le_left ε₁ ε₂
  have m₂ := min_le_right ε₁ ε₂
  have hy := prop _ fun k => ⟨(box k).1, by linarith only [(box k).2, m₂]⟩
  rw [compression_eq ang card hy, pair_sum card]
  have := bound _ fun k => ⟨(box k).1, by linarith only [(box k).2, m₁]⟩
  linarith only [this]

/-- The compression of a nearly regular tetrahedron in the units of the source. -/
theorem compression_bound (ang : SolidAngle) (_bal : TransferBalance) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ Λ, Saturated Λ → ∀ S : Finset Point, S.card = 4 →
      ↑S ⊆ Λ → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 + ε) →
        compression S ≤ pt - c * ∑ x ∈ S, ∑ y ∈ S.erase x, (dist x y - 2) := by
  obtain ⟨ε, c, hε, hc, bound⟩ := compression_linear ang
  exact ⟨ε, c, hε, hc, fun Λ sat => bound Λ sat.1⟩

end Crystal.Volume
