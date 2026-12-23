-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Compression
import Mathlib

/-!
# Voronoi parts of a nearly regular simplex

In barycentric coordinates the part of a regular tetrahedron next to a vertex is the set where
the coordinate of that vertex is largest, a quarter of the simplex. For a nearly regular
simplex a homothety with center at the vertex moves the part into this quarter.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory
open scoped Classical RealInnerProductSpace ENNReal Pointwise

/-! ### Linear images of the standard wedge -/

/-- The linear map with the given images of the coordinate vectors. -/
def frame (a b c : Point) : Point →ₗ[ℝ] Point where
  toFun x := x 0 • a + x 1 • b + x 2 • c
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' t x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

theorem frame_apply (a b c x : Point) : frame a b c x = x 0 • a + x 1 • b + x 2 • c := rfl

theorem frame_det (a b c : Point) : LinearMap.det (frame a b c) =
    a 0 * (b 1 * c 2 - c 1 * b 2) - b 0 * (a 1 * c 2 - c 1 * a 2) +
      c 0 * (a 1 * b 2 - b 1 * a 2) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, frame_apply]
  ring

/-- Points with nonnegative coordinates of sum at most one. -/
def wedge : Set Point := {x | (∀ k, 0 ≤ x k) ∧ x 0 + x 1 + x 2 ≤ 1}

/-- The part of the wedge where the fourth barycentric coordinate is largest up to `t`. -/
def quarterWedge (t : ℝ) : Set Point :=
  {x | x ∈ wedge ∧ ∀ k, x k ≤ 1 - (x 0 + x 1 + x 2) + t}

/-- The coordinate vectors. -/
def unit (k : Fin 3) : Point := EuclideanSpace.single k 1

/-- The simplex of a flag of faces. -/
def flag (i j k : Fin 3) : Point →ₗ[ℝ] Point :=
  frame ((1 / 2 : ℝ) • unit i) ((1 / 3 : ℝ) • (unit i + unit j))
    ((1 / 4 : ℝ) • (unit i + unit j + unit k))

theorem flag_det {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |LinearMap.det (flag i j k)| = 1 / 24 := by
  unfold flag
  rw [frame_det]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (norm_num [unit, abs_of_pos, abs_of_neg])

theorem mem_flag {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Point}
    (hx : x ∈ quarterWedge 0) (h₁ : x j ≤ x i) (h₂ : x k ≤ x j) : x ∈ flag i j k '' wedge := by
  obtain ⟨⟨nonneg, -⟩, top⟩ := hx
  have total : x 0 + x 1 + x 2 = x i + x j + x k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hik
        | exact absurd rfl hjk
        | (simp; try ring)
  refine ⟨!₂[2 * (x i - x j), 3 * (x j - x k), 4 * x k], ⟨fun l => ?_, ?_⟩, ?_⟩
  · fin_cases l <;> simp <;> linarith only [h₁, h₂, nonneg k]
  · have := top i
    simp only [Matrix.cons_val]
    linarith only [this, total]
  · ext l
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hik
        | exact absurd rfl hjk
        | (fin_cases l <;> simp [flag, frame_apply, unit] <;> ring)

theorem quarter_zero : volume (quarterWedge 0) ≤ ENNReal.ofReal (1 / 4) * volume wedge := by
  let flags : Finset (Fin 3 × Fin 3 × Fin 3) :=
    Finset.univ.filter fun s => s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2
  have cover : quarterWedge 0 ⊆ ⋃ s ∈ flags, flag s.1 s.2.1 s.2.2 '' wedge := by
    intro x hx
    have pick : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j ≤ x i ∧ x k ≤ x j := by
      rcases le_total (x 0) (x 1) with a | a <;> rcases le_total (x 1) (x 2) with b | b <;>
        rcases le_total (x 0) (x 2) with c | c
      · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, b, c⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, a, c⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, c, a⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, c, b⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
    obtain ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩ := pick
    simp only [Set.mem_iUnion]
    exact ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩,
      mem_flag hij hik hjk hx h₁ h₂⟩
  have card : flags.card = 6 := by decide
  calc volume (quarterWedge 0) ≤ ∑ s ∈ flags, volume (flag s.1 s.2.1 s.2.2 '' wedge) :=
        (measure_mono cover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ _s ∈ flags, ENNReal.ofReal (1 / 24) * volume wedge := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨-, a, b, c⟩ := Finset.mem_filter.mp hs
        rw [Measure.addHaar_image_linearMap, flag_det a b c]
    _ = ENNReal.ofReal (1 / 4) * volume wedge := by
        rw [Finset.sum_const, card, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [show ((6 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

theorem quarter_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (quarterWedge t) ≤ ENNReal.ofReal ((1 + t) ^ 3 / 4) * volume wedge := by
  have pos : 0 < 1 + t := by linarith only [ht]
  have sub : quarterWedge t ⊆ (1 + t) • quarterWedge 0 := by
    rintro x ⟨⟨nonneg, sum⟩, top⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ pos.ne']
    have inv := inv_pos.mpr pos
    have one : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ pos.ne'
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · simpa using mul_nonneg inv.le (nonneg k)
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (sum.trans (by linarith only [ht] : 1 ≤ 1 + t)) inv.le
      linarith only [this, one]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (top k) inv.le
      linarith only [this, one]
  refine (measure_mono sub).trans ?_
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  refine (mul_le_mul_right quarter_zero _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-! ### The simplex -/

theorem vector_sum_four {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4)
    (g : Point → Point) :
    ∑ x ∈ ({v, p, q, r} : Finset Point), g x = g v + g p + g q + g r := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  rw [Finset.sum_insert (by simp [vp, vq, vr]), Finset.sum_insert (by simp [pq, pr]),
    Finset.sum_pair qr, add_assoc, add_assoc]

/-- A simplex is the image of the wedge. -/
theorem hull_eq {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) :
    convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point) =
      (v + ·) '' (frame (p - v) (q - v) (r - v) '' wedge) := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  ext x
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, nonneg, sum, rfl⟩
    rw [sum_four h] at sum
    refine ⟨_, ⟨!₂[w p, w q, w r], ⟨fun l => ?_, ?_⟩, rfl⟩, ?_⟩
    · fin_cases l
      · exact nonneg p (by simp)
      · exact nonneg q (by simp)
      · exact nonneg r (by simp)
    · have := nonneg v (by simp)
      simp only [Matrix.cons_val]
      linarith only [this, sum]
    · rw [vector_sum_four h, show w v = 1 - w p - w q - w r by linarith only [sum]]
      simp only [frame_apply, Matrix.cons_val]
      module
  · rintro ⟨_, ⟨y, ⟨nonneg, sum⟩, rfl⟩, rfl⟩
    refine ⟨fun z => if z = p then y 0 else if z = q then y 1 else if z = r then y 2 else
      1 - y 0 - y 1 - y 2, fun z _ => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact nonneg 0
      · exact nonneg 1
      · exact nonneg 2
      · linarith only [sum]
    · rw [sum_four h]
      simp only [vp, vq, vr, pq.symm, pr.symm, qr.symm, ↓reduceIte]
      ring
    · rw [vector_sum_four h]
      simp only [vp, vq, vr, pq.symm, pr.symm, qr.symm, ↓reduceIte, frame_apply]
      module

theorem volume_frame (v a b c : Point) (s : Set Point) :
    volume ((v + ·) '' (frame a b c '' s)) =
      ENNReal.ofReal |LinearMap.det (frame a b c)| * volume s := by
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

/-- The bisector inequality in barycentric coordinates. -/
theorem bisector_coord {a b c u x : Point} (hx : x = a + b + c)
    (h : dist x 0 < dist x u) : 2 * (⟪a, u⟫ + ⟪b, u⟫ + ⟪c, u⟫) < ‖u‖ ^ 2 := by
  rw [dist_zero_right, dist_eq_norm] at h
  have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [norm_sub_sq_real, hx, inner_add_left, inner_add_left] at this
  linarith only [this]

/-- The part of the simplex next to its first vertex. -/
theorem cell_subset {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {e : ℝ}
    (he : e ≤ 1) (box : ∀ k, 2 ≤ edges v p q r k ∧ edges v p q r k ≤ 2 + e) :
    Index.simplexCell id {v, p, q, r} v ⊆
      (v + ·) '' (frame (p - v) (q - v) (r - v) '' quarterWedge (5 / 2 * e)) := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  rintro x ⟨hull, near⟩
  rw [Set.image_id, hull_eq h] at hull
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hull
  refine ⟨_, ⟨y, ⟨hy, ?_⟩, rfl⟩, rfl⟩
  obtain ⟨nonneg, sum⟩ := hy
  have sq (k : Fin 6) : 4 ≤ edges v p q r k ^ 2 ∧ edges v p q r k ^ 2 ≤ 4 + 5 * e := by
    obtain ⟨l, u⟩ := box k
    constructor <;> nlinarith only [l, u, he]
  have s₀ := sq 0
  have s₁ := sq 1
  have s₂ := sq 2
  have s₃ := sq 3
  have s₄ := sq 4
  have s₅ := sq 5
  simp only [edges, Matrix.cons_val] at s₀ s₁ s₂ s₃ s₄ s₅
  have move (z : Point) (hz : z ∈ ({v, p, q, r} : Finset Point)) (ne : z ≠ v) :
      dist (y 0 • (p - v) + y 1 • (q - v) + y 2 • (r - v)) 0 <
        dist (y 0 • (p - v) + y 1 • (q - v) + y 2 • (r - v)) (z - v) := by
    have := near z hz ne
    simp only [id, frame_apply] at this
    rw [dist_eq_norm, dist_eq_norm] at this ⊢
    convert this using 2 <;> abel
  have inner (a b : Point) : ⟪a - v, b - v⟫ = (dist v a ^ 2 + dist v b ^ 2 - dist a b ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, dist_comm v a, dist_comm v b, dist_eq_norm, dist_eq_norm,
      dist_eq_norm]
    ring
  have norm (a : Point) : ‖a - v‖ ^ 2 = dist v a ^ 2 := by rw [dist_comm, dist_eq_norm]
  have n₀ := nonneg 0
  have n₁ := nonneg 1
  have n₂ := nonneg 2
  have b₀ := bisector_coord rfl (move p (by simp) vp.symm)
  have b₁ := bisector_coord rfl (move q (by simp) vq.symm)
  have b₂ := bisector_coord rfl (move r (by simp) vr.symm)
  simp only [real_inner_smul_left, inner, norm, dist_self] at b₀ b₁ b₂
  rw [dist_comm q p, dist_comm r p] at b₀
  rw [dist_comm r q] at b₁
  have he' : 0 ≤ e := by linarith only [s₀.1, s₀.2]
  have small (i : Fin 3) (hi : y i ≤ 1) : y i * e ≤ e := by nlinarith only [he', hi]
  have m₀ := small 0 (by linarith only [sum, n₁, n₂])
  have m₁ := small 1 (by linarith only [sum, n₀, n₂])
  have m₂ := small 2 (by linarith only [sum, n₀, n₁])
  have sume : (y 0 + y 1 + y 2) * e ≤ e := by nlinarith only [he', sum]
  have pos₀ : 0 ≤ y 0 * e := mul_nonneg n₀ he'
  have pos₁ : 0 ≤ y 1 * e := mul_nonneg n₁ he'
  have pos₂ : 0 ≤ y 2 * e := mul_nonneg n₂ he'
  intro k
  fin_cases k
  · have t₀ := mul_le_mul_of_nonneg_left s₀.1 n₀
    have t₁ : y 1 * (4 - 5 * e) ≤ y 1 * (dist v q ^ 2 + dist v p ^ 2 - dist p q ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₀.1, s₁.1, s₅.2]) n₁
    have t₂ : y 2 * (4 - 5 * e) ≤ y 2 * (dist v r ^ 2 + dist v p ^ 2 - dist p r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₀.1, s₂.1, s₄.2]) n₂
    simp only [Fin.zero_eta]
    linarith only [b₀, t₀, t₁, t₂, s₀.2, sume, pos₀]
  · have t₁ := mul_le_mul_of_nonneg_left s₁.1 n₁
    have t₀ : y 0 * (4 - 5 * e) ≤ y 0 * (dist v p ^ 2 + dist v q ^ 2 - dist p q ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₀.1, s₁.1, s₅.2]) n₀
    have t₂ : y 2 * (4 - 5 * e) ≤ y 2 * (dist v r ^ 2 + dist v q ^ 2 - dist q r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₁.1, s₂.1, s₃.2]) n₂
    simp only [Fin.mk_one]
    linarith only [b₁, t₀, t₁, t₂, s₁.2, sume, pos₁]
  · have t₂ := mul_le_mul_of_nonneg_left s₂.1 n₂
    have t₀ : y 0 * (4 - 5 * e) ≤ y 0 * (dist v p ^ 2 + dist v r ^ 2 - dist p r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₀.1, s₂.1, s₄.2]) n₀
    have t₁ : y 1 * (4 - 5 * e) ≤ y 1 * (dist v q ^ 2 + dist v r ^ 2 - dist q r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [s₁.1, s₂.1, s₃.2]) n₁
    simp only [Fin.reduceFinMk]
    linarith only [b₂, t₀, t₁, t₂, s₂.2, sume, pos₂]

/-- The part next to a vertex has at most a quarter of the volume, up to the edge excess. -/
theorem cell_volume_le {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {e : ℝ}
    (he : e ≤ 1) (box : ∀ k, 2 ≤ edges v p q r k ∧ edges v p q r k ≤ 2 + e) :
    volume (Index.simplexCell id {v, p, q, r} v) ≤ ENNReal.ofReal ((1 + 5 / 2 * e) ^ 3 / 4) *
      volume (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) := by
  have he' : 0 ≤ e := by linarith only [(box 0).1, (box 0).2]
  refine (measure_mono (cell_subset h he box)).trans ?_
  rw [hull_eq h, volume_frame, volume_frame, mul_left_comm]
  exact mul_le_mul_right (quarter_volume (by positivity)) _

/-- The parts of the vertices fill a simplex up to a null set. -/
theorem hull_volume_le (S : Finset Point) (hS : S.Nonempty) :
    volume (convexHull ℝ (S : Set Point)) ≤ ∑ v ∈ S, volume (Index.simplexCell id S v) := by
  let walls : Set Point := ⋃ v ∈ S, ⋃ w ∈ S.erase v, (AffineSubspace.perpBisector v w : Set Point)
  have null : volume walls = 0 := by
    refine (measure_biUnion_null_iff S.countable_toSet).mpr fun v _ =>
      (measure_biUnion_null_iff (S.erase v).countable_toSet).mpr fun w hw => ?_
    refine Measure.addHaar_affineSubspace _ _ fun top => ?_
    exact (Finset.ne_of_mem_erase hw) (AffineSubspace.perpBisector_eq_top.mp top).symm
  have cover : convexHull ℝ (S : Set Point) ⊆ (⋃ v ∈ S, Index.simplexCell id S v) ∪ walls := by
    intro x hx
    obtain ⟨v, hv, least⟩ := S.exists_min_image (fun w => dist x w) hS
    by_cases strict : ∀ w ∈ S, w ≠ v → dist x v < dist x w
    · left
      simp only [Set.mem_iUnion]
      exact ⟨v, hv, by rwa [Set.image_id], strict⟩
    · right
      push Not at strict
      obtain ⟨w, hw, ne, le⟩ := strict
      simp only [walls, Set.mem_iUnion]
      exact ⟨v, hv, w, Finset.mem_erase.mpr ⟨ne, hw⟩,
        AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm (least w hw) le)⟩
  calc volume (convexHull ℝ (S : Set Point))
      ≤ volume (⋃ v ∈ S, Index.simplexCell id S v) + volume walls :=
        (measure_mono cover).trans (measure_union_le _ _)
    _ ≤ ∑ v ∈ S, volume (Index.simplexCell id S v) := by
        rw [null, add_zero]
        exact measure_biUnion_finset_le _ _

theorem hull_volume_ne_top (S : Finset Point) : volume (convexHull ℝ (S : Set Point)) ≠ ∞ :=
  (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

theorem cell_volume_ne_top (S : Finset Point) (v : Point) :
    volume (Index.simplexCell id S v) ≠ ∞ := by
  refine ne_top_of_le_ne_top (hull_volume_ne_top S) (measure_mono fun x hx => ?_)
  have := hx.1
  rwa [Set.image_id] at this

end Crystal.Volume
