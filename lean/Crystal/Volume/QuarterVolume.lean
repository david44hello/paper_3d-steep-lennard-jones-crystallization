-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.SharesVolume
public import Crystal.Cells.TetVolume
import Mathlib

/-!
# Voronoi parts of a quarter of an octahedron

In barycentric coordinates the part of the ideal quarter next to an end of the diagonal has one
sixth of the volume, the part next to another vertex one third. For a simplex with nearly the
same edges a homothety with center at the vertex moves the part into the ideal one.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales MeasureTheory
open scoped Classical RealInnerProductSpace ENNReal Pointwise

/-! ### The two regions in barycentric coordinates -/

/-- The points next to an end of the diagonal. The first coordinate belongs to the other end. -/
def tipPart (t : ℝ) : Set Point :=
  {x | (∀ k, 0 ≤ x k) ∧ 2 * x 0 + 2 * x 1 + x 2 ≤ 1 + t ∧ 2 * x 0 + x 1 + 2 * x 2 ≤ 1 + t}

/-- The points next to a vertex off the diagonal. The first two coordinates belong to the ends
of the diagonal. -/
def sidePart (t : ℝ) : Set Point :=
  {x | (∀ k, 0 ≤ x k) ∧ 2 * x 0 + x 2 ≤ 1 + t ∧ 2 * x 1 + x 2 ≤ 1 + t ∧
    x 0 + x 1 + 2 * x 2 ≤ 1 + t}

theorem frame_volume {a b c : Point} (h : |LinearMap.det (frame a b c)| = 1 / 12) :
    volume (frame a b c '' wedge) = ENNReal.ofReal (1 / 12) * volume wedge := by
  rw [Measure.addHaar_image_linearMap, h]

theorem tip_zero : volume (tipPart 0) ≤ ENNReal.ofReal (1 / 6) * volume wedge := by
  let first := frame ((1 / 2 : ℝ) • unit 0) ((1 / 2 : ℝ) • unit 1)
    ((1 / 3 : ℝ) • (unit 1 + unit 2))
  let second := frame ((1 / 2 : ℝ) • unit 0) ((1 / 2 : ℝ) • unit 2)
    ((1 / 3 : ℝ) • (unit 1 + unit 2))
  have d₁ : |LinearMap.det first| = 1 / 12 := by
    simp only [first]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have d₂ : |LinearMap.det second| = 1 / 12 := by
    simp only [second]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have cover : tipPart 0 ⊆ first '' wedge ∪ second '' wedge := by
    rintro x ⟨nonneg, h₁, h₂⟩
    have n₀ := nonneg 0
    have n₁ := nonneg 1
    have n₂ := nonneg 2
    rcases le_total (x 2) (x 1) with h | h
    · refine Or.inl ⟨!₂[2 * x 0, 2 * (x 1 - x 2), 3 * x 2], ⟨fun l => ?_, ?_⟩, ?_⟩
      · fin_cases l <;> simp <;> linarith only [n₀, n₂, h]
      · simp only [Matrix.cons_val]
        linarith only [h₁]
      · ext l
        fin_cases l <;> simp [first, frame_apply, unit] <;> ring
    · refine Or.inr ⟨!₂[2 * x 0, 2 * (x 2 - x 1), 3 * x 1], ⟨fun l => ?_, ?_⟩, ?_⟩
      · fin_cases l <;> simp <;> linarith only [n₀, n₁, h]
      · simp only [Matrix.cons_val]
        linarith only [h₂]
      · ext l
        fin_cases l <;> simp [second, frame_apply, unit] <;> ring
  refine ((measure_mono cover).trans (measure_union_le _ _)).trans (le_of_eq ?_)
  rw [frame_volume d₁, frame_volume d₂, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem side_zero : volume (sidePart 0) ≤ ENNReal.ofReal (1 / 3) * volume wedge := by
  let f₁ := frame ((1 / 2 : ℝ) • unit 0) ((1 / 2 : ℝ) • (unit 0 + unit 1))
    ((1 / 3 : ℝ) • (unit 0 + unit 2))
  let f₂ := frame ((1 / 2 : ℝ) • unit 2) ((1 / 2 : ℝ) • (unit 0 + unit 1))
    ((1 / 3 : ℝ) • (unit 0 + unit 2))
  let f₃ := frame ((1 / 2 : ℝ) • unit 1) ((1 / 2 : ℝ) • (unit 0 + unit 1))
    ((1 / 3 : ℝ) • (unit 1 + unit 2))
  let f₄ := frame ((1 / 2 : ℝ) • unit 2) ((1 / 2 : ℝ) • (unit 0 + unit 1))
    ((1 / 3 : ℝ) • (unit 1 + unit 2))
  have d₁ : |LinearMap.det f₁| = 1 / 12 := by
    simp only [f₁]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have d₂ : |LinearMap.det f₂| = 1 / 12 := by
    simp only [f₂]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have d₃ : |LinearMap.det f₃| = 1 / 12 := by
    simp only [f₃]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have d₄ : |LinearMap.det f₄| = 1 / 12 := by
    simp only [f₄]
    rw [frame_det]
    norm_num [unit, abs_of_pos, abs_of_neg]
  have cover : sidePart 0 ⊆ (f₁ '' wedge ∪ f₂ '' wedge) ∪ (f₃ '' wedge ∪ f₄ '' wedge) := by
    rintro x ⟨nonneg, h₁, h₂, h₃⟩
    have n₀ := nonneg 0
    have n₁ := nonneg 1
    have n₂ := nonneg 2
    rcases le_total (x 1) (x 0) with h | h
    · left
      rcases le_total (x 1 + x 2) (x 0) with g | g
      · refine Or.inl ⟨!₂[2 * (x 0 - x 1 - x 2), 2 * x 1, 3 * x 2], ⟨fun l => ?_, ?_⟩, ?_⟩
        · fin_cases l <;> simp <;> linarith only [n₁, n₂, g]
        · simp only [Matrix.cons_val]
          linarith only [h₁]
        · ext l
          fin_cases l <;> simp [f₁, frame_apply, unit] <;> ring
      · refine Or.inr ⟨!₂[2 * (x 1 + x 2 - x 0), 2 * x 1, 3 * (x 0 - x 1)],
          ⟨fun l => ?_, ?_⟩, ?_⟩
        · fin_cases l <;> simp <;> linarith only [n₁, h, g]
        · simp only [Matrix.cons_val]
          linarith only [h₃]
        · ext l
          fin_cases l <;> simp [f₂, frame_apply, unit] <;> ring
    · right
      rcases le_total (x 0 + x 2) (x 1) with g | g
      · refine Or.inl ⟨!₂[2 * (x 1 - x 0 - x 2), 2 * x 0, 3 * x 2], ⟨fun l => ?_, ?_⟩, ?_⟩
        · fin_cases l <;> simp <;> linarith only [n₀, n₂, g]
        · simp only [Matrix.cons_val]
          linarith only [h₂]
        · ext l
          fin_cases l <;> simp [f₃, frame_apply, unit] <;> ring
      · refine Or.inr ⟨!₂[2 * (x 0 + x 2 - x 1), 2 * x 0, 3 * (x 1 - x 0)],
          ⟨fun l => ?_, ?_⟩, ?_⟩
        · fin_cases l <;> simp <;> linarith only [n₀, h, g]
        · simp only [Matrix.cons_val]
          linarith only [h₃]
        · ext l
          fin_cases l <;> simp [f₄, frame_apply, unit] <;> ring
  refine ((measure_mono cover).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))).trans (le_of_eq ?_)
  rw [frame_volume d₁, frame_volume d₂, frame_volume d₃, frame_volume d₄, ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- A homothety multiplies the bound for the volume by the third power of its ratio. -/
theorem volume_of_smul {s s₀ : Set Point} {t f : ℝ} (ht : 0 ≤ t)
    (sub : s ⊆ (1 + t) • s₀) (h : volume s₀ ≤ ENNReal.ofReal f * volume wedge) :
    volume s ≤ ENNReal.ofReal ((1 + t) ^ 3 * f) * volume wedge := by
  have pos : 0 < 1 + t := by linarith only [ht]
  refine (measure_mono sub).trans ?_
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

theorem scale_le {t s : ℝ} (ht : 0 ≤ t) (h : s ≤ 1 + t) : (1 + t)⁻¹ * s ≤ 1 + 0 := by
  have pos : 0 < 1 + t := by linarith only [ht]
  rw [inv_mul_le_iff₀ pos]
  linarith only [h]

theorem tip_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (tipPart t) ≤ ENNReal.ofReal ((1 + t) ^ 3 * (1 / 6)) * volume wedge := by
  have pos : 0 < 1 + t := by linarith only [ht]
  refine volume_of_smul ht (fun x hx => ?_) tip_zero
  obtain ⟨nonneg, h₁, h₂⟩ := hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ pos.ne']
  have g₁ := scale_le ht h₁
  have g₂ := scale_le ht h₂
  refine ⟨fun k => ?_, ?_, ?_⟩
  · simpa using mul_nonneg (inv_pos.mpr pos).le (nonneg k)
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [g₁]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [g₂]

theorem side_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (sidePart t) ≤ ENNReal.ofReal ((1 + t) ^ 3 * (1 / 3)) * volume wedge := by
  have pos : 0 < 1 + t := by linarith only [ht]
  refine volume_of_smul ht (fun x hx => ?_) side_zero
  obtain ⟨nonneg, h₁, h₂, h₃⟩ := hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ pos.ne']
  have g₁ := scale_le ht h₁
  have g₂ := scale_le ht h₂
  have g₃ := scale_le ht h₃
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · simpa using mul_nonneg (inv_pos.mpr pos).le (nonneg k)
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [g₁]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [g₂]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linarith only [g₃]

/-! ### The volume of a simplex in terms of its edges -/

theorem inner_edges (v a b : Point) :
    ⟪a - v, b - v⟫ = (dist v a ^ 2 + dist v b ^ 2 - dist a b ^ 2) / 2 := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, dist_comm v a, dist_comm v b, dist_eq_norm, dist_eq_norm,
    dist_eq_norm]
  ring

theorem hull_volume (v p q r : Point) :
    (volume (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point))).toReal =
      Real.sqrt (gram (edges v p q r)) / 12 := by
  have range : (({v, p, q, r} : Finset Point) : Set Point) = Set.range ![v, p, q, r] := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, eq_comm]
  have main := Cells.tet_volume ![v, p, q, r]
  rw [← range, measureReal_def] at main
  rw [main]
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 => (![v, p, q, r] i.succ - ![v, p, q, r] 0) j with hM
  have entry (i j : Fin 3) : (M * M.transpose) i j =
      ⟪![v, p, q, r] i.succ - v, ![v, p, q, r] j.succ - v⟫ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hM, mul_comm]
  have square : (2 * M.det) ^ 2 = gram (edges v p q r) := by
    have : M.det ^ 2 = (M * M.transpose).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [mul_pow, this, Matrix.det_fin_three]
    simp only [entry, inner_edges]
    simp [gram, edges, Delta, dist_comm r p, dist_comm r q, dist_comm q p]
    ring
  rw [← square, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-! ### The parts of a simplex -/

/-- The edges of the ideal quarter seen from an end of the diagonal. -/
def tipEdges : Fin 6 → ℝ := ![Real.sqrt 8, 2, 2, 2, 2, 2]

/-- The edges of the ideal quarter seen from a vertex off the diagonal. -/
def sideEdges : Fin 6 → ℝ := ![2, 2, 2, 2, 2, Real.sqrt 8]

/-- The bisector inequality for three weighted edge vectors, with approximate coefficients. -/
theorem bisector_near {v p q r z : Point} {y : Point} (nonneg : ∀ k, 0 ≤ y k)
    (sum : y 0 + y 1 + y 2 ≤ 1) (h : dist (v + frame (p - v) (q - v) (r - v) y) v <
      dist (v + frame (p - v) (q - v) (r - v) y) z) {a b c d s : ℝ} (hs : 0 ≤ s)
    (ha : a - 3 * s ≤ dist v p ^ 2 + dist v z ^ 2 - dist p z ^ 2)
    (hb : b - 3 * s ≤ dist v q ^ 2 + dist v z ^ 2 - dist q z ^ 2)
    (hc : c - 3 * s ≤ dist v r ^ 2 + dist v z ^ 2 - dist r z ^ 2)
    (hd : dist v z ^ 2 ≤ d + s) : a * y 0 + b * y 1 + c * y 2 ≤ d + 4 * s := by
  have move : dist (y 0 • (p - v) + y 1 • (q - v) + y 2 • (r - v)) 0 <
      dist (y 0 • (p - v) + y 1 • (q - v) + y 2 • (r - v)) (z - v) := by
    simp only [frame_apply] at h
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    convert h using 2 <;> abel
  have main := bisector_coord rfl move
  have norm : ‖z - v‖ ^ 2 = dist v z ^ 2 := by rw [dist_comm, dist_eq_norm]
  simp only [real_inner_smul_left, inner_edges, norm] at main
  have ma := mul_le_mul_of_nonneg_left ha (nonneg 0)
  have mb := mul_le_mul_of_nonneg_left hb (nonneg 1)
  have mc := mul_le_mul_of_nonneg_left hc (nonneg 2)
  have ms := mul_le_mul_of_nonneg_left sum hs
  linarith only [main, ma, mb, mc, ms, hd]

theorem cell_coords {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {x : Point}
    (hx : x ∈ Index.simplexCell id {v, p, q, r} v) :
    ∃ y ∈ wedge, x = v + frame (p - v) (q - v) (r - v) y ∧
      ∀ z ∈ ({v, p, q, r} : Finset Point), z ≠ v →
        dist (v + frame (p - v) (q - v) (r - v) y) v <
          dist (v + frame (p - v) (q - v) (r - v) y) z := by
  obtain ⟨hull, near⟩ := hx
  rw [Set.image_id, hull_eq h] at hull
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hull
  exact ⟨y, hy, rfl, near⟩

theorem tip_subset {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {s : ℝ}
    (hs : 0 ≤ s) (box : ∀ k, |edges v p q r k ^ 2 - tipEdges k ^ 2| ≤ s) :
    Index.simplexCell id {v, p, q, r} v ⊆
      (v + ·) '' (frame (p - v) (q - v) (r - v) '' tipPart s) := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  intro x hx
  obtain ⟨y, ⟨nonneg, sum⟩, rfl, near⟩ := cell_coords h hx
  refine ⟨_, ⟨y, ⟨nonneg, ?_, ?_⟩, rfl⟩, rfl⟩
  all_goals
    have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have s₀ := abs_le.mp (box 0)
    have s₁ := abs_le.mp (box 1)
    have s₂ := abs_le.mp (box 2)
    have s₃ := abs_le.mp (box 3)
    have s₄ := abs_le.mp (box 4)
    have s₅ := abs_le.mp (box 5)
    simp only [edges, tipEdges,Matrix.cons_val, root] at s₀ s₁ s₂ s₃ s₄ s₅
  · have := bisector_near (a := 8) (b := 8) (c := 4) (d := 4) nonneg sum
      (near q (by simp) vq.symm) hs (by linarith only [s₀.1, s₁.1, s₅.2])
      (by rw [dist_self]; linarith only [s₁.1, hs])
      (by rw [dist_comm r q]; linarith only [s₁.1, s₂.1, s₃.2]) (by linarith only [s₁.2])
    linarith only [this]
  · have := bisector_near (a := 8) (b := 4) (c := 8) (d := 4) nonneg sum
      (near r (by simp) vr.symm) hs (by linarith only [s₀.1, s₂.1, s₄.2])
      (by linarith only [s₁.1, s₂.1, s₃.2]) (by rw [dist_self]; linarith only [s₂.1, hs])
      (by linarith only [s₂.2])
    linarith only [this]

theorem side_subset {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {s : ℝ}
    (hs : 0 ≤ s) (box : ∀ k, |edges v p q r k ^ 2 - sideEdges k ^ 2| ≤ s) :
    Index.simplexCell id {v, p, q, r} v ⊆
      (v + ·) '' (frame (p - v) (q - v) (r - v) '' sidePart s) := by
  obtain ⟨vp, vq, vr, pq, pr, qr⟩ := card_four h
  intro x hx
  obtain ⟨y, ⟨nonneg, sum⟩, rfl, near⟩ := cell_coords h hx
  refine ⟨_, ⟨y, ⟨nonneg, ?_, ?_, ?_⟩, rfl⟩, rfl⟩
  all_goals
    have root : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have s₀ := abs_le.mp (box 0)
    have s₁ := abs_le.mp (box 1)
    have s₂ := abs_le.mp (box 2)
    have s₃ := abs_le.mp (box 3)
    have s₄ := abs_le.mp (box 4)
    have s₅ := abs_le.mp (box 5)
    simp only [edges, sideEdges,Matrix.cons_val, root] at s₀ s₁ s₂ s₃ s₄ s₅
  · have := bisector_near (a := 8) (b := 0) (c := 4) (d := 4) nonneg sum
      (near p (by simp) vp.symm) hs (by rw [dist_self]; linarith only [s₀.1, hs])
      (by rw [dist_comm q p]; linarith only [s₀.1, s₁.1, s₅.2])
      (by rw [dist_comm r p]; linarith only [s₀.1, s₂.1, s₄.2]) (by linarith only [s₀.2])
    linarith only [this]
  · have := bisector_near (a := 0) (b := 8) (c := 4) (d := 4) nonneg sum
      (near q (by simp) vq.symm) hs (by linarith only [s₀.1, s₁.1, s₅.2])
      (by rw [dist_self]; linarith only [s₁.1, hs])
      (by rw [dist_comm r q]; linarith only [s₁.1, s₂.1, s₃.2]) (by linarith only [s₁.2])
    linarith only [this]
  · have := bisector_near (a := 4) (b := 4) (c := 8) (d := 4) nonneg sum
      (near r (by simp) vr.symm) hs (by linarith only [s₀.1, s₂.1, s₄.2])
      (by linarith only [s₁.1, s₂.1, s₃.2]) (by rw [dist_self]; linarith only [s₂.1, hs])
      (by linarith only [s₂.2])
    linarith only [this]

/-- A bound in barycentric coordinates gives a bound relative to the volume of the simplex. -/
theorem part_volume {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4)
    {part : Set Point} {f : ℝ} (hf : 0 ≤ f)
    (sub : Index.simplexCell id {v, p, q, r} v ⊆
      (v + ·) '' (frame (p - v) (q - v) (r - v) '' part))
    (bound : volume part ≤ ENNReal.ofReal f * volume wedge) :
    (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      f * (Real.sqrt (gram (edges v p q r)) / 12) := by
  have main : volume (Index.simplexCell id {v, p, q, r} v) ≤ ENNReal.ofReal f *
      volume (convexHull ℝ (({v, p, q, r} : Finset Point) : Set Point)) := by
    refine (measure_mono sub).trans ?_
    rw [hull_eq h, volume_frame, volume_frame, mul_left_comm]
    exact mul_le_mul_right bound _
  have real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hull_volume_ne_top _)) main
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hf, hull_volume] at real

theorem tip_cell {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {s : ℝ}
    (hs : 0 ≤ s) (box : ∀ k, |edges v p q r k ^ 2 - tipEdges k ^ 2| ≤ s) :
    (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      (1 + s) ^ 3 * (1 / 6) * (Real.sqrt (gram (edges v p q r)) / 12) :=
  part_volume h (by positivity) (tip_subset h hs box) (tip_volume hs)

theorem side_cell {v p q r : Point} (h : ({v, p, q, r} : Finset Point).card = 4) {s : ℝ}
    (hs : 0 ≤ s) (box : ∀ k, |edges v p q r k ^ 2 - sideEdges k ^ 2| ≤ s) :
    (volume (Index.simplexCell id {v, p, q, r} v)).toReal ≤
      (1 + s) ^ 3 * (1 / 3) * (Real.sqrt (gram (edges v p q r)) / 12) :=
  part_volume h (by positivity) (side_subset h hs box) (side_volume hs)

end Crystal.Volume
