-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Quads
public import Crystal.Cells.TetVolume

/-! The volume of a perturbed regular octahedron is one sixth of the determinant of its three
diagonals. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

namespace OctVol

/-! ### Signed volumes -/

/-- Six times the signed volume of the simplex with vertices `a`, `b`, `c`, `d`. -/
def sv (a b c d : E3) : ℝ := triple (b - a) (c - a) (d - a)

/-- The signed volume is an affine function of the last vertex. -/
theorem sv_affine (a b c : E3) : ∃ (n : E3) (t : ℝ), ∀ z, sv a b c z = ⟪n, z⟫_ℝ + t := by
  refine ⟨!₂[(b - a) 1 * (c - a) 2 - (b - a) 2 * (c - a) 1,
    (b - a) 2 * (c - a) 0 - (b - a) 0 * (c - a) 2,
    (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0], sv a b c 0, fun z => ?_⟩
  rw [inner_eq_coords]
  simp [sv, triple]
  ring

theorem sv_rotate (a b c z : E3) : sv a b z c = -sv a b c z := by
  simp only [sv, triple, PiLp.sub_apply]; ring

theorem sv_self_left (a b c : E3) : sv a b c a = 0 := by
  simp only [sv, triple, PiLp.sub_apply]; ring

theorem sv_self_mid (a b c : E3) : sv a b c b = 0 := by
  simp only [sv, triple, PiLp.sub_apply]; ring

theorem sv_self_right (a b c : E3) : sv a b c c = 0 := by
  simp only [sv, triple, PiLp.sub_apply]; ring

/-- Cramer's rule: a point lies in a simplex if exchanging any vertex for it keeps the
orientation. -/
theorem mem_hull_of_sv {a b c d z : E3} (h : 0 < sv a b c d) (ha : 0 ≤ sv z b c d)
    (hb : 0 ≤ sv a z c d) (hc : 0 ≤ sv a b z d) (hd : 0 ≤ sv a b c z) :
    z ∈ convexHull ℝ (range ![a, b, c, d]) := by
  rw [TetVol.mem_hull_iff]
  set V := sv a b c d with hV
  refine ⟨![sv z b c d / V, sv a z c d / V, sv a b z d / V, sv a b c z / V], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg ha h.le
    · exact div_nonneg hb h.le
    · exact div_nonneg hc h.le
    · exact div_nonneg hd h.le
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq h.ne', hV]
    simp only [sv, triple, PiLp.sub_apply]
    ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have key : sv z b c d • a + sv a z c d • b + sv a b z d • c + sv a b c z • d = V • z := by
      ext i
      rw [hV]
      fin_cases i <;> simp [sv, triple] <;> ring
    have e : ∀ (s : ℝ) (x : E3), (s / V) • x = V⁻¹ • (s • x) := fun s x => by
      rw [smul_smul, div_eq_inv_mul]
    rw [e, e, e, e, ← smul_add, ← smul_add, ← smul_add, key, smul_smul, inv_mul_cancel₀ h.ne',
      one_smul]

/-- The relation between the signed volumes at a common edge. -/
theorem sv_relation (a b x y w z : E3) :
    sv a b y w * sv a b x z + sv a b w x * sv a b y z + sv a b x y * sv a b w z = 0 := by
  simp only [sv, triple, PiLp.sub_apply]; ring

/-- The volume of a simplex. -/
theorem volume_simplex (a b c d : E3) :
    volume.real (convexHull ℝ (range ![a, b, c, d])) = |sv a b c d| / 6 := by
  rw [tet_volume]
  congr 2
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, sv, triple]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, show (Fin.succ (2 : Fin 3)) = 3 from rfl]
  ring

/-! ### Nearly regular octahedra -/

/-- Coordinates of the vertices of the octahedron, without the factor `1/√2`. -/
def oz (i : Fin 3 × Bool) (k : Fin 3) : ℤ := if k = i.1 then (if i.2 then 1 else -1) else 0

/-- The determinant of three difference vectors in integer coordinates. -/
def dz (i j k l : Fin 3 × Bool) : ℤ :=
  (oz j 0 - oz i 0) * ((oz k 1 - oz i 1) * (oz l 2 - oz i 2) - (oz k 2 - oz i 2) * (oz l 1 - oz i 1))
  + (oz j 1 - oz i 1) * ((oz k 2 - oz i 2) * (oz l 0 - oz i 0)
    - (oz k 0 - oz i 0) * (oz l 2 - oz i 2))
  + (oz j 2 - oz i 2) * ((oz k 0 - oz i 0) * (oz l 1 - oz i 1)
    - (oz k 1 - oz i 1) * (oz l 0 - oz i 0))

theorem octQ_coord (i : Fin 3 × Bool) (k : Fin 3) : octQ i k = 1 / √2 * (oz i k : ℝ) := by
  rcases i with ⟨i, s⟩
  by_cases h : k = i <;> cases s <;> simp [octQ, oz, h]

theorem sv_octQ (i j k l : Fin 3 × Bool) :
    sv (octQ i) (octQ j) (octQ k) (octQ l) = √2 / 4 * (dz i j k l : ℝ) := by
  have h : (1 / √2 : ℝ) ^ 3 = √2 / 4 := by
    have h1 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  rw [← h]
  simp only [sv, triple, PiLp.sub_apply, octQ_coord, dz]
  push_cast
  ring

theorem norm_octQ_sub_le (i j : Fin 3 × Bool) : ‖octQ i - octQ j‖ ≤ 142 / 100 := by
  have h1 : ∀ i, ‖octQ i‖ ≤ 71 / 100 := fun i => by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [norm_octQ_sq]; norm_num
  refine (norm_sub_le _ _).trans ?_
  linarith [h1 i, h1 j]

/-- The determinant of three vectors is stable. -/
theorem abs_triple_sub_le' {a b c a' b' c' : E3} (ha : ‖a‖ ≤ 142 / 100) (hb : ‖b‖ ≤ 142 / 100)
    (hc : ‖c‖ ≤ 142 / 100) (ha' : ‖a' - a‖ ≤ 1 / 16) (hb' : ‖b' - b‖ ≤ 1 / 16)
    (hc' : ‖c' - c‖ ≤ 1 / 16) : |triple a' b' c' - triple a b c| ≤ 2 / 5 := by
  have e : triple a' b' c' - triple a b c
      = triple (a' - a) b' c' + triple a (b' - b) c' + triple a b (c' - c) := by
    simp only [triple, PiLp.sub_apply]; ring
  have hB : ‖b'‖ ≤ 149 / 100 := by
    have h := norm_add_le (b' - b) b
    rw [sub_add_cancel] at h; linarith
  have hC : ‖c'‖ ≤ 149 / 100 := by
    have h := norm_add_le (c' - c) c
    rw [sub_add_cancel] at h; linarith
  have key : ∀ x y z : E3, ∀ α β γ : ℝ, ‖x‖ ≤ α → ‖y‖ ≤ β → ‖z‖ ≤ γ →
      |triple x y z| ≤ α * β * γ := by
    intro x y z α β γ hx hy hz
    have hα := (norm_nonneg x).trans hx
    have hβ := (norm_nonneg y).trans hy
    exact (abs_triple_le x y z).trans (mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hα) hz
      (norm_nonneg _) (mul_nonneg hα hβ))
  have h3 := key _ _ _ _ _ _ ha' hB hC
  have h4 := key _ _ _ _ _ _ ha hb' hC
  have h5 := key _ _ _ _ _ _ ha hb hc'
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

variable {p : Fin 3 × Bool → E3}

theorem abs_sv_sub_le (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (i j k l : Fin 3 × Bool) :
    |sv (p i) (p j) (p k) (p l) - sv (octQ i) (octQ j) (octQ k) (octQ l)| ≤ 2 / 5 := by
  have hm : ∀ i j, ‖(p i - p j) - (octQ i - octQ j)‖ ≤ 1 / 16 := by
    intro i j
    have e : (p i - p j) - (octQ i - octQ j) = (p i - octQ i) - (p j - octQ j) := by abel
    have h1 := h i
    have h2 := h j
    rw [dist_eq_norm] at h1 h2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  exact abs_triple_sub_le' (norm_octQ_sub_le _ _) (norm_octQ_sub_le _ _) (norm_octQ_sub_le _ _)
    (hm _ _) (hm _ _) (hm _ _)

theorem half_sqrt_two : (7 / 10 : ℝ) ≤ √2 / 2 := by
  have : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- Positive orientations persist. -/
theorem sv_pos (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) {i j k l : Fin 3 × Bool}
    (hd : dz i j k l = 2) : 0 < sv (p i) (p j) (p k) (p l) := by
  have h1 := (abs_le.mp (abs_sv_sub_le h i j k l)).1
  rw [sv_octQ, hd] at h1
  push_cast at h1
  linarith [half_sqrt_two]

/-- Negative orientations persist. -/
theorem sv_neg (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) {i j k l : Fin 3 × Bool}
    (hd : dz i j k l = -2) : sv (p i) (p j) (p k) (p l) < 0 := by
  have h1 := (abs_le.mp (abs_sv_sub_le h i j k l)).2
  rw [sv_octQ, hd] at h1
  push_cast at h1
  linarith [half_sqrt_two]

/-- An affine function is nonnegative on a hull if it is so at the points. -/
theorem affine_nonneg {ι : Type*} {v : ι → E3} {n : E3} {t : ℝ} (h : ∀ i, 0 ≤ ⟪n, v i⟫_ℝ + t)
    {z : E3} (hz : z ∈ convexHull ℝ (range v)) : 0 ≤ ⟪n, z⟫_ℝ + t := by
  have hc : Convex ℝ {z : E3 | 0 ≤ ⟪n, z⟫_ℝ + t} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    have : a * ⟪n, x⟫_ℝ + b * ⟪n, y⟫_ℝ + t = a * (⟪n, x⟫_ℝ + t) + b * (⟪n, y⟫_ℝ + t) := by
      linear_combination (-t) * hab
    rw [this]
    positivity
  have hs : range v ⊆ {z : E3 | 0 ≤ ⟪n, z⟫_ℝ + t} := by
    rintro _ ⟨i, rfl⟩
    exact h i
  exact convexHull_min hs hc hz

/-- The sign with which a facet of the octahedron is oriented. -/
def facetSign (s : Fin 3 → Bool) : ℤ :=
  (if s 0 then 1 else -1) * (if s 1 then 1 else -1) * (if s 2 then 1 else -1)

theorem dz_facet : ∀ (s : Fin 3 → Bool) (m : Fin 3),
    dz (0, s 0) (1, s 1) (2, s 2) (m, !s m) = -2 * facetSign s := by decide

/-- The function that vanishes on the plane of a facet and is positive on the other vertices. -/
def facetFun (p : Fin 3 × Bool → E3) (s : Fin 3 → Bool) (z : E3) : ℝ :=
  -(facetSign s : ℝ) * sv (p (0, s 0)) (p (1, s 1)) (p (2, s 2)) z

theorem facetSign_cases (s : Fin 3 → Bool) : facetSign s = 1 ∨ facetSign s = -1 := by
  revert s; decide

theorem facetFun_affine (p : Fin 3 × Bool → E3) (s : Fin 3 → Bool) :
    ∃ (n : E3) (t : ℝ), ∀ z, facetFun p s z = ⟪n, z⟫_ℝ + t := by
  obtain ⟨n, t, hn⟩ := sv_affine (p (0, s 0)) (p (1, s 1)) (p (2, s 2))
  refine ⟨(-(facetSign s : ℝ)) • n, -(facetSign s : ℝ) * t, fun z => ?_⟩
  rw [facetFun, hn, real_inner_smul_left]; ring

theorem facetFun_zero (p : Fin 3 × Bool → E3) (s : Fin 3 → Bool) (m : Fin 3) :
    facetFun p s (p (m, s m)) = 0 := by
  rw [facetFun]
  fin_cases m
  · exact mul_eq_zero_of_right _ (sv_self_left _ _ _)
  · exact mul_eq_zero_of_right _ (sv_self_mid _ _ _)
  · exact mul_eq_zero_of_right _ (sv_self_right _ _ _)

theorem facetFun_pos (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (s : Fin 3 → Bool) (m : Fin 3) :
    0 < facetFun p s (p (m, !s m)) := by
  have h1 := dz_facet s m
  rw [facetFun]
  rcases facetSign_cases s with h2 | h2
  · rw [h2] at h1 ⊢
    have := sv_neg h (h1.trans (by norm_num))
    push_cast
    linarith
  · rw [h2] at h1 ⊢
    have := sv_pos h (h1.trans (by norm_num))
    push_cast
    linarith

/-- The hull lies on one side of each facet. -/
theorem facetFun_nonneg (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (s : Fin 3 → Bool) {z : E3}
    (hz : z ∈ convexHull ℝ (range p)) : 0 ≤ facetFun p s z := by
  obtain ⟨n, t, hn⟩ := facetFun_affine p s
  rw [hn]
  refine affine_nonneg (fun i => ?_) hz
  rw [← hn]
  rcases i with ⟨m, b⟩
  by_cases hb : b = s m
  · rw [hb, facetFun_zero]
  · have : b = !s m := by cases b <;> cases hs : s m <;> simp_all
    rw [this]
    exact (facetFun_pos h s m).le

/-! ### The four simplices around a diagonal -/

/-- The four vertices around the first diagonal, in cyclic order. -/
def ring4 (k : Fin 4) : Fin 3 × Bool := ![(1, true), (2, true), (1, false), (2, false)] k

/-- The four simplices that contain the first diagonal. -/
def wedge (p : Fin 3 × Bool → E3) (k : Fin 4) : Set E3 :=
  convexHull ℝ (range ![p (0, false), p (0, true), p (ring4 k), p (ring4 (k + 1))])

theorem dz_ring : ∀ k, dz (0, false) (0, true) (ring4 k) (ring4 (k + 1)) = 2 := by decide

/-- The signed volume at the first diagonal with one more vertex. -/
abbrev ax (p : Fin 3 × Bool → E3) (x z : E3) : ℝ := sv (p (0, false)) (p (0, true)) x z

/-- Every point of space lies in the sector between two consecutive vertices. -/
theorem exists_sector (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (z : E3) :
    ∃ k, 0 ≤ ax p (p (ring4 k)) z ∧ ax p (p (ring4 (k + 1))) z ≤ 0 := by
  by_contra! hno
  have hpos : ∀ k, 0 < ax p (p (ring4 k)) (p (ring4 (k + 1))) := fun k => sv_pos h (dz_ring k)
  have h01 := hpos 0
  have h12 := hpos 1
  have h23 := hpos 2
  have h30 := hpos 3
  have n0 := hno 0
  have n1 := hno 1
  have n2 := hno 2
  have n3 := hno 3
  norm_num at h01 h12 h23 h30 n0 n1 n2 n3
  have e30 : (3 : Fin 4) + 1 = 0 := rfl
  have r1 := sv_relation (p (0, false)) (p (0, true)) (p (ring4 0)) (p (ring4 1)) (p (ring4 2)) z
  have r2 := sv_relation (p (0, false)) (p (0, true)) (p (ring4 2)) (p (ring4 3)) (p (ring4 0)) z
  have r3 := sv_rotate (p (0, false)) (p (0, true)) (p (ring4 2)) (p (ring4 0))
  simp only [ax] at *
  rw [r3] at r2
  by_cases hs : ∃ k, 0 ≤ sv (p (0, false)) (p (0, true)) (p (ring4 k)) z
  · have hall : 0 < sv (p (0, false)) (p (0, true)) (p (ring4 0)) z
        ∧ 0 < sv (p (0, false)) (p (0, true)) (p (ring4 1)) z
        ∧ 0 < sv (p (0, false)) (p (0, true)) (p (ring4 2)) z
        ∧ 0 < sv (p (0, false)) (p (0, true)) (p (ring4 3)) z := by
      obtain ⟨k, hk⟩ := hs
      fin_cases k
      · have a1 := n0 hk; have a2 := n1 a1.le; have a3 := n2 a2.le; have a0 := n3 a3.le
        exact ⟨a0, a1, a2, a3⟩
      · have a2 := n1 hk; have a3 := n2 a2.le; have a0 := n3 a3.le; have a1 := n0 a0.le
        exact ⟨a0, a1, a2, a3⟩
      · have a3 := n2 hk; have a0 := n3 a3.le; have a1 := n0 a0.le; have a2 := n1 a1.le
        exact ⟨a0, a1, a2, a3⟩
      · have a0 := n3 hk; have a1 := n0 a0.le; have a2 := n1 a1.le; have a3 := n2 a2.le
        exact ⟨a0, a1, a2, a3⟩
    obtain ⟨a0, a1, a2, a3⟩ := hall
    rcases le_total 0 (sv (p (0, false)) (p (0, true)) (p (ring4 2)) (p (ring4 0))) with hc | hc
    · nlinarith [mul_pos h12 a0, mul_nonneg hc a1.le, mul_pos h01 a2]
    · nlinarith [mul_pos h30 a2, mul_nonneg (neg_nonneg.mpr hc) a3.le, mul_pos h23 a0]
  · push Not at hs
    have a0 := hs 0
    have a1 := hs 1
    have a2 := hs 2
    have a3 := hs 3
    rcases le_total 0 (sv (p (0, false)) (p (0, true)) (p (ring4 2)) (p (ring4 0))) with hc | hc
    · nlinarith [mul_pos h12 (neg_pos.mpr a0), mul_nonneg hc (neg_pos.mpr a1).le,
        mul_pos h01 (neg_pos.mpr a2)]
    · nlinarith [mul_pos h30 (neg_pos.mpr a2), mul_nonneg (neg_nonneg.mpr hc) (neg_pos.mpr a3).le,
        mul_pos h23 (neg_pos.mpr a0)]

/-- The facets that belong to the four simplices. -/
theorem facet_ring (p : Fin 3 × Bool → E3) (k : Fin 4) (z : E3) :
    ∃ s : Bool → Fin 3 → Bool,
      sv z (p (0, true)) (p (ring4 k)) (p (ring4 (k + 1))) = facetFun p (s true) z ∧
      sv (p (0, false)) z (p (ring4 k)) (p (ring4 (k + 1))) = facetFun p (s false) z := by
  refine ⟨fun b => ![b, ![true, false, false, true] k, ![true, true, false, false] k], ?_, ?_⟩ <;>
    fin_cases k <;>
    simp [ring4, facetFun, facetSign, sv, triple] <;> ring

/-- The hull is the union of the four simplices. -/
theorem hull_eq_iUnion (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) :
    convexHull ℝ (range p) = ⋃ k ∈ (Finset.univ : Finset (Fin 4)), wedge p k := by
  refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset fun k _ => convexHull_mono ?_)
  · obtain ⟨k, h1, h2⟩ := exists_sector h z
    obtain ⟨s, h3, h4⟩ := facet_ring p k z
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_univ _, mem_hull_of_sv (sv_pos h (dz_ring k)) ?_ ?_ ?_ h1⟩
    · rw [h3]; exact facetFun_nonneg h _ hz
    · rw [h4]; exact facetFun_nonneg h _ hz
    · rw [sv_rotate]; exact neg_nonneg.mpr h2
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact mem_range_self _

/-- Two hulls on different sides of a plane meet in a null set. -/
theorem volume_inter_eq_zero {v w : Fin 4 → E3} {n : E3} {t : ℝ} (hn : ∃ x, ⟪n, x⟫_ℝ + t ≠ 0)
    (hn' : ∃ x, ⟪n, x⟫_ℝ + t = 0)
    (h1 : ∀ i, ⟪n, v i⟫_ℝ + t ≤ 0) (h2 : ∀ i, 0 ≤ ⟪n, w i⟫_ℝ + t) :
    volume (convexHull ℝ (range v) ∩ convexHull ℝ (range w)) = 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hn
    obtain ⟨y, hy⟩ := hn'
    rw [inner_zero_left] at hx hy
    exact hx hy
  obtain ⟨y, hy⟩ := hn'
  let A : AffineSubspace ℝ E3 := AffineSubspace.mk' y (LinearMap.ker (innerSL ℝ n).toLinearMap)
  have hA : A ≠ ⊤ := by
    intro htop
    have h3 : y + n ∈ A := by rw [htop]; trivial
    rw [AffineSubspace.mem_mk'] at h3
    have h4 : ⟪n, (y + n) -ᵥ y⟫_ℝ = 0 := h3
    rw [vsub_eq_sub, add_sub_cancel_left] at h4
    exact hn0 (inner_self_eq_zero.mp h4)
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume A hA)
  rintro z ⟨hz1, hz2⟩
  have h3 := affine_nonneg h2 hz2
  have h4 := affine_nonneg (n := -n) (t := -t) (v := v) (fun i => by
    rw [inner_neg_left]; linarith [h1 i]) hz1
  rw [inner_neg_left] at h4
  rw [SetLike.mem_coe, AffineSubspace.mem_mk']
  change ⟪n, z -ᵥ y⟫_ℝ = 0
  rw [vsub_eq_sub, inner_sub_right]
  linarith

/-- A function that vanishes on the first diagonal; its plane contains the direction from the
vertex `m` to the vertex `i`. -/
def sep (p : Fin 3 × Bool → E3) (i m : Fin 3 × Bool) (z : E3) : ℝ :=
  triple (p (0, true) - p (0, false)) (p i - p m) (z - p (0, false))

/-- The separating function at the vertices of the octahedron, in integer coordinates. -/
def dsep (i m l : Fin 3 × Bool) : ℤ := dz (0, false) (0, true) i l - dz (0, false) (0, true) m l

theorem sep_affine (p : Fin 3 × Bool → E3) (i m : Fin 3 × Bool) :
    ∃ (n : E3) (t : ℝ), ∀ z, sep p i m z = ⟪n, z⟫_ℝ + t := by
  obtain ⟨n, t, hn⟩ := sv_affine (p (0, false)) (p (0, true)) (p i - p m + p (0, false))
  refine ⟨n, t, fun z => ?_⟩
  rw [← hn, sv, add_sub_cancel_right, sep]

theorem sep_low (p : Fin 3 × Bool → E3) (i m : Fin 3 × Bool) : sep p i m (p (0, false)) = 0 := by
  simp only [sep, triple, PiLp.sub_apply]; ring

theorem sep_high (p : Fin 3 × Bool → E3) (i m : Fin 3 × Bool) : sep p i m (p (0, true)) = 0 := by
  simp only [sep, triple, PiLp.sub_apply]; ring

/-- The separating function vanishes at a vertex of its plane. -/
theorem sep_zero (p : Fin 3 × Bool → E3) {i m l : Fin 3 × Bool}
    (h : (m = (0, false) ∧ l = i) ∨ (i = (0, false) ∧ l = m)) : sep p i m (p l) = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [sep, triple, PiLp.sub_apply]; ring

theorem abs_sep_sub_le (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (i m l : Fin 3 × Bool) :
    |sep p i m (p l) - √2 / 4 * (dsep i m l : ℝ)| ≤ 2 / 5 := by
  have hm : ∀ i j, ‖(p i - p j) - (octQ i - octQ j)‖ ≤ 1 / 16 := by
    intro i j
    have e : (p i - p j) - (octQ i - octQ j) = (p i - octQ i) - (p j - octQ j) := by abel
    have h1 := h i
    have h2 := h j
    rw [dist_eq_norm] at h1 h2
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have e : √2 / 4 * (dsep i m l : ℝ) = sep octQ i m (octQ l) := by
    have h1 := sv_octQ (0, false) (0, true) i l
    have h2 := sv_octQ (0, false) (0, true) m l
    rw [dsep, Int.cast_sub, mul_sub, ← h1, ← h2]
    simp only [sep, sv, triple, PiLp.sub_apply]
    ring
  rw [e]
  exact abs_triple_sub_le' (norm_octQ_sub_le _ _) (norm_octQ_sub_le _ _) (norm_octQ_sub_le _ _)
    (hm _ _) (hm _ _) (hm _ _)

/-- The separating function has the value `v` at the vertex `l`, or `l` lies in its plane. -/
def SepAt (v : ℤ) (i m l : Fin 3 × Bool) : Prop :=
  dsep i m l = v ∨ (m = (0, false) ∧ l = i) ∨ (i = (0, false) ∧ l = m)

instance (v : ℤ) (i m l : Fin 3 × Bool) : Decidable (SepAt v i m l) := by
  unfold SepAt; infer_instance

/-- Any two of the four simplices are separated by one of the functions `sep`. -/
theorem separation_table : ∀ j k : Fin 4, j ≠ k → ∃ i m : Fin 3 × Bool,
    SepAt (-2) i m (ring4 j) ∧ SepAt (-2) i m (ring4 (j + 1)) ∧
    SepAt 2 i m (ring4 k) ∧ SepAt 2 i m (ring4 (k + 1)) ∧ ∃ l, dsep i m l = 2 := by
  decide +kernel

/-- Different simplices meet in a null set. -/
theorem volume_wedge_inter (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) {j k : Fin 4} (hjk : j ≠ k) :
    volume (wedge p j ∩ wedge p k) = 0 := by
  obtain ⟨i, m, j1, j2, k1, k2, l, h3⟩ := separation_table j k hjk
  obtain ⟨n, t, hn⟩ := sep_affine p i m
  have hneg : ∀ l, dsep i m l = -2 → sep p i m (p l) ≤ 0 := fun l hl => by
    have := (abs_le.mp (abs_sep_sub_le h i m l)).2
    rw [hl] at this
    push_cast at this
    linarith [half_sqrt_two]
  have hpos : ∀ l, dsep i m l = 2 → 0 < sep p i m (p l) := fun l hl => by
    have := (abs_le.mp (abs_sep_sub_le h i m l)).1
    rw [hl] at this
    push_cast at this
    linarith [half_sqrt_two]
  have h1' : ∀ l, SepAt (-2) i m l → sep p i m (p l) ≤ 0 := fun l hl =>
    hl.elim (hneg _) fun h => (sep_zero p h).le
  have h2' : ∀ l, SepAt 2 i m l → 0 ≤ sep p i m (p l) := fun l hl =>
    hl.elim (fun h => (hpos _ h).le) fun h => (sep_zero p h).ge
  refine volume_inter_eq_zero (n := n) (t := t) ⟨p l, ?_⟩ ⟨p (0, false), ?_⟩ (fun a => ?_)
    fun a => ?_
  · rw [← hn]; exact (hpos l h3).ne'
  · rw [← hn, sep_low]
  · rw [← hn]
    fin_cases a
    · exact (sep_low p i m).le
    · exact (sep_high p i m).le
    · exact h1' _ j1
    · exact h1' _ j2
  · rw [← hn]
    fin_cases a
    · exact (sep_low p i m).ge
    · exact (sep_high p i m).ge
    · exact h2' _ k1
    · exact h2' _ k2

/-- The signed volumes of the four simplices add up to the determinant of the diagonals. -/
theorem sum_ring (p : Fin 3 × Bool → E3) :
    ∑ k, sv (p (0, false)) (p (0, true)) (p (ring4 k)) (p (ring4 (k + 1)))
      = triple (p (0, true) - p (0, false)) (p (1, true) - p (1, false))
        (p (2, true) - p (2, false)) := by
  rw [Fin.sum_univ_four]
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
  simp only [ring4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sv, triple,
    PiLp.sub_apply]
  ring

end OctVol

open OctVol

/-- The determinant of the three diagonals of an octahedron. -/
theorem det_diagonals (p : Fin 3 × Bool → E3) :
    Matrix.det (Matrix.of fun i j : Fin 3 => (p (i, true) - p (i, false)) j)
      = triple (p (0, true) - p (0, false)) (p (1, true) - p (1, false))
        (p (2, true) - p (2, false)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, triple]
  ring

variable {p : Fin 3 × Bool → E3}

/-- In a perturbed regular octahedron each of the eight facet planes has the other three vertices
strictly on one side. -/
theorem oct_facets (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) (s : Fin 3 → Bool) :
    ∃ (n : E3) (t : ℝ), (∀ m, ⟪n, p (m, s m)⟫_ℝ + t = 0) ∧ ∀ m, 0 < ⟪n, p (m, !s m)⟫_ℝ + t := by
  obtain ⟨n, t, hn⟩ := facetFun_affine p s
  exact ⟨n, t, fun m => by rw [← hn, facetFun_zero], fun m => by rw [← hn]; exact facetFun_pos h s m⟩

/-- The determinant of the three diagonals of a perturbed regular octahedron is positive. -/
theorem oct_det_pos (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) :
    0 < Matrix.det (Matrix.of fun i j : Fin 3 => (p (i, true) - p (i, false)) j) := by
  rw [det_diagonals, ← sum_ring]
  exact Finset.sum_pos (fun k _ => sv_pos h (dz_ring k)) Finset.univ_nonempty

/-- The volume of a perturbed regular octahedron is one sixth of the determinant of its three
diagonals. -/
theorem oct_volume (h : ∀ i, dist (p i) (octQ i) ≤ 1 / 32) : volume.real (convexHull ℝ (range p))
    = Matrix.det (Matrix.of fun i j : Fin 3 => (p (i, true) - p (i, false)) j) / 6 := by
  have hcl : ∀ k, IsCompact (wedge p k) := fun k =>
    (finite_range _).isCompact_convexHull (𝕜 := ℝ)
  rw [hull_eq_iUnion h, measureReal_biUnion_finset₀
    (fun j _ k _ hjk => volume_wedge_inter h hjk)
    (fun k _ => (hcl k).isClosed.measurableSet.nullMeasurableSet)
    (fun k _ => (hcl k).measure_ne_top), det_diagonals, ← sum_ring, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wedge, volume_simplex, abs_of_pos (sv_pos h (dz_ring k))]

end Crystal.Cells
