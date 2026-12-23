-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.InputsSym
public import Crystal.Cells.Glue
public import Crystal.Cells.CellRigid

/-! The eight tetrahedra and six octahedra at one label of a pure crystal form an infinitesimally
rigid framework. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch
open Crystal.Cells (Skew InfRigid)
open scoped InnerProductSpace

variable {q : Cr} {u : Ix → E3} {S : E3 →L[ℝ] E3} {t : E3}

/-! ### An octahedron given by its distances -/

/-- The squared distance of twice the midpoints of two segments. -/
theorem norm_midpoints_sq (a a' b b' : E3) : ‖a + a' - (b + b')‖ ^ 2
    = dist a b ^ 2 + dist a b' ^ 2 + dist a' b ^ 2 + dist a' b' ^ 2 - dist a a' ^ 2
      - dist b b' ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.dist_eq,
    Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- The inner product of two segments in terms of distances. -/
theorem inner_segments (a a' b b' : E3) : ⟪a - a', b - b'⟫_ℝ
    = (dist a b' ^ 2 + dist a' b ^ 2 - dist a b ^ 2 - dist a' b' ^ 2) / 2 := by
  simp only [EuclideanSpace.dist_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, Real.dist_eq,
    sq_abs, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

/-! ### Cells at the origin -/

/-- The velocities `u` change no contact length of the patch at the origin. -/
def Null (q : Cr) (u : Ix → E3) : Prop := ∀ k l, dsq3 q 0 k ≤ 6 → dsq3 q 0 l ≤ 6 →
  dsq3 q k l = 3 → ⟪pt q (1, 1) k - pt q (1, 1) l, u k - u l⟫_ℝ = 0

/-- Four labels of the patch that are pairwise in contact. -/
def IsT (q : Cr) (v : Fin 4 → Ix) : Prop :=
  (∀ i, dsq3 q 0 (v i) ≤ 6) ∧ ∀ i j, i ≠ j → dsq3 q (v i) (v j) = 3

/-- Six labels of the patch that form an octahedron. -/
def IsO (q : Cr) (v : Fin 3 × Bool → Ix) : Prop :=
  (∀ i, dsq3 q 0 (v i) ≤ 6) ∧ (∀ i j, i.1 ≠ j.1 → dsq3 q (v i) (v j) = 3) ∧
    ∀ i, dsq3 q (v (i, true)) (v (i, false)) = 6

instance (q : Cr) (v : Fin 4 → Ix) : Decidable (IsT q v) := by unfold IsT; infer_instance
instance (q : Cr) (v : Fin 3 × Bool → Ix) : Decidable (IsO q v) := by unfold IsO; infer_instance

/-- An octahedron as three pairs of opposite vertices. -/
def oc (x x' y y' w w' : Ix) (i : Fin 3 × Bool) : Ix :=
  if i.2 then ![x, y, w] i.1 else ![x', y', w'] i.1

theorem dist_one_of_contact {k l : Ix} (h : dsq3 q k l = 3) :
    dist (pt q (1, 1) k) (pt q (1, 1) l) = 1 := by
  refine (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [dist_sq_one, h]; norm_num

/-- On a tetrahedron the velocities are rigid. -/
theorem tet_motion (hu : Null q u) {v : Fin 4 → Ix} (hv : IsT q v) :
    ∃ S, Skew S ∧ ∃ t, ∀ i, u (v i) = S (pt q (1, 1) (v i)) + t :=
  Cells.tet_rigid (q := fun i => pt q (1, 1) (v i))
    (Cells.affineIndependent_of_unit_tet fun i j h => dist_one_of_contact (hv.2 i j h))
    (fun i => u (v i)) fun _ he => hu _ _ (hv.1 _) (hv.1 _) (hv.2 _ _ he)

/-- On an octahedron the velocities are rigid. -/
theorem oct_motion (hu : Null q u) {v : Fin 3 × Bool → Ix} (hv : IsO q v) :
    ∃ S, Skew S ∧ ∃ t, ∀ i, u (v i) = S (pt q (1, 1) (v i)) + t := by
  obtain ⟨h1, h2, h3⟩ := hv
  let x : Fin 3 × Bool → E3 := fun i => pt q (1, 1) (v i)
  have d1 : ∀ i j, i.1 ≠ j.1 → dist (x i) (x j) = 1 := fun i j h => dist_one_of_contact (h2 i j h)
  have d2 : ∀ i, dist (x (i, true)) (x (i, false)) ^ 2 = 2 := fun i => by
    rw [dist_sq_one, h3]; norm_num
  let a : Fin 3 → E3 := fun i => (1 / 2 : ℝ) • (x (i, true) - x (i, false))
  let c : E3 := (1 / 2 : ℝ) • (x (0, true) + x (0, false))
  have hmid : ∀ i, x (i, true) + x (i, false) = x (0, true) + x (0, false) := fun i => by
    by_cases hi : i = 0
    · rw [hi]
    · have h4 := norm_midpoints_sq (x (i, true)) (x (i, false)) (x (0, true)) (x (0, false))
      rw [d1 _ _ hi, d1 _ _ hi, d1 _ _ hi, d1 _ _ hi, d2, d2] at h4
      norm_num at h4
      exact sub_eq_zero.mp h4
  have hx : ∀ i, x i = c + (if i.2 then a i.1 else -a i.1) := by
    rintro ⟨i, s⟩
    have h4 := hmid i
    cases s
    · simp only [c, a, ← h4, Bool.false_eq_true, ite_false]; module
    · simp only [c, a, ← h4, ite_true]; module
  have ha0 : ∀ i, a i ≠ 0 := fun i h => by
    have h4 : x (i, true) - x (i, false) = 0 := by simpa [a] using h
    have h5 := d2 i
    rw [dist_eq_norm, h4, norm_zero] at h5
    norm_num at h5
  have hao : Pairwise fun i j => ⟪a i, a j⟫_ℝ = 0 := fun i j hij => by
    simp only [a]
    rw [real_inner_smul_left, real_inner_smul_right, inner_segments, d1 _ _ hij, d1 _ _ hij,
      d1 _ _ hij, d1 _ _ hij]
    norm_num
  obtain ⟨S, hS, t, ht⟩ := Cells.oct_rigid c ha0 hao (fun i => u (v i)) fun e he => by
    simp only [← hx]
    exact hu _ _ (h1 _) (h1 _) (h2 _ _ he)
  exact ⟨S, hS, t, fun i => (ht i).trans (by rw [show pt q (1, 1) (v i) = _ from hx i])⟩

/-- A rigid velocity on a tetrahedron is determined by its values on one face. -/
theorem tet_step (hu : Null q u) (hS : Skew S) {a b c d : Ix} (hv : IsT q ![a, b, c, d])
    (ha : u a = S (pt q (1, 1) a) + t) (hb : u b = S (pt q (1, 1) b) + t)
    (hc : u c = S (pt q (1, 1) c) + t) : u d = S (pt q (1, 1) d) + t := by
  obtain ⟨S', hS', t', h⟩ := tet_motion hu hv
  obtain ⟨rfl, rfl⟩ := Cells.rigid_velocity_unique hS hS'
    (Cells.affineIndependent_of_unit_triangle (dist_one_of_contact (hv.2 0 1 (by decide)))
      (dist_one_of_contact (hv.2 0 2 (by decide))) (dist_one_of_contact (hv.2 1 2 (by decide))))
    (ha.symm.trans (h 0)) (hb.symm.trans (h 1)) (hc.symm.trans (h 2))
  exact h 3

/-- A rigid velocity on an octahedron is determined by its values on one face. -/
theorem oct_step (hu : Null q u) (hS : Skew S) {x x' y y' w w' : Ix}
    (hv : IsO q (oc x x' y y' w w')) (hx : u x = S (pt q (1, 1) x) + t)
    (hy : u y = S (pt q (1, 1) y) + t) (hw : u w = S (pt q (1, 1) w) + t) :
    u x' = S (pt q (1, 1) x') + t ∧ u y' = S (pt q (1, 1) y') + t ∧
      u w' = S (pt q (1, 1) w') + t := by
  obtain ⟨S', hS', t', h⟩ := oct_motion hu hv
  obtain ⟨rfl, rfl⟩ := Cells.rigid_velocity_unique hS hS'
    (Cells.affineIndependent_of_unit_triangle
      (dist_one_of_contact (hv.2.1 (0, true) (1, true) (by decide)))
      (dist_one_of_contact (hv.2.1 (0, true) (2, true) (by decide)))
      (dist_one_of_contact (hv.2.1 (1, true) (2, true) (by decide))))
    (hx.symm.trans (h (0, true))) (hy.symm.trans (h (1, true))) (hw.symm.trans (h (2, true)))
  exact ⟨h (0, false), h (1, false), h (2, false)⟩

/-! ### The patch at the origin -/

/-- The labels of the cubic patch. -/
theorem cover_F : ∀ k ∈ nearBox, dsq3 .F 0 k ≤ 6 → k ∈ ([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (-1, 0, 0), (0, -1, 0), (0, 0, -1), (1, -1, 0), (-1, 1, 0), (1, 0, -1), (-1, 0, 1), (0, 1, -1),
    (0, -1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, -1, -1)] :
    List Ix) := by decide +kernel

/-- The labels of the hexagonal patch. -/
theorem cover_H : ∀ k ∈ nearBox, dsq3 .H 0 k ≤ 6 → k ∈ ([(0, 0, 0), (1, 0, 0), (0, 1, 0),
    (-1, 0, 0), (0, -1, 0), (1, -1, 0), (-1, 1, 0), (0, 0, 1), (-1, 0, 1), (0, -1, 1), (-1, -1, 1),
    (1, -1, 1), (-1, 1, 1), (0, 0, -1), (-1, 0, -1), (0, -1, -1), (-1, -1, -1), (1, -1, -1),
    (-1, 1, -1)] : List Ix) := by decide +kernel

/-- The cells at the origin are infinitesimally rigid together. -/
theorem patch_motion (q : Cr) (hu : Null q u) : ∃ S, Skew S ∧ ∃ t, ∀ k, dsq3 q 0 k ≤ 6 →
    u k = S (pt q (1, 1) k) + t := by
  obtain ⟨S, hS, t, h⟩ := tet_motion hu (v := ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)])
    (by cases q <;> decide +kernel)
  have k0 := h 0
  have k1 := h 1
  have k2 := h 2
  have k3 := h 3
  simp only [Matrix.cons_val] at k0 k1 k2 k3
  refine ⟨S, hS, t, fun k hk => ?_⟩
  have hk' := near_zero hk
  cases q
  · obtain ⟨a1, a2, a3⟩ := oct_step (x' := (1, 1, -1)) (y' := (0, 1, -1)) (w' := (1, 0, -1)) hu hS
      (by decide +kernel) k0 k1 k2
    obtain ⟨b1, b2, b3⟩ := oct_step (x' := (1, -1, 1)) (y' := (0, -1, 1)) (w' := (1, -1, 0)) hu hS
      (by decide +kernel) k0 k1 k3
    obtain ⟨c1, c2, c3⟩ := oct_step (x' := (-1, 1, 1)) (y' := (-1, 0, 1)) (w' := (-1, 1, 0)) hu hS
      (by decide +kernel) k0 k2 k3
    have m1 := tet_step (d := (-1, 0, 0)) hu hS (by decide +kernel) k0 c3 c2
    have m2 := tet_step (d := (0, -1, 0)) hu hS (by decide +kernel) k0 b3 b2
    have m3 := tet_step (d := (0, 0, -1)) hu hS (by decide +kernel) k0 a3 a2
    obtain ⟨d1, -, -⟩ := oct_step (x' := (-1, -1, 1)) (y' := (0, -1, 1)) (w' := (-1, 0, 1)) hu hS
      (by decide +kernel) k0 m1 m2
    obtain ⟨d2, -, -⟩ := oct_step (x' := (-1, 1, -1)) (y' := (0, 1, -1)) (w' := (-1, 1, 0)) hu hS
      (by decide +kernel) k0 m1 m3
    obtain ⟨d3, -, -⟩ := oct_step (x' := (1, -1, -1)) (y' := (1, 0, -1)) (w' := (1, -1, 0)) hu hS
      (by decide +kernel) k0 m2 m3
    have hc := cover_F k hk' hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨a1, a2, a3⟩ := oct_step (x' := (-1, 1, 1)) (y' := (-1, 0, 1)) (w' := (-1, 1, 0)) hu hS
      (by decide +kernel) k0 k2 k3
    obtain ⟨b1, b2, b3⟩ := oct_step (x' := (1, -1, 1)) (y' := (0, -1, 1)) (w' := (1, -1, 0)) hu hS
      (by decide +kernel) k0 k1 k3
    have m1 := tet_step (d := (-1, 0, 0)) hu hS (by decide +kernel) k0 a3 a2
    have m2 := tet_step (d := (0, -1, 0)) hu hS (by decide +kernel) k0 b3 b2
    obtain ⟨c1, -, -⟩ := oct_step (x' := (-1, -1, 1)) (y' := (0, -1, 1)) (w' := (-1, 0, 1)) hu hS
      (by decide +kernel) k0 m1 m2
    have m3 := tet_step (d := (0, 0, -1)) hu hS (by decide +kernel) k0 k1 k2
    obtain ⟨d1, d2, -⟩ := oct_step (x' := (-1, 1, -1)) (y' := (-1, 0, -1)) (w' := (-1, 1, 0)) hu hS
      (by decide +kernel) k0 k2 m3
    obtain ⟨e1, e2, -⟩ := oct_step (x' := (1, -1, -1)) (y' := (0, -1, -1)) (w' := (1, -1, 0)) hu hS
      (by decide +kernel) k0 k1 m3
    obtain ⟨f1, -, -⟩ := oct_step (x' := (-1, -1, -1)) (y' := (0, -1, -1)) (w' := (-1, 0, -1)) hu hS
      (by decide +kernel) k0 m1 m2
    have hc := cover_H k hk' hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The labels of the patch at the origin. -/
def patch (q : Cr) : Finset Ix := nearBox.filter (dsq3 q 0 · ≤ 6)

theorem mem_patch {k : Ix} : k ∈ patch q ↔ dsq3 q 0 k ≤ 6 := by
  simp only [patch, Finset.mem_filter, and_iff_right_iff_imp]
  exact near_zero

/-- The contacts inside the patch. -/
def patchEdges (q : Cr) : Set (patch q × patch q) := {e | dsq3 q e.1 e.2 = 3}

/-- The patch at the origin of the unit crystal is infinitesimally rigid for its contacts. -/
theorem patch_infRigid (q : Cr) :
    InfRigid (patchEdges q) (fun k : patch q => pt q (1, 1) k) := by
  classical
  intro u hu
  let u' : Ix → E3 := fun k => if hk : k ∈ patch q then u ⟨k, hk⟩ else 0
  have hu' : ∀ k (hk : k ∈ patch q), u' k = u ⟨k, hk⟩ := fun k hk => dite_eq_left hk
  obtain ⟨S, hS, t, h⟩ := patch_motion (u := u') q fun k l hk hl hkl => by
    rw [hu' k (mem_patch.mpr hk), hu' l (mem_patch.mpr hl)]
    exact hu (⟨k, mem_patch.mpr hk⟩, ⟨l, mem_patch.mpr hl⟩) hkl
  exact ⟨S, hS, t, fun k => (hu' k k.2).symm.trans (h k (mem_patch.mp k.2))⟩

end Crystal.Paths
