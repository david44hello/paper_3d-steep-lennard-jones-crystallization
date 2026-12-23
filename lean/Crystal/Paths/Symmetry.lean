-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.LabelGeometry
public import Crystal.Geo.TwoIsometries

/-! The space group acting on labels: it preserves distances, contacts and graph balls, and it acts
freely on regular tetrahedra. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {i j k l : Ix} {π π' : Equiv.Perm Ix}

/-- An element of the space group is induced by an isometry. -/
theorem sym_isometry (hz : Adz q (1 / 1000) z) (hπ : π ∈ Sym q) :
    ∃ A : E3 ≃ᵢ E3, ∀ k, A (pt q z k) = pt q z (π k) :=
  hπ z (adz_bounds hz).1 (adz_bounds hz).2.1 hz.2.2

theorem dist_sym (hz : Adz q (1 / 1000) z) (hπ : π ∈ Sym q) (k l : Ix) :
    dist (pt q z (π k)) (pt q z (π l)) = dist (pt q z k) (pt q z l) := by
  obtain ⟨A, hA⟩ := sym_isometry hz hπ
  rw [← hA, ← hA, A.dist_eq]

/-- The space group preserves the integer form. -/
theorem dsq3_sym (hπ : π ∈ Sym q) (k l : Ix) : dsq3 q (π k) (π l) = dsq3 q k l := by
  have h := dist_sym (adz_one q (by norm_num)) hπ k l
  have h1 := dist_sq_one q (π k) (π l)
  rw [h, dist_sq_one] at h1
  have h2 : (dsq3 q (π k) (π l) : ℝ) = dsq3 q k l := by linarith
  exact_mod_cast h2

theorem mem_star_sym (hπ : π ∈ Sym q) : π k ∈ star q (π i) ↔ k ∈ star q i := by
  rw [mem_star, mem_star, dsq3_sym hπ]

theorem map_mem_B (hπ : π ∈ Sym q) {n : ℕ} (h : k ∈ B q i n) : π k ∈ B q (π i) n := by
  induction n generalizing k with
  | zero => rw [mem_B_zero] at h ⊢; rw [h]
  | succ n ih =>
    obtain ⟨j, hj, hk⟩ := mem_B_succ.mp h
    exact mem_B_succ.mpr ⟨π j, ih hj, (mem_star_sym hπ).mpr hk⟩

/-- The space group maps graph balls to graph balls. -/
theorem mem_B_sym (hπ : π ∈ Sym q) {n : ℕ} : π k ∈ B q (π i) n ↔ k ∈ B q i n := by
  refine ⟨fun h => ?_, map_mem_B hπ⟩
  have := map_mem_B (inv_mem hπ) h
  rwa [show π⁻¹ (π k) = k from π.symm_apply_apply k,
    show π⁻¹ (π i) = i from π.symm_apply_apply i] at this

/-- Four labels that are pairwise in contact form a nearly regular tetrahedron. -/
theorem nearTet (hz : Adz q (1 / 1000) z) {i j s t : Ix} (hij : dsq3 q i j = 3)
    (his : dsq3 q i s = 3) (hit : dsq3 q i t = 3) (hjs : dsq3 q j s = 3) (hjt : dsq3 q j t = 3)
    (hst : dsq3 q s t = 3) : Geo.NearTet ![pt q z i, pt q z j, pt q z s, pt q z t] := by
  have key : ∀ k l, dsq3 q k l = 3 → |‖pt q z k - pt q z l‖ - 1| ≤ 1 / 100 := fun k l h => by
    rw [← dist_eq_norm]
    exact (dist_contact hz h).trans (by norm_num)
  have key' : ∀ k l, dsq3 q k l = 3 → |‖pt q z l - pt q z k‖ - 1| ≤ 1 / 100 := fun k l h =>
    key l k (by rwa [dsq3_comm])
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd rfl hab
      | exact key _ _ ‹_›
      | exact key' _ _ ‹_›

/-- An element of the space group that fixes a regular tetrahedron is trivial. -/
theorem sym_eq_one (hπ : π ∈ Sym q) {i j s t : Ix} (hij : dsq3 q i j = 3)
    (his : dsq3 q i s = 3) (hit : dsq3 q i t = 3) (hjs : dsq3 q j s = 3) (hjt : dsq3 q j t = 3)
    (hst : dsq3 q s t = 3) (fi : π i = i) (fj : π j = j) (fs : π s = s) (ft : π t = t) :
    π = 1 := by
  have hz : Adz q (1 / 1000) (1, 1) := adz_one q (by norm_num)
  obtain ⟨A, hA⟩ := sym_isometry hz hπ
  have hAr : A = IsometryEquiv.refl E3 := by
    refine Geo.isometry_ext4 (nearTet hz hij his hit hjs hjt hst) _ _ fun a => ?_
    fin_cases a
    · exact (hA i).trans (by rw [fi]; rfl)
    · exact (hA j).trans (by rw [fj]; rfl)
    · exact (hA s).trans (by rw [fs]; rfl)
    · exact (hA t).trans (by rw [ft]; rfl)
  ext1 k
  refine pt_injective hz ?_
  rw [← hA, hAr]
  rfl

/-- Two elements of the space group that agree on a star are equal. -/
theorem sym_ext_star (hπ : π ∈ Sym q) (hπ' : π' ∈ Sym q) (h : ∀ k ∈ star q i, π k = π' k) :
    π = π' := by
  obtain ⟨j, hj⟩ := exists_contact q i
  obtain ⟨s, t, his, hit, hjs, hjt, hst⟩ := tetra hj
  have fix : ∀ k, dsq3 q i k ≤ 3 → (π'⁻¹ * π) k = k := fun k hk => by
    rw [Equiv.Perm.mul_apply, h k (mem_star.mpr hk)]
    exact π'.symm_apply_apply k
  have := sym_eq_one (mul_mem (inv_mem hπ') hπ) hj his hit hjs hjt hst
    (fix i (by simp)) (fix j hj.le) (fix s his.le) (fix t hit.le)
  exact (inv_mul_eq_one.mp this).symm

/-! ### First variations -/

/-- The first variation of a length does not depend on the order of the two labels. -/
theorem Lin_comm (q : Cr) (z : ℝ × ℝ) (u : Ix → E3) (k l : Ix) :
    Lin q z u k l = Lin q z u l k := by
  rw [Lin, Lin, ← neg_sub (pt q z k), ← neg_sub (u k), inner_neg_neg, norm_neg]

/-- A displacement field can be moved by an element of the space group without changing first
variations. -/
theorem Lin_transport (hz : Adz q (1 / 1000) z) (hπ : π ∈ Sym q) (u : Ix → E3) :
    ∃ v : Ix → E3, ∀ k l, Lin q z v (π k) (π l) = Lin q z u k l := by
  obtain ⟨A, hA⟩ := sym_isometry hz hπ
  let R := A.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hR : ∀ p p', A p - A p' = R (p - p') := fun p p' =>
    (A.toRealAffineIsometryEquiv.map_vsub p p').symm
  refine ⟨fun m => R (u (π.symm m)), fun k l => ?_⟩
  simp only [Lin, Equiv.symm_apply_apply]
  rw [← hA, ← hA, hR, ← map_sub, R.inner_map_map, R.norm_map]

/-- Ordered contacts inside a graph ball. -/
theorem mem_EP {x : Ix} {r : ℕ} {e : Ix × Ix} :
    e ∈ EP q x r ↔ (e.1 ∈ B q x r ∧ e.2 ∈ B q x r) ∧ dsq3 q e.1 e.2 = 3 := by
  simp [EP]

theorem swap_mem_EP {x : Ix} {r : ℕ} : (l, k) ∈ EP q x r ↔ (k, l) ∈ EP q x r := by
  simp only [mem_EP, dsq3_comm q l k, and_comm (a := l ∈ B q x r)]

/-- The space group maps the contacts of a graph ball to those of the image ball. -/
theorem mem_EP_sym (hπ : π ∈ Sym q) {x : Ix} {r : ℕ} :
    (π k, π l) ∈ EP q (π x) r ↔ (k, l) ∈ EP q x r := by
  simp only [mem_EP, mem_B_sym hπ, dsq3_sym hπ]

end Crystal.Paths
