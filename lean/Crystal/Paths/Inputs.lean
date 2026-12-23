-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.InputsStar
public import Crystal.Paths.InputsStep
public import Crystal.Paths.InputsRigid
public import Crystal.Cells.Rigidity

/-! The rigidity of the cells at a label, the progress of contacts and the extension of star
congruences hold in both pure crystals, with constants that do not depend on the label or on the
spacings. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch
open Crystal.Cells (Skew)
open scoped InnerProductSpace

variable {q : Cr} {z : ℝ × ℝ}

/-! ### From the origin to all labels -/

/-- Rigidity of the cells at the origin gives rigidity at every label. -/
theorem rig_of_zero (hz : Adz q (1 / 1000) z) {τ CS : ℝ}
    (h : ∀ (φ : Ix → E3) (g₀ : E3 ≃ᵢ E3) (E : ℝ), 0 ≤ E →
      (∀ k, dsq3 q 0 k ≤ 6 → dist (φ k) (g₀ (pt q z k)) ≤ τ) →
      (∀ k l, dsq3 q 0 k ≤ 6 → dsq3 q 0 l ≤ 6 → dsq3 q k l = 3 →
        |dist (φ k) (φ l) - dist (pt q z k) (pt q z l)| ≤ E) →
      ∃ g : E3 ≃ᵢ E3, ∀ k, dsq3 q 0 k ≤ 6 → dist (φ k) (g (pt q z k)) ≤ CS * E) :
    Rig q z τ CS := by
  intro i φ g₀ E hE hnear hlen
  obtain ⟨T, hT, rfl⟩ := exists_sym_zero q i
  obtain ⟨A, hA⟩ := sym_isometry hz hT
  obtain ⟨g, hg⟩ := h (fun k => φ (T k)) (A.trans g₀) E hE
    (fun k hk => by
      rw [IsometryEquiv.trans_apply, hA]
      exact hnear _ (by rwa [dsq3_sym hT]))
    (fun k l hk hl hkl => by
      rw [← dist_sym hz hT k l]
      exact hlen _ _ (by rwa [dsq3_sym hT]) (by rwa [dsq3_sym hT]) (by rwa [dsq3_sym hT]))
  refine ⟨A.symm.trans g, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := T.surjective k
  rw [dsq3_sym hT] at hk
  rw [IsometryEquiv.trans_apply, ← hA, A.symm_apply_apply]
  exact hg k hk

/-- Infinitesimal rigidity of the cells at the origin gives the same at every label. -/
theorem rigInf_of_zero (hz : Adz q (1 / 1000) z) {CI : ℝ}
    (h : ∀ (u : Ix → E3) (M : ℝ), 0 ≤ M →
      (∀ k l, dsq3 q 0 k ≤ 6 → dsq3 q 0 l ≤ 6 → dsq3 q k l = 3 → |Lin q z u k l| ≤ M) →
      ∃ S, Skew S ∧ ∃ t, ∀ k, dsq3 q 0 k ≤ 6 → ‖u k - S (pt q z k) - t‖ ≤ CI * M) :
    RigInf q z CI := by
  intro i u M hM hu
  obtain ⟨T, hT, rfl⟩ := exists_sym_zero q i
  obtain ⟨A, hA⟩ := sym_isometry hz hT
  let R := A.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hR : ∀ p p', A p - A p' = R (p - p') := fun p p' =>
    (A.toRealAffineIsometryEquiv.map_vsub p p').symm
  obtain ⟨S, hS, t, hSt⟩ := h (fun k => R.symm (u (T k))) M hM fun k l hk hl hkl => by
    have e : Lin q z (fun k => R.symm (u (T k))) k l = Lin q z u (T k) (T l) := by
      simp only [Lin]
      rw [← hA, ← hA, hR, R.norm_map, ← map_sub, ← R.inner_map_map, R.apply_symm_apply]
    rw [e]
    exact hu _ _ (by rwa [dsq3_sym hT]) (by rwa [dsq3_sym hT]) (by rwa [dsq3_sym hT])
  let L : E3 →ₗ[ℝ] E3 := R.toLinearEquiv.toLinearMap ∘ₗ (S : E3 →ₗ[ℝ] E3)
    ∘ₗ R.symm.toLinearEquiv.toLinearMap
  have hL : ∀ p, L p = R (S (R.symm p)) := fun p => rfl
  let W : E3 →ᵃ[ℝ] E3 := L.toAffineMap + AffineMap.const ℝ E3 (R t - L (A 0))
  have hW : ∀ p, W p = L p + (R t - L (A 0)) := fun p => rfl
  refine ⟨W, fun p p' => ?_, fun k hk => ?_⟩
  · rw [hW, hW, add_sub_add_right_eq_sub, ← map_sub, hL]
    nth_rewrite 1 [← R.apply_symm_apply (p - p')]
    rw [R.inner_map_map, real_inner_comm]
    exact hS _
  · obtain ⟨k, rfl⟩ := T.surjective k
    rw [dsq3_sym hT] at hk
    have e : u (T k) - W (pt q z (T k)) = R (R.symm (u (T k)) - S (pt q z k) - t) := by
      have h1 : L (pt q z (T k)) - L (A 0) = R (S (pt q z k)) := by
        rw [← map_sub, ← hA, hR, sub_zero, hL, R.symm_apply_apply]
      rw [hW, map_sub, map_sub, R.apply_symm_apply, ← h1]
      abel
    rw [e, R.norm_map]
    exact hSt k hk

/-! ### The constants -/

/-- Uniform rigidity of the cells at every label, for spacings near `1`. -/
theorem exists_rig (q : Cr) : ∃ τ > 0, ∃ κ > 0, ∃ C > 0, ∀ z, Adz q (1 / 1000) z →
    |z.1 - 1| ≤ κ → |z.2 - 1| ≤ κ → Rig q z τ C ∧ RigInf q z C := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, hrig⟩ := Cells.rigidity (patch_infRigid q)
  obtain ⟨ε₂, hε₂, C₂, hC₂, hlin⟩ := Cells.linear_rigidity (patch_infRigid q)
  obtain ⟨κ, hκ, hnear⟩ := exists_near q (ε := min (ε₁ / 2) ε₂) (by positivity)
  refine ⟨ε₁ / 2, by positivity, κ, hκ, max C₁ (C₂ * 2), by positivity, fun z hz h1 h2 => ?_⟩
  have hn : ∀ k : patch q, dist (pt q z k) (pt q (1, 1) k) ≤ min (ε₁ / 2) ε₂ := fun k =>
    hnear z h1 h2 k (Finset.mem_filter.mp k.2).1
  constructor
  · refine rig_of_zero hz fun φ g₀ E hE hφ hlen => ?_
    have hs : ∀ k p, dist (g₀.symm (φ k)) p = dist (φ k) (g₀ p) := fun k p => by
      rw [← g₀.dist_eq, g₀.apply_symm_apply]
    obtain ⟨g, hg⟩ := hrig (fun k => g₀.symm (φ k)) (fun k => pt q z k)
      (fun k => by
        have h3 := dist_triangle (g₀.symm (φ k)) (pt q z k) (pt q (1, 1) k)
        have h4 := hφ k (mem_patch.mp k.2)
        have h5 := (hn k).trans (min_le_left _ _)
        rw [← hs] at h4
        linarith)
      (fun k => ((hn k).trans (min_le_left _ _)).trans (by linarith)) E hE
      (fun e he => by
        rw [g₀.symm.dist_eq]
        exact hlen _ _ (mem_patch.mp e.1.2) (mem_patch.mp e.2.2) he)
    refine ⟨g.trans g₀, fun k hk => ?_⟩
    rw [IsometryEquiv.trans_apply, ← hs]
    exact (hg ⟨k, mem_patch.mpr hk⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · refine rigInf_of_zero hz fun u M hM hu => ?_
    obtain ⟨S, hS, t, h⟩ := hlin (fun k => pt q z k) (fun k => (hn k).trans (min_le_right _ _))
      (fun k => u k) (2 * M) (by positivity) (fun e he => by
        have h3 := hu e.2 e.1 (mem_patch.mp e.2.2) (mem_patch.mp e.1.2)
          (by rw [dsq3_comm]; exact he)
        have h4 := (abs_le.mp (dist_contact hz he)).2
        have h5 := dist_lower hz (i := e.1.1) (k := e.2.1) (fun h => by
          have h6 : dsq3 q e.1 e.2 = 3 := he
          rw [h, dsq3_self] at h6
          norm_num at h6)
        rw [dist_eq_norm] at h4 h5
        rw [Lin, abs_div, abs_norm, div_le_iff₀ (by linarith)] at h3
        exact h3.trans (by nlinarith))
    refine ⟨S, hS, t, fun k hk => (h ⟨k, mem_patch.mpr hk⟩).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM

theorem Rig.mono {τ τ' C C' : ℝ} (h : Rig q z τ C) (hτ : τ' ≤ τ) (hC : C ≤ C') :
    Rig q z τ' C' := fun i φ g₀ E hE h1 h2 => by
  obtain ⟨g, hg⟩ := h i φ g₀ E hE (fun k hk => (h1 k hk).trans hτ) h2
  exact ⟨g, fun k hk => (hg k hk).trans (mul_le_mul_of_nonneg_right hC hE)⟩

theorem RigInf.mono {C C' : ℝ} (h : RigInf q z C) (hC : C ≤ C') : RigInf q z C' :=
  fun i u M hM h1 => by
    obtain ⟨W, hW, h2⟩ := h i u M hM h1
    exact ⟨W, hW, fun k hk => (h2 k hk).trans (mul_le_mul_of_nonneg_right hC hM)⟩

theorem Adz.mono {κ κ' : ℝ} (h : Adz q κ z) (hκ : κ ≤ κ') : Adz q κ' z :=
  ⟨h.1.trans hκ, h.2.1.trans hκ, h.2.2⟩

/-- The four properties of the pure crystals that enter the continuation of charts, with common
constants. -/
theorem inputs : ∃ τ κ CS CI : ℝ, 0 < τ ∧ τ ≤ 1 / 200 ∧ 0 < κ ∧ κ ≤ 1 / 1000 ∧ 1 ≤ CS ∧ 1 ≤ CI ∧
    (∀ q z, Adz q κ z → Rig q z τ CS ∧ RigInf q z CI ∧ Step q z) ∧ ∀ q, StarExt q := by
  choose τ hτ κ hκ C hC hrig using exists_rig
  choose κ' hκ' hstep using exists_step
  let κ₀ := min (1 / 1000) (min (min (κ .F) (κ .H)) (min (κ' .F) (κ' .H)))
  have hκ₀ : ∀ q, κ₀ ≤ κ q ∧ κ₀ ≤ κ' q := fun q => by cases q <;> simp [κ₀]
  have hτ₀ : ∀ q, min (1 / 200) (min (τ .F) (τ .H)) ≤ τ q := fun q => by cases q <;> simp
  have hC₀ : ∀ q, C q ≤ max 1 (max (C .F) (C .H)) := fun q => by cases q <;> simp
  refine ⟨min (1 / 200) (min (τ .F) (τ .H)), κ₀, max 1 (max (C .F) (C .H)),
    max 1 (max (C .F) (C .H)), ?_, min_le_left _ _, ?_, min_le_left _ _, le_max_left _ _,
    le_max_left _ _, fun q z hz => ?_, starExt⟩
  · exact lt_min (by norm_num) (lt_min (hτ _) (hτ _))
  · exact lt_min (by norm_num) (lt_min (lt_min (hκ _) (hκ _)) (lt_min (hκ' _) (hκ' _)))
  · have hz' : Adz q (1 / 1000) z := hz.mono (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hrig q z hz' (hz.1.trans (hκ₀ q).1) (hz.2.1.trans (hκ₀ q).1)
    exact ⟨h1.mono (hτ₀ q) (hC₀ q), h2.mono (hC₀ q),
      hstep q z hz' (hz.1.trans (hκ₀ q).2) (hz.2.1.trans (hκ₀ q).2)⟩

end Crystal.Paths
