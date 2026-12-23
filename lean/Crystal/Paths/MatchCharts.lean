-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.Symmetry

/-! Charts are transported by the space group, and two charts with a common centre differ by
exactly one element of it. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS E : ℝ} {X : Set E3} {a b k l : Ix} {φ ψ : Ix → E3}

/-- Distances of points within `τ` of a rigid copy of the crystal are within `2 τ` of the distances
in the crystal. -/
theorem dist_near {g : E3 ≃ᵢ E3} (hk : dist (φ k) (g (pt q z k)) ≤ τ)
    (hl : dist (φ l) (g (pt q z l)) ≤ τ) :
    |dist (φ k) (φ l) - dist (pt q z k) (pt q z l)| ≤ 2 * τ := by
  rw [← g.dist_eq (pt q z k)]
  have h1 := dist_triangle4 (φ k) (g (pt q z k)) (g (pt q z l)) (φ l)
  have h2 := dist_triangle4 (g (pt q z k)) (φ k) (φ l) (g (pt q z l))
  rw [dist_comm (g (pt q z l))] at h1
  rw [dist_comm (g (pt q z k)) (φ k)] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The space group carries charts to charts. -/
theorem IsChart.transport (hz : Adz q (1 / 1000) z) (hφ : IsChart q z X τ E a φ)
    {π : Equiv.Perm Ix} (hπ : π ∈ Sym q) (hab : π b = a) :
    IsChart q z X τ E b (fun k => φ (π k)) := by
  have hd : ∀ k, dsq3 q a (π k) = dsq3 q b k := fun k => by rw [← hab, dsq3_sym hπ]
  refine ⟨fun k hk => hφ.mem _ (by rwa [hd]), ?_, fun y hy hya => ?_, fun k l hk hl hkl => ?_⟩
  · obtain ⟨g, hg⟩ := hφ.near
    obtain ⟨A, hA⟩ := sym_isometry hz hπ
    refine ⟨A.trans g, fun k hk => ?_⟩
    rw [IsometryEquiv.trans_apply, hA]
    exact hg _ (by rwa [hd])
  · obtain ⟨k, hk, rfl⟩ := hφ.onto y hy (by rwa [← hab])
    refine ⟨π.symm k, ?_, by rw [π.apply_symm_apply]⟩
    rwa [← mem_star_sym hπ, π.apply_symm_apply, hab]
  · rw [← dist_sym hz hπ k l]
    exact hφ.strain _ _ (by rwa [hd]) (by rwa [hd]) (by rwa [dsq3_sym hπ])

/-- Images of different labels in a chart are at distance at least `0.985`. -/
theorem IsChart.separated (hz : Adz q (1 / 1000) z) (ht : τ ≤ 1 / 200)
    (hφ : IsChart q z X τ E a φ) (hk : dsq3 q a k ≤ 12) (hl : dsq3 q a l ≤ 12) (hkl : k ≠ l) :
    985 / 1000 ≤ dist (φ k) (φ l) := by
  obtain ⟨g, hg⟩ := hφ.near
  linarith [(abs_le.mp (dist_near (hg k hk) (hg l hl))).1, dist_lower hz hkl]

/-- A chart is injective on its domain. -/
theorem IsChart.injOn (hz : Adz q (1 / 1000) z) (ht : τ ≤ 1 / 200)
    (hφ : IsChart q z X τ E a φ) : InjOn φ {k | dsq3 q a k ≤ 12} := fun k hk l hl h => by
  by_contra hne
  have := hφ.separated hz ht hk hl hne
  rw [h, dist_self] at this
  norm_num at this

/-- Contacts of the centre of a chart have actual distance at most `1.015` from it. -/
theorem IsChart.dist_star (hz : Adz q (1 / 1000) z) (ht : τ ≤ 1 / 200)
    (hφ : IsChart q z X τ E a φ) (hk : k ∈ star q a) : dist (φ k) (φ a) ≤ 1015 / 1000 := by
  obtain ⟨g, hg⟩ := hφ.near
  have hk' := mem_star.mp hk
  have h1 := dist_near (hg k (hk'.trans (by norm_num))) (hg a (by simp))
  have h2 := Paths.dist_star hz hk'
  rw [dist_comm] at h2
  linarith [(abs_le.mp h1).2]

/-- A map of one star into `X` that is close to a rigid copy differs from a chart with the same
centre by exactly one element of the space group. -/
theorem star_match (hc : Ctx q z τ CS) (hφ : IsChart q z X τ E a φ)
    (hm : ∀ k ∈ star q b, ψ k ∈ X)
    (hn : ∃ g : E3 ≃ᵢ E3, ∀ k ∈ star q b, dist (ψ k) (g (pt q z k)) ≤ τ) (h : ψ b = φ a) :
    ∃! π : Equiv.Perm Ix, π ∈ Sym q ∧ π b = a ∧ ∀ k ∈ star q b, ψ k = φ (π k) := by
  obtain ⟨g, hg⟩ := hn
  obtain ⟨g', hg'⟩ := hφ.near
  have hinj := hφ.injOn hc.adm hc.t1
  have star12 : ∀ {a k}, k ∈ star q a → dsq3 q a k ≤ 12 := fun hk =>
    (mem_star.mp hk).trans (by norm_num)
  have hex : ∀ k, ∃ k', k ∈ star q b → k' ∈ star q a ∧ φ k' = ψ k := fun k => by
    by_cases hk : k ∈ star q b
    · have h1 := dist_near (hg k hk) (hg b (self_mem_star q b))
      have h2 := Paths.dist_star hc.adm (mem_star.mp hk)
      rw [dist_comm] at h2
      obtain ⟨k', hk', e⟩ := hφ.onto (ψ k) (hm k hk)
        (by rw [← h]; linarith [(abs_le.mp h1).2, hc.t1])
      exact ⟨k', fun _ => ⟨hk', e⟩⟩
    · exact ⟨k, fun hk' => absurd hk' hk⟩
  choose ρ hρ using hex
  have hb : ρ b = a := by
    obtain ⟨h1, h2⟩ := hρ b (self_mem_star q b)
    exact hinj (star12 h1) (by simp : dsq3 q a a ≤ 12) (h2.trans h)
  obtain ⟨π, hπ, hπρ⟩ := hc.ext a b ρ hb (fun k hk => (hρ k hk).1) fun k hk l hl => by
    obtain ⟨k1, k2⟩ := hρ k hk
    obtain ⟨l1, l2⟩ := hρ l hl
    refine gap hc.adm (dsq3_le_twelve_of_star k1 l1) (dsq3_le_twelve_of_star hk hl) ?_
    have d1 := abs_le.mp (dist_near (hg' _ (star12 k1)) (hg' _ (star12 l1)))
    have d2 := abs_le.mp (dist_near (hg k hk) (hg l hl))
    rw [k2, l2] at d1
    rw [abs_le]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, hc.t1]
  have hπb : π b = a := (hπρ b (self_mem_star q b)).trans hb
  have hπψ : ∀ k ∈ star q b, ψ k = φ (π k) := fun k hk => by rw [hπρ k hk, (hρ k hk).2]
  refine ⟨π, ⟨hπ, hπb, hπψ⟩, fun π' ⟨h1, h2, h3⟩ => ?_⟩
  refine sym_ext_star (i := b) h1 hπ fun k hk => ?_
  refine hinj ?_ ?_ ((h3 k hk).symm.trans (hπψ k hk))
  · rw [mem_ofPred_eq, ← h2, dsq3_sym h1]; exact star12 hk
  · rw [mem_ofPred_eq, ← hπb, dsq3_sym hπ]; exact star12 hk

/-- Every isometry that maps the crystal onto itself is induced by an element of the space group
acting on labels. -/
theorem space_group (hc : Ctx q z τ CS) (A : E3 ≃ᵢ E3)
    (hA : A '' range (pt q z) = range (pt q z)) :
    ∃ π ∈ Sym q, ∀ k, A (pt q z k) = pt q z (π k) := by
  have hex : ∀ k, ∃ k', pt q z k' = A (pt q z k) := fun k => by
    rw [← mem_range, ← hA]
    exact mem_image_of_mem _ (mem_range_self k)
  choose ρ hρ using hex
  have hd : ∀ k l, dist (pt q z (ρ k)) (pt q z (ρ l)) = dist (pt q z k) (pt q z l) :=
    fun k l => by rw [hρ, hρ, A.dist_eq]
  have hs : ∀ k ∈ star q 0, ρ k ∈ star q (ρ 0) := fun k hk => by
    refine mem_star.mpr (star_of_dist_lt hc.adm ?_)
    rw [hd]
    linarith [Paths.dist_star hc.adm (mem_star.mp hk)]
  obtain ⟨π, hπ, hπρ⟩ := hc.ext (ρ 0) 0 ρ rfl hs fun k hk l hl =>
    gap hc.adm (dsq3_le_twelve_of_star (hs k hk) (hs l hl)) (dsq3_le_twelve_of_star hk hl)
      (by rw [hd, sub_self, abs_zero]; norm_num)
  refine ⟨π, hπ, ?_⟩
  obtain ⟨A', hA'⟩ := sym_isometry hc.adm hπ
  obtain ⟨j, hj⟩ := exists_contact q 0
  obtain ⟨s, t, his, hit, hjs, hjt, hst⟩ := tetra hj
  have agree : ∀ k, dsq3 q 0 k ≤ 3 → A (pt q z k) = A' (pt q z k) := fun k hk => by
    rw [hA', hπρ k (mem_star.mpr hk), hρ]
  have : A = A' := by
    refine Geo.isometry_ext4 (nearTet hc.adm hj his hit hjs hjt hst) _ _ fun m => ?_
    fin_cases m
    · exact agree 0 (by simp)
    · exact agree j hj.le
    · exact agree s his.le
    · exact agree t hit.le
  rw [this]
  exact hA'

end Crystal.Paths
