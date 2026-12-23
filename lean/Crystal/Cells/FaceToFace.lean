-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Gaps

/-! Two different cells meet at most in a common face, and this persists when the vertices move
by at most `1/100`. -/

@[expose] public section
noncomputable section
open Module Metric MeasureTheory Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-! ### The separating affine function -/

/-- The difference of the powers of a point with respect to two spheres. -/
def powerDiff (c₁ c₂ : E3) (r₁ r₂ : ℝ) (y : E3) : ℝ :=
  (dist y c₁ ^ 2 - r₁) - (dist y c₂ ^ 2 - r₂)

/-- The difference of two powers is an affine function. -/
theorem powerDiff_eq (c₁ c₂ : E3) (r₁ r₂ : ℝ) (y : E3) : powerDiff c₁ c₂ r₁ r₂ y
    = ⟪y, (2 : ℝ) • (c₂ - c₁)⟫_ℝ + (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ + r₂) := by
  rw [powerDiff, dist_sq_eq, dist_sq_eq, real_inner_smul_right, inner_sub_right]
  ring

section Sides
variable {B : Set E3} {C₁ C₂ : Finset E3} {c₁ c₂ : E3} {r₁ r₂ : ℝ}

/-- A site outside a cell has distance at least one from its vertices. -/
theorem one_le_dist_of_not_mem (hB : B.Pairwise (1 ≤ dist · ·)) {C : Finset E3}
    (hC : (C : Set E3) ⊆ B) {y : E3} (hy : y ∈ B) (hyC : y ∉ C) : ∀ x ∈ C, 1 ≤ dist y x :=
  fun _ hx => hB hy (hC hx) fun h => hyC (h ▸ hx)

/-- The affine function vanishes on the common vertices of two cells. -/
theorem powerDiff_common (h1 : IsCircum C₁ c₁ r₁) (h2 : IsCircum C₂ c₂ r₂) {y : E3}
    (hy1 : y ∈ C₁) (hy2 : y ∈ C₂) : powerDiff c₁ c₂ r₁ r₂ y = 0 := by
  rw [powerDiff, h1.rad y hy1, h2.rad y hy2, sub_self, sub_self, sub_self]

/-- The affine function is at most `-1/4` on the other vertices of the first cell. -/
theorem powerDiff_left (hB : B.Pairwise (1 ≤ dist · ·)) (hs1 : (C₁ : Set E3) ⊆ B)
    (hs2 : (C₂ : Set E3) ⊆ B) (h1 : IsCircum C₁ c₁ r₁) (h2 : IsCircum C₂ c₂ r₂) {y : E3}
    (hy1 : y ∈ C₁) (hy2 : y ∉ C₂) : powerDiff c₁ c₂ r₁ r₂ y ≤ -(1 / 4) := by
  have h := h2.gap y (one_le_dist_of_not_mem hB hs2 (hs1 hy1) hy2)
  rw [powerDiff, h1.rad y hy1]
  linarith

/-- The affine function is at least `1/4` on the other vertices of the second cell. -/
theorem powerDiff_right (hB : B.Pairwise (1 ≤ dist · ·)) (hs1 : (C₁ : Set E3) ⊆ B)
    (hs2 : (C₂ : Set E3) ⊆ B) (h1 : IsCircum C₁ c₁ r₁) (h2 : IsCircum C₂ c₂ r₂) {y : E3}
    (hy1 : y ∉ C₁) (hy2 : y ∈ C₂) : 1 / 4 ≤ powerDiff c₁ c₂ r₁ r₂ y := by
  have h := h1.gap y (one_le_dist_of_not_mem hB hs1 (hs2 hy2) hy1)
  rw [powerDiff, h2.rad y hy2]
  linarith

end Sides

/-! ### Common faces -/

/-- In a regular octahedron opposite vertices do not have distance one. -/
theorem IsOctAt.dist_opposite {c : E3} {C : Finset E3} (hC : IsOctAt c C) {x : E3} (hx : x ∈ C) :
    dist x ((2 : ℝ) • c - x) ^ 2 = 2 := by
  have h : x - ((2 : ℝ) • c - x) = (2 : ℝ) • (x - c) := by module
  have h1 := (oct_gap hC).1 x hx
  rw [dist_eq_norm] at h1 ⊢
  rw [h, norm_smul, mul_pow, h1]
  norm_num

/-- Vertices of a regular octahedron with mutual distances one are at most three. -/
theorem IsOctAt.card_le_three {c : E3} {C F : Finset E3} (hC : IsOctAt c C) (hF : F ⊆ C)
    (h1 : (F : Set E3).Pairwise (dist · · = 1)) : F.card ≤ 3 := by
  classical
  have hinj : Function.Injective fun x : E3 => (2 : ℝ) • c - x := sub_right_injective
  have hdisj : Disjoint F (F.image fun x => (2 : ℝ) • c - x) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    have h2 := hC.dist_opposite (hF hx)
    by_cases h3 : x = (2 : ℝ) • c - x
    · rw [← h3, dist_self] at h2; norm_num at h2
    · have h4 : dist x ((2 : ℝ) • c - x) = 1 := h1 hx hy h3
      rw [h4] at h2; norm_num at h2
  have hsub : F ∪ (F.image fun x => (2 : ℝ) • c - x) ⊆ C := by
    refine Finset.union_subset hF fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hC.2 x (hF hx)).2.1
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, hC.1] at h2
  omega

/-- The common vertices of two different cells have mutual distances one. -/
theorem common_face_pairwise {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C₁ C₂ : Finset E3}
    (h1 : C₁ ∈ cells B) (h2 : C₂ ∈ cells B) (hne : C₁ ≠ C₂) :
    ((C₁ : Set E3) ∩ C₂).Pairwise (dist · · = 1) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ hxy
  obtain ⟨hs1, h1⟩ := h1
  obtain ⟨hs2, h2⟩ := h2
  rcases h1 with h1 | ⟨c₁, h1⟩
  · exact h1.2 hx1 hy1 hxy
  rcases h2 with h2 | ⟨c₂, h2⟩
  · exact h2.2 hx2 hy2 hxy
  by_contra hd
  have e1 : y = (2 : ℝ) • c₁ - x := by
    by_contra h; exact hd ((h1.2 x hx1).2.2 y hy1 hxy.symm h)
  have e2 : y = (2 : ℝ) • c₂ - x := by
    by_contra h; exact hd ((h2.2 x hx2).2.2 y hy2 hxy.symm h)
  have hc : c₁ = c₂ := by
    have h := sub_left_injective (e1.symm.trans e2)
    exact smul_right_injective E3 (two_ne_zero (α := ℝ)) h
  subst hc
  have h0 : ∀ y, powerDiff c₁ c₁ (1 / 2) (1 / 2) y = 0 := fun y => sub_self _
  refine hne (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · by_contra hz2
    have h := powerDiff_left hB hs1 hs2 h1.isCircum h2.isCircum hz hz2
    rw [h0] at h; norm_num at h
  · by_contra hz1
    have h := powerDiff_right hB hs1 hs2 h1.isCircum h2.isCircum hz1 hz
    rw [h0] at h; norm_num at h

/-- Two different cells have at most three common vertices. -/
theorem common_face_ncard {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C₁ C₂ : Finset E3}
    (h1 : C₁ ∈ cells B) (h2 : C₂ ∈ cells B) (hne : C₁ ≠ C₂) :
    ((C₁ : Set E3) ∩ C₂).ncard ≤ 3 := by
  classical
  have hp := common_face_pairwise hB h1 h2 hne
  rw [← Finset.coe_inter] at hp ⊢
  rw [ncard_coe_finset]
  rcases h1.2 with h1 | ⟨c₁, h1⟩
  · rcases h2.2 with h2 | ⟨c₂, h2⟩
    · by_contra! h
      have e1 : C₁ ∩ C₂ = C₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [h1.1]; omega)
      have e2 : C₁ ∩ C₂ = C₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [h2.1]; omega)
      exact hne (e1.symm.trans e2)
    · exact h2.card_le_three Finset.inter_subset_right hp
  · exact h1.card_le_three Finset.inter_subset_left hp

/-! ### Weights on a small regular simplex -/

/-- Weights with sum zero on at most three points at mutual distances one are controlled by the
weighted sum of the points. -/
theorem sum_abs_sq_le {F : Finset E3} (hF : (F : Set E3).Pairwise (dist · · = 1))
    (h3 : F.card ≤ 3) {d : E3 → ℝ} (hd : ∑ y ∈ F, d y = 0) :
    (∑ y ∈ F, |d y|) ^ 2 ≤ 6 * ‖∑ y ∈ F, d y • y‖ ^ 2 := by
  classical
  have h1 : ‖∑ y ∈ F, d y • y‖ ^ 2 = (∑ y ∈ F, d y ^ 2) / 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_sum_smul_sum_smul_of_sum_eq_zero (fun y : E3 => y) hd (fun y : E3 => y) hd]
    have h2 : ∀ x ∈ F, ∀ y ∈ F, d x * d y * (‖x - y‖ * ‖x - y‖)
        = d x * d y - if x = y then d x ^ 2 else 0 := by
      intro x hx y hy
      split_ifs with hxy
      · rw [hxy, sub_self, norm_zero]; ring
      · have h4 : ‖x - y‖ = 1 := by rw [← dist_eq_norm]; exact hF hx hy hxy
        rw [h4]; ring
    have h5 : ∑ x ∈ F, ∑ y ∈ F, d x * d y * (‖x - y‖ * ‖x - y‖) = -∑ x ∈ F, d x ^ 2 := by
      calc _ = ∑ x ∈ F, (0 - d x ^ 2) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_congr rfl (h2 x hx), Finset.sum_sub_distrib, ← Finset.mul_sum, hd,
              mul_zero, Finset.sum_ite_eq F x, ite_eq_left hx]
        _ = _ := by simp only [zero_sub, Finset.sum_neg_distrib]
    rw [h5, neg_neg]
  have h2 : (∑ y ∈ F, |d y|) ^ 2 ≤ F.card * ∑ y ∈ F, d y ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    simp only [sq_abs]
  have h4 : (F.card : ℝ) ≤ 3 := by exact_mod_cast h3
  have h5 : 0 ≤ ∑ y ∈ F, d y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  rw [h1]
  nlinarith

/-- Weights with total sum zero on `F` and `G`: the part on the small simplex `F` is controlled by
the part on `G` and by the weighted sum of all points. -/
theorem sum_abs_le {F G : Finset E3} (hF : (F : Set E3).Pairwise (dist · · = 1))
    (h3 : F.card ≤ 3) {R : ℝ} (hR : 0 ≤ R) (hFG : ∀ f ∈ F, ∀ g ∈ G, dist g f ≤ R) {d : E3 → ℝ}
    (hd : ∑ y ∈ F, d y + ∑ y ∈ G, d y = 0) :
    ∑ y ∈ F, |d y| ≤ (1 + 5 / 2 * R) * ∑ y ∈ G, |d y|
      + 5 / 2 * ‖∑ y ∈ F, d y • y + ∑ y ∈ G, d y • y‖ := by
  classical
  have hG0 : 0 ≤ ∑ y ∈ G, |d y| := Finset.sum_nonneg fun y _ => abs_nonneg _
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · rw [Finset.sum_empty]; positivity
  set v := ∑ y ∈ F, d y • y + ∑ y ∈ G, d y • y with hv
  -- move the surplus weight to one vertex
  let d' : E3 → ℝ := fun y => d y + if y = f₁ then ∑ x ∈ G, d x else 0
  have hd' : ∑ y ∈ F, d' y = 0 := by
    simp only [d', Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' F f₁, ite_eq_left hf₁, hd]
  have hsum : ∑ y ∈ F, d' y • y = v - ∑ y ∈ G, d y • (y - f₁) := by
    simp only [d', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, smul_sub,
      Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' F f₁, ite_eq_left hf₁, hv, ← Finset.sum_smul]
    abel
  have hnorm : ‖∑ y ∈ F, d' y • y‖ ≤ ‖v‖ + R * ∑ y ∈ G, |d y| := by
    rw [hsum]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun y hy => ?_
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFG f₁ hf₁ y hy) (abs_nonneg _)
  have h1 : ∑ y ∈ F, |d' y| ≤ 5 / 2 * ‖∑ y ∈ F, d' y • y‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sum_abs_sq_le hF h3 hd').trans ?_
    nlinarith [sq_nonneg ‖∑ y ∈ F, d' y • y‖]
  have h2 : ∑ y ∈ F, |d y| ≤ ∑ y ∈ F, |d' y| + ∑ y ∈ G, |d y| := by
    have h4 : ∀ y ∈ F, |d y| ≤ |d' y| + if y = f₁ then |∑ x ∈ G, d x| else 0 := by
      intro y _
      simp only [d']
      split_ifs
      · have h6 := abs_sub (d y + ∑ x ∈ G, d x) (∑ x ∈ G, d x)
        rwa [add_sub_cancel_right] at h6
      · rw [add_zero, add_zero]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F f₁, ite_eq_left hf₁]
    exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
  linarith

/-! ### Actual cells meet face to face -/

/-- The vertices of a cell are close to the centre of its sphere. -/
theorem IsCircum.dist_le {C : Finset E3} {c : E3} {r : ℝ} (h : IsCircum C c r) {x : E3}
    (hx : x ∈ C) : dist x c ≤ 7072 / 10000 := by
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [h.rad x hx]
  exact h.le.trans (by norm_num)

/-- The points of an actual cell are close to the centre of the ideal cell. -/
theorem IsCircum.dist_act_le {C : Finset E3} {c : E3} {r : ℝ} (h : IsCircum C c r) {φ : E3 → E3}
    (hφ : ∀ x ∈ C, dist (φ x) x ≤ 1 / 100) {z : E3} (hz : z ∈ act φ C) :
    dist z c ≤ 7172 / 10000 := by
  refine mem_closedBall.mp (convexHull_min ?_ (convex_closedBall c (7172 / 10000)) hz)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall]
  have h1 := dist_triangle (φ x) x c
  have h2 := hφ x hx
  have h3 := h.dist_le hx
  linarith

/-- Two different actual cells meet only in the hull of their common vertices. -/
theorem act_inter_subset {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C₁ C₂ : Finset E3}
    (h1 : C₁ ∈ cells B) (h2 : C₂ ∈ cells B) (hne : C₁ ≠ C₂) {φ : E3 → E3}
    (hφ : ∀ y, y ∈ C₁ ∨ y ∈ C₂ → dist (φ y) y ≤ 1 / 100) :
    act φ C₁ ∩ act φ C₂ ⊆ convexHull ℝ (φ '' ((C₁ : Set E3) ∩ C₂)) := by
  classical
  rintro z ⟨hz1, hz2⟩
  obtain ⟨c₁, r₁, hc1⟩ := exists_isCircum h1.2
  obtain ⟨c₂, r₂, hc2⟩ := exists_isCircum h2.2
  have hp := common_face_pairwise hB h1 h2 hne
  have hn := common_face_ncard hB h1 h2 hne
  rw [← Finset.coe_inter] at hp hn ⊢
  rw [ncard_coe_finset] at hn
  -- the gradient of the separating function is bounded
  have hgrad : ‖(2 : ℝ) • (c₂ - c₁)‖ ≤ 28688 / 10000 := by
    have h3 := hc1.dist_act_le (fun x hx => hφ x (Or.inl hx)) hz1
    have h4 := hc2.dist_act_le (fun x hx => hφ x (Or.inr hx)) hz2
    have h5 := dist_triangle_left c₂ c₁ z
    rw [norm_smul, ← dist_eq_norm, Real.norm_of_nonneg zero_le_two]
    linarith
  obtain ⟨w, hw0, hw1, hwz⟩ := mem_act_iff.mp hz1
  obtain ⟨w', hw0', hw1', hwz'⟩ := mem_act_iff.mp hz2
  -- the difference of the two weight functions on all vertices
  let d : E3 → ℝ := fun y => (if y ∈ C₁ then w y else 0) - if y ∈ C₂ then w' y else 0
  set F := C₁ ∩ C₂ with hFdef
  set G := (C₁ \ C₂) ∪ (C₂ \ C₁) with hGdef
  have hFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [hFdef, hGdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hy hy'
    tauto
  have hU : F ∪ G = C₁ ∪ C₂ := by
    ext y
    simp only [hFdef, hGdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hi1 : (C₁ ∪ C₂) ∩ C₁ = C₁ := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hi2 : (C₁ ∪ C₂) ∩ C₂ = C₂ := Finset.inter_eq_right.mpr Finset.subset_union_right
  have hd0 : ∑ y ∈ F, d y + ∑ y ∈ G, d y = 0 := by
    rw [← Finset.sum_union hFG, hU]
    simp only [d, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, hi1, hi2, hw1, hw1', sub_self]
  have hdφ : ∑ y ∈ F, d y • φ y + ∑ y ∈ G, d y • φ y = 0 := by
    rw [← Finset.sum_union hFG, hU]
    simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, hi1, hi2, hwz, hwz', sub_self]
  set S := ∑ y ∈ G, |d y| with hS
  set T := ∑ y ∈ F, |d y| with hT
  set v := ∑ y ∈ F, d y • y + ∑ y ∈ G, d y • y with hv
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => abs_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun y _ => abs_nonneg _
  -- the ideal weighted sum is small
  have hvn : ‖v‖ ≤ 1 / 100 * (T + S) := by
    have h3 : v = ∑ y ∈ F, d y • (y - φ y) + ∑ y ∈ G, d y • (y - φ y) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← add_sub_add_comm, hdφ, sub_zero]
    have h4 : ∀ H : Finset E3, H ⊆ C₁ ∪ C₂ →
        ‖∑ y ∈ H, d y • (y - φ y)‖ ≤ 1 / 100 * ∑ y ∈ H, |d y| := by
      intro H hH
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun y hy => ?_
      rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ y (Finset.mem_union.mp (hH hy))) (abs_nonneg _)
    rw [h3, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h4 F (hU ▸ Finset.subset_union_left))
      (h4 G (hU ▸ Finset.subset_union_right)))
  -- the separating function shows that the weights outside the common face are small
  have hsep : S / 4 ≤ 28688 / 10000 * ‖v‖ := by
    have h3 : ∑ y ∈ F, d y * powerDiff c₁ c₂ r₁ r₂ y + ∑ y ∈ G, d y * powerDiff c₁ c₂ r₁ r₂ y
        = ⟪v, (2 : ℝ) • (c₂ - c₁)⟫_ℝ := by
      have h4 : ∀ H : Finset E3, ∑ y ∈ H, d y * powerDiff c₁ c₂ r₁ r₂ y
          = ⟪∑ y ∈ H, d y • y, (2 : ℝ) • (c₂ - c₁)⟫_ℝ
            + (∑ y ∈ H, d y) * (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ + r₂) := by
        intro H
        rw [sum_inner, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [powerDiff_eq, real_inner_smul_left]; ring
      rw [h4, h4, hv, inner_add_left]
      linear_combination (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ + r₂) * hd0
    have h4 : ∑ y ∈ F, d y * powerDiff c₁ c₂ r₁ r₂ y = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      rw [powerDiff_common hc1 hc2 hy1 hy2, mul_zero]
    have h5 : ∑ y ∈ G, d y * powerDiff c₁ c₂ r₁ r₂ y ≤ -(S / 4) := by
      rw [hS, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
        have h6 := powerDiff_left hB h1.1 h2.1 hc1 hc2 hy1 hy2
        have h7 := hw0 y hy1
        have h8 : d y = w y := by simp only [d, ite_eq_left hy1, ite_eq_right hy2, sub_zero]
        rw [h8, abs_of_nonneg h7]
        nlinarith
      · obtain ⟨hy2, hy1⟩ := Finset.mem_sdiff.mp hy
        have h6 := powerDiff_right hB h1.1 h2.1 hc1 hc2 hy1 hy2
        have h7 := hw0' y hy2
        have h8 : d y = -w' y := by simp only [d, ite_eq_left hy2, ite_eq_right hy1, zero_sub]
        rw [h8, abs_neg, abs_of_nonneg h7]
        nlinarith
    have h6 := neg_le_of_abs_le (abs_real_inner_le_norm v ((2 : ℝ) • (c₂ - c₁)))
    have h7 : ‖v‖ * ‖(2 : ℝ) • (c₂ - c₁)‖ ≤ ‖v‖ * (28688 / 10000) :=
      mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
    linarith
  -- the weights on the common face are controlled by the others
  have hface : T ≤ (1 + 5 / 2 * (14144 / 10000)) * S + 5 / 2 * ‖v‖ := by
    refine sum_abs_le hp hn (by norm_num) (fun f hf g hg => ?_) hd0
    obtain ⟨hf1, hf2⟩ := Finset.mem_inter.mp hf
    have key : ∀ {C : Finset E3} {c : E3} {r : ℝ}, IsCircum C c r → f ∈ C → g ∈ C →
        dist g f ≤ 14144 / 10000 := by
      intro C c r h hfC hgC
      have h3 := dist_triangle_right g f c
      have h4 := h.dist_le hfC
      have h5 := h.dist_le hgC
      linarith
    rcases Finset.mem_union.mp hg with hg | hg
    · exact key hc1 hf1 (Finset.mem_sdiff.mp hg).1
    · exact key hc2 hf2 (Finset.mem_sdiff.mp hg).1
  have hSz : S = 0 := le_antisymm (by linarith) hS0
  -- so the point is a mean of the common vertices
  have hzero : ∀ y ∈ C₁, y ∉ F → w y = 0 := by
    intro y hy hyF
    have hy2 : y ∉ C₂ := fun h => hyF (Finset.mem_inter.mpr ⟨hy, h⟩)
    have hyG : y ∈ G := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hy2⟩)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (d y)).mp hSz y hyG
    have h8 : d y = w y := by simp only [d, ite_eq_left hy, ite_eq_right hy2, sub_zero]
    rwa [h8, abs_eq_zero] at h3
  refine mem_act_iff.mpr ⟨w, fun y hy => hw0 y (Finset.mem_inter.mp hy).1, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset Finset.inter_subset_left hzero
  · rw [← hwz]
    exact Finset.sum_subset Finset.inter_subset_left fun y hy hyF => by
      rw [hzero y hy hyF, zero_smul]

/-- The hull of the images of at most three points is a null set. -/
theorem volume_convexHull_image_eq_zero (φ : E3 → E3) {F : Finset E3} (h3 : F.card ≤ 3) :
    volume (convexHull ℝ (φ '' (F : Set E3))) = 0 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  obtain ⟨n, hn⟩ : ∃ n, F.card = n + 1 := ⟨F.card - 1, by have := hF.card_pos; omega⟩
  have h1 := finrank_vectorSpan_image_finset_le ℝ φ F hn
  refine measure_mono_null (convexHull_subset_affineSpan _)
    (Measure.addHaar_affineSubspace volume (affineSpan ℝ (φ '' (F : Set E3))) fun htop => ?_)
  have h2 : vectorSpan ℝ (φ '' (F : Set E3)) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rw [Finset.coe_image, h2, finrank_top, finrank_euclideanSpace_fin] at h1
  omega

/-- Two different cells of a set of points with mutual distances at least one still meet face to
face after their vertices have moved by at most `1/100`, and their intersection is a null set. -/
theorem face_to_face {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C₁ C₂ : Finset E3}
    (h1 : C₁ ∈ cells B) (h2 : C₂ ∈ cells B) (hne : C₁ ≠ C₂) {φ : E3 → E3}
    (hφ : ∀ y, y ∈ C₁ ∨ y ∈ C₂ → dist (φ y) y ≤ 1 / 100) :
    act φ C₁ ∩ act φ C₂ ⊆ convexHull ℝ (φ '' ((C₁ : Set E3) ∩ C₂)) ∧
      volume (act φ C₁ ∩ act φ C₂) = 0 := by
  classical
  have h := act_inter_subset hB h1 h2 hne hφ
  refine ⟨h, measure_mono_null h ?_⟩
  have hn := common_face_ncard hB h1 h2 hne
  rw [← Finset.coe_inter] at hn ⊢
  rw [ncard_coe_finset] at hn
  exact volume_convexHull_image_eq_zero φ hn

/-- The separating function of two different cells: it vanishes on the common vertices, is at most
`-1/4` on the other vertices of the first cell and at least `1/4` on those of the second one. The
common vertices are at most three and have mutual distances one. -/
theorem face_separation {B : Set E3} (hB : B.Pairwise (1 ≤ dist · ·)) {C₁ C₂ : Finset E3}
    (h1 : C₁ ∈ cells B) (h2 : C₂ ∈ cells B) (hne : C₁ ≠ C₂) :
    ∃ c₁ c₂ : E3, ∃ r₁ r₂ : ℝ, IsCircum C₁ c₁ r₁ ∧ IsCircum C₂ c₂ r₂ ∧
      (∀ y ∈ C₁, y ∈ C₂ → powerDiff c₁ c₂ r₁ r₂ y = 0) ∧
      (∀ y ∈ C₁, y ∉ C₂ → powerDiff c₁ c₂ r₁ r₂ y ≤ -(1 / 4)) ∧
      (∀ y ∈ C₂, y ∉ C₁ → 1 / 4 ≤ powerDiff c₁ c₂ r₁ r₂ y) ∧
      ((C₁ : Set E3) ∩ C₂).ncard ≤ 3 ∧ ((C₁ : Set E3) ∩ C₂).Pairwise (dist · · = 1) := by
  obtain ⟨c₁, r₁, hc1⟩ := exists_isCircum h1.2
  obtain ⟨c₂, r₂, hc2⟩ := exists_isCircum h2.2
  exact ⟨c₁, c₂, r₁, r₂, hc1, hc2, fun y hy1 hy2 => powerDiff_common hc1 hc2 hy1 hy2,
    fun y hy1 hy2 => powerDiff_left hB h1.1 h2.1 hc1 hc2 hy1 hy2,
    fun y hy2 hy1 => powerDiff_right hB h1.1 h2.1 hc1 hc2 hy1 hy2,
    common_face_ncard hB h1 h2 hne, common_face_pairwise hB h1 h2 hne⟩

end Crystal.Cells
