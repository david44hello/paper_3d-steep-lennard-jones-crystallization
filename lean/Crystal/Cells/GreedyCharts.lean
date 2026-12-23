-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.OuterRadius
public import Crystal.Geo.Greedy

/-! The hypotheses for greedy paths hold in point sets with charts and in the relaxed crystals. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos Site Bar Greedy contactG)
open scoped InnerProductSpace

/-- Isometries of space preserve inner products of difference vectors. -/
theorem inner_isometry (g : E3 ≃ᵢ E3) (a b c : E3) :
    ⟪g a - g b, g c - g b⟫_ℝ = ⟪a - b, c - b⟫_ℝ := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  simp only [sub_sub_sub_cancel_right, ← dist_eq_norm, g.dist_eq]

theorem seven_tenths_le : (7 / 10 : ℝ) ≤ 1 / √2 := by
  rw [le_div_iff₀ (by positivity)]
  have h2 : (√2 : ℝ) ≤ 142 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- A vector within `2/100` of a contact vector with a large projection has a large projection. -/
theorem projection_of_close {v w n : E3} (h1 : ‖n‖ / √2 ≤ ⟪v, n⟫_ℝ) (h2 : ‖w - v‖ ≤ 2 / 100) :
    0.65 * ‖n‖ ≤ ⟪w, n⟫_ℝ := by
  have h3 : ⟪w, n⟫_ℝ = ⟪v, n⟫_ℝ + ⟪w - v, n⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (w - v) n)
  have h5 := norm_nonneg n
  have h6 : ‖w - v‖ * ‖n‖ ≤ 2 / 100 * ‖n‖ := mul_le_mul_of_nonneg_right h2 h5
  have h7 := mul_le_mul_of_nonneg_right seven_tenths_le h5
  rw [div_eq_mul_one_div, mul_comm] at h1
  rw [h3]
  linarith

/-- If every point of `X` within distance `d` of `y` is the centre of a chart of radius at least
two and tolerance at most `1/100`, then the hypotheses for greedy paths to `y` hold. -/
theorem greedy_chart {X : Set E3} {y : E3} {d : ℝ} (hy : y ∈ X)
    (h : ∀ x ∈ X ∩ closedBall y d, ∃ (g : E3 ≃ᵢ E3) (o : E3) (r ε : ℝ) (σ : ℤ → ZMod 3)
      (φ : E3 → E3) (Dm : Set E3), 2 ≤ r ∧ ε ≤ 1 / 100 ∧ AChart (g ⁻¹' X) o r ε σ φ Dm ∧
        g (φ o) = x) : Greedy X y d := by
  constructor
  · intro x hx hxy hd
    obtain ⟨g, o, r, ε, σ, φ, Dm, hr, hε, hch, rfl⟩ := h x ⟨hx, hd⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    have hnear : ∀ w ∈ Bar σ, dist w o ≤ 2 → φ w ∈ g ⁻¹' X ∧ dist (φ w) w ≤ 1 / 100 := by
      intro w hw hwo
      have h1 := hch.near w (hch.mem_dom hw (hwo.trans hr))
      exact ⟨h1.1, h1.2.trans hε⟩
    obtain ⟨v, hv, hvo, hproj⟩ := exists_contact_toward hch.adj hch.ctr (y - φ o)
    obtain ⟨h1, h2⟩ := hnear v hv (by rw [hvo]; norm_num)
    have h3 := (hnear o hch.ctr (by rw [dist_self]; norm_num)).2
    refine ⟨g (φ v), h1, ?_, ?_⟩
    · rw [g.dist_eq]
      have h4 := dist_triangle4 (φ v) v o (φ o)
      rw [dist_comm o (φ o), hvo] at h4
      norm_num at h4 ⊢
      linarith
    · rw [inner_isometry, g.dist_eq, dist_eq_norm]
      refine projection_of_close hproj ?_
      have e : φ v - φ o - (v - o) = (φ v - v) - (φ o - o) := by abel
      rw [dist_eq_norm] at h2 h3
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith
  · intro x hx hd hlt
    obtain ⟨g, o, r, ε, σ, φ, Dm, hr, hε, hch, rfl⟩ := h x ⟨hx, hd⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    rw [g.dist_eq] at hlt ⊢
    have h3 := (hch.near o (hch.mem_dom hch.ctr (by rw [dist_self]; linarith))).2
    obtain ⟨w, hw, rfl⟩ := hch.onto ⟨hy, by
      have h4 := dist_triangle y (φ o) o
      rw [dist_comm y (φ o)] at h4
      rw [mem_closedBall]
      norm_num at hlt
      linarith⟩
    have h5 := (hch.near w hw).2
    have h6 := dist_triangle4 o (φ o) (φ w) w
    have h7 := dist_triangle4 (φ o) o w (φ w)
    rw [dist_comm o (φ o)] at h6
    rw [dist_comm w (φ w)] at h7
    norm_num at hlt ⊢
    by_cases how : o = w
    · rw [how, dist_self]; norm_num
    rcases dist_site_cases hch.adj hch.ctr (hch.sub hw).1 how with h8 | h8 | h8
    · linarith
    · have h9 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    · have h9 : (7 / 5 : ℝ) ≤ √(8 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith

/-! ### Relaxed crystals -/

/-- The hypotheses for greedy paths hold in every relaxed layer sequence whose two spacings are
within `1/250` of one, for all targets and all distances. -/
theorem greedy_relaxed {z : ℝ × ℝ} (h1 : |z.1 - 1| ≤ 1 / 250) (h2 : |z.2 - 1| ≤ 1 / 250)
    {σ : ℤ → ZMod 3} (hσ : ∀ i, σ i ≠ σ (i + 1)) {y : E3} (hy : y ∈ relax z '' Bar σ) (d : ℝ) :
    Greedy (relax z '' Bar σ) y d := by
  have hclose : ∀ v, ‖relax z v - v‖ ≤ 2 / 100 * ‖v‖ := fun v =>
    (norm_relax_sub_le h1 h2 (by norm_num) v).trans (le_of_eq (by norm_num))
  have hup : ∀ v, ‖v‖ = 1 → ‖relax z v‖ ≤ 1.02 := by
    intro v hv
    have h3 := hclose v
    have h4 := norm_add_le (relax z v - v) v
    rw [sub_add_cancel] at h4
    rw [hv] at h3 h4
    norm_num at h3 ⊢
    linarith
  obtain ⟨t, ht, rfl⟩ := hy
  constructor
  · rintro _ ⟨s, hs, rfl⟩ - -
    obtain ⟨v, hv, hvs, hproj⟩ := exists_contact_toward hσ hs (relax z t - relax z s)
    refine ⟨_, ⟨v, hv, rfl⟩, ?_, ?_⟩
    · rw [dist_eq_norm, ← relax_sub]
      exact hup _ (by rw [← dist_eq_norm, hvs])
    · rw [dist_eq_norm]
      refine projection_of_close hproj ?_
      rw [← relax_sub]
      have h3 := hclose (v - s)
      rwa [← dist_eq_norm v s, hvs, mul_one] at h3
  · rintro _ ⟨s, hs, rfl⟩ - hlt
    rw [dist_eq_norm, ← relax_sub] at hlt ⊢
    by_cases hst : s = t
    · rw [hst, relax_sub, sub_self, norm_zero]; norm_num
    have h3 := hclose (s - t)
    have h4 := norm_sub_norm_le (s - t) (s - t - relax z (s - t))
    rw [sub_sub_cancel, norm_sub_rev (s - t) (relax z (s - t))] at h4
    norm_num at hlt
    rcases dist_site_cases hσ hs ht hst with h8 | h8 | h8
    · exact hup _ (by rw [← dist_eq_norm, h8])
    · have h9 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [dist_eq_norm] at h8
      rw [h8] at h3 h4
      linarith
    · have h9 : (7 / 5 : ℝ) ≤ √(8 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [dist_eq_norm] at h8
      linarith

/-- The stacking letters of the two pure crystals. -/
def pureLetter (q : Crystal.Branch.Cr) (j : ℤ) : ZMod 3 := (Crystal.Branch.off q j : ZMod 3)

theorem pureLetter_ne (q : Crystal.Branch.Cr) (i : ℤ) : pureLetter q i ≠ pureLetter q (i + 1) := by
  cases q
  · have key : ∀ a : ZMod 3, a ≠ a + 1 := by decide
    simp only [pureLetter, Crystal.Branch.off, Int.cast_add, Int.cast_one]
    exact key _
  · simp only [pureLetter, Crystal.Branch.off, Int.even_add_one]
    by_cases h : Even i <;> simp [h]

/-- The relaxed pure crystals are relaxed layer sequences. -/
theorem range_pt (q : Crystal.Branch.Cr) (z : ℝ × ℝ) :
    range (Crystal.Branch.pt q z) = relax z '' Bar (pureLetter q) := by
  have h23 : (√(2 / 3) : ℝ) ≠ 0 := by positivity
  have key : ∀ m n j : ℤ, relax z (pos (3 * m + Crystal.Branch.off q j,
      3 * n + Crystal.Branch.off q j, j)) = Crystal.Branch.pt q z (m, n, j) := by
    intro m n j
    ext i
    fin_cases i
    · simp [relax, pos, Crystal.Branch.pt]; left; ring
    · simp [relax, pos, Crystal.Branch.pt]; left; ring
    · simp [relax, pos, Crystal.Branch.pt]; field_simp
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext x
  constructor
  · rintro ⟨⟨m, n, j⟩, rfl⟩
    refine ⟨_, ⟨(3 * m + Crystal.Branch.off q j, 3 * n + Crystal.Branch.off q j, j), ?_, rfl⟩,
      key m n j⟩
    constructor <;> · simp [pureLetter, h3]
  · rintro ⟨_, ⟨⟨a, b, j⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    have hdiv : ∀ a : ℤ, (a : ZMod 3) = pureLetter q j → ∃ m, a = 3 * m + Crystal.Branch.off q j := by
      intro a ha
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp ha.symm
      exact ⟨m, by push_cast at hm; linarith⟩
    obtain ⟨m, rfl⟩ := hdiv a ha
    obtain ⟨n, rfl⟩ := hdiv b hb
    exact ⟨(m, n, j), (key m n j).symm⟩

/-- The hypotheses for greedy paths hold in the relaxed pure crystals. -/
theorem greedy_pure (q : Crystal.Branch.Cr) {z : ℝ × ℝ} (h1 : |z.1 - 1| ≤ 1 / 250)
    (h2 : |z.2 - 1| ≤ 1 / 250) (i : Crystal.Branch.Ix) (d : ℝ) :
    Greedy (range (Crystal.Branch.pt q z)) (Crystal.Branch.pt q z i) d := by
  have hi : Crystal.Branch.pt q z i ∈ range (Crystal.Branch.pt q z) := mem_range_self i
  rw [range_pt] at hi ⊢
  exact greedy_relaxed h1 h2 (pureLetter_ne q) hi d

/-! ### Graph balls -/

/-- Every site within distance `K D` of the root is joined to it by at most `(10 K + 2) D` steps,
and the path stays in the ball around the root. -/
theorem graph_ball {X : Set E3} {y : E3} {K D : ℝ} (hD : 1 ≤ D) (hy : y ∈ X)
    (h : Greedy X y (K * D)) {x : E3} (hx : x ∈ X) (hxy : dist x y ≤ K * D) :
    ∃ p : (contactG X).Walk x y, (p.length : ℝ) ≤ (10 * K + 2) * D ∧
      ∀ w ∈ p.support, w ∈ X ∧ dist w y ≤ dist x y := by
  obtain ⟨p, hp, hs⟩ := Crystal.Geo.greedy_sharp hy h hx hxy
  refine ⟨p, hp.trans ?_, hs⟩
  nlinarith

/-- Every site within distance `4 D` of the root lies in the graph ball of radius `42 D`. -/
theorem graph_ball_four {X : Set E3} {y : E3} {D : ℝ} (hD : 1 ≤ D) (hy : y ∈ X)
    (h : Greedy X y (4 * D)) {x : E3} (hx : x ∈ X) (hxy : dist x y ≤ 4 * D) :
    ∃ p : (contactG X).Walk x y, (p.length : ℝ) ≤ 42 * D ∧
      ∀ w ∈ p.support, w ∈ X ∧ dist w y ≤ dist x y := by
  obtain ⟨p, hp, hs⟩ := graph_ball hD hy h hx hxy
  exact ⟨p, hp.trans (le_of_eq (by ring)), hs⟩

end Crystal.Cells
