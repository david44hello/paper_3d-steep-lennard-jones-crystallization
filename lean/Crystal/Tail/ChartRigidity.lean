-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.ChartResidual
public import Crystal.Regular.IdealPath
public import Crystal.Cells.OuterRadius
public import Crystal.Cells.ChartCover

/-! In a chart the distances from the centre are controlled by the contact lengths. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Cells (cells ShareTriangle FaceConnected)
open Crystal.Geo (Bar)

variable {a : ℤ → ℤ}

/-- Two labels in contact, the second one within distance `4.2` of the origin. -/
def Hop (a : ℤ → ℤ) (p q : Ix) : Prop := q3 a p q = 3 ∧ (q3 a 0 q : ℝ) ≤ 3*(3+6/5)^2

/-- The labels that are reached from the origin by contacts within distance `4.2`. -/
def Reach (a : ℤ → ℤ) : Set Ix := {i | Relation.ReflTransGen (Hop a) 0 i}

theorem reach_dom {i : Ix} (h : i ∈ Reach a) : (q3 a 0 i : ℝ) ≤ 3*(3+6/5)^2 := by
  have h' : Relation.ReflTransGen (Hop a) 0 i := h
  rcases Relation.ReflTransGen.cases_tail h' with e | ⟨j, -, e⟩
  · rw [e, q3_self]; norm_num
  · exact e.2

/-- The cells at the reached labels. -/
def reachCells (a : ℤ → ℤ) : Set (Finset E3) :=
  {K | K ∈ cells (Bar (letter a)) ∧ ∃ i ∈ Reach a, bar a (1,1) i ∈ K}

theorem reachCells_sub {K : Finset E3} (h : K ∈ reachCells a) :
    (K : Set E3) ⊆ closedBall (bar a (1,1) 0) 5.7 := fun y hy => by
  obtain ⟨hK, i, hi, hiK⟩ := h
  have h1 := Cells.dist_le_of_mem_cell hK.2 (Finset.mem_coe.1 hy) hiK
  have h2 : dist (bar a (1,1) i) (bar a (1,1) 0) ≤ 4.2 := by
    rw [dist_comm]
    exact (dq_le_iff a 0 i (by norm_num)).2 (by have := reach_dom hi; norm_num at this ⊢; linarith)
  have h3 : √2 ≤ (1.5:ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [mem_closedBall]
  linarith [dist_triangle y (bar a (1,1) i) (bar a (1,1) 0)]

theorem reachCells_finite (a : ℤ → ℤ) : (reachCells a).Finite :=
  (Cells.finite_cells_closedBall (letter a) (bar a (1,1) 0) 5.7).subset fun _ h =>
    ⟨h.1, reachCells_sub h⟩

/-- Two cells at the same reached label are joined by a chain of cells with common faces. -/
theorem star_joined (ha : IsWord a) {i : Ix} (hi : i ∈ Reach a) {K K' : Finset E3}
    (hK : K ∈ cells (Bar (letter a))) (hK' : K' ∈ cells (Bar (letter a)))
    (h : bar a (1,1) i ∈ K) (h' : bar a (1,1) i ∈ K') :
    Relation.ReflTransGen (fun A A' => A' ∈ reachCells a ∧ ShareTriangle A A') K K' := by
  have hσ := letter_ne ha
  have hx := bar_mem a i
  have hf := Cells.finite_cells_at hσ hx
  refine (Cells.faceConnected_star hσ hx K (hf.mem_toFinset.2 ⟨hK, h⟩) K'
    (hf.mem_toFinset.2 ⟨hK', h'⟩)).lift id ?_
  rintro A A' ⟨hA, hs⟩
  have h1 := hf.mem_toFinset.1 hA
  exact ⟨⟨h1.1, i, hi, h1.2⟩, hs⟩

theorem reach_joined (ha : IsWord a) {i : Ix} (hi : i ∈ Reach a) {K₀ : Finset E3}
    (hK₀ : K₀ ∈ cells (Bar (letter a))) (h0 : bar a (1,1) 0 ∈ K₀) :
    ∀ K ∈ cells (Bar (letter a)), bar a (1,1) i ∈ K →
      Relation.ReflTransGen (fun A A' => A' ∈ reachCells a ∧ ShareTriangle A A') K₀ K ∧
      Relation.ReflTransGen (fun A A' => A' ∈ reachCells a ∧ ShareTriangle A A') K K₀ := by
  have key : ∀ i, Relation.ReflTransGen (Hop a) 0 i → ∀ K ∈ cells (Bar (letter a)),
      bar a (1,1) i ∈ K →
      Relation.ReflTransGen (fun A A' => A' ∈ reachCells a ∧ ShareTriangle A A') K₀ K ∧
      Relation.ReflTransGen (fun A A' => A' ∈ reachCells a ∧ ShareTriangle A A') K K₀ := by
    intro i hi
    induction hi with
    | refl => exact fun K hK hiK => ⟨star_joined ha .refl hK₀ hK h0 hiK,
        star_joined ha .refl hK hK₀ hiK h0⟩
    | @tail j k hj hjk ih =>
      intro K hK hkK
      obtain ⟨C, hC, h1, h2⟩ := Cells.exists_cell_of_contact (letter_ne ha) (bar_mem a j)
        (bar_mem a k) (by rw [dist_comm]; exact dq_contact hjk.1)
      obtain ⟨h3, h4⟩ := ih C hC h1
      have hk : k ∈ Reach a := Relation.ReflTransGen.tail hj hjk
      exact ⟨h3.trans (star_joined ha hk hC hK h2 hkK), (star_joined ha hk hK hC hkK h2).trans h4⟩
  exact key i hi

/-- There is a cell at every label. -/
theorem exists_cell (ha : IsWord a) (i : Ix) :
    ∃ K ∈ cells (Bar (letter a)), bar a (1,1) i ∈ K := by
  obtain ⟨C, h1, h2, -⟩ := Cells.exists_tet_at (letter_ne ha) (bar_mem a i)
  exact ⟨C, h1, h2⟩

theorem reachCells_connected (ha : IsWord a) : FaceConnected (reachCells_finite a).toFinset := by
  obtain ⟨K₀, hK₀, h0⟩ := exists_cell ha 0
  intro K hK K' hK'
  obtain ⟨h1, i, hi, h2⟩ := (reachCells_finite a).mem_toFinset.1 hK
  obtain ⟨h1', i', hi', h2'⟩ := (reachCells_finite a).mem_toFinset.1 hK'
  simp only [Finite.mem_toFinset]
  exact (reach_joined ha hi hK₀ h0 K h1 h2).2.trans (reach_joined ha hi' hK₀ h0 K' h1' h2').1

/-- In an accurate chart the distances of the sites within distance `3` from the centre differ from
those of the ideal stacking by at most a constant times the largest error of the contact lengths
within distance `5.7`. The constants do not depend on the stacking. -/
theorem chart_rigidity : ∃ τ > 0, ∃ C > 0, ∀ (Z : Set E3) (x : E3) (r ε : ℝ) (a : ℤ → ℤ)
    (φ : Ix → E3), Chart Z x r ε a φ → 6 ≤ r → ε ≤ τ → ∀ E ≥ 0,
      (∀ k l, (q3 a 0 k : ℝ) ≤ 3*5.7^2 → (q3 a 0 l : ℝ) ≤ 3*5.7^2 → q3 a k l = 3 →
        |dist (φ k) (φ l) - 1| ≤ E) →
      ∀ k, (q3 a 0 k : ℝ) ≤ 3*3^2 → |dist (φ 0) (φ k) - dq a 0 k| ≤ C*E := by
  obtain ⟨τ, hτ, C, hC, H⟩ := Cells.patch_rigidity 5.7
  refine ⟨τ, hτ, 2*C, by positivity, fun Z x r ε a φ h hr hε E hE hedge k hk => ?_⟩
  have ha := h.word
  have hinj := bar_one_injective ha
  obtain ⟨g, hg⟩ := h.near
  let inv := Function.invFun (bar a (1,1))
  have hinv : ∀ i, inv (bar a (1,1) i) = i := Function.leftInverse_invFun hinj
  -- the vertices of the cells are labels of the chart
  have hlab : ∀ K ∈ (reachCells_finite a).toFinset, ∀ y ∈ K, ∃ i, bar a (1,1) i = y ∧
      (q3 a 0 i : ℝ) ≤ 3*5.7^2 := fun K hK y hy => by
    have h1 := (reachCells_finite a).mem_toFinset.1 hK
    obtain ⟨i, rfl⟩ := exists_bar (h1.1.1 (Finset.mem_coe.2 hy))
    refine ⟨i, rfl, (dq_le_iff a 0 i (by norm_num)).1 ?_⟩
    have h2 := reachCells_sub h1 (Finset.mem_coe.2 hy)
    rwa [mem_closedBall, dist_comm] at h2
  have hdom : ∀ i, (q3 a 0 i : ℝ) ≤ 3*5.7^2 → (q3 a 0 i : ℝ) ≤ 3*r^2 := fun i hi => by nlinarith
  obtain ⟨K₀, hK₀, h0⟩ := exists_cell ha 0
  have hm0 : K₀ ∈ (reachCells_finite a).toFinset :=
    (reachCells_finite a).mem_toFinset.2 ⟨hK₀, 0, .refl, h0⟩
  obtain ⟨g', hg'⟩ := H (letter a) (bar a (1,1) 0) (bar_mem a 0) (reachCells_finite a).toFinset
    ⟨K₀, hm0⟩ (fun K hK => by
      have h1 := (reachCells_finite a).mem_toFinset.1 hK
      exact ⟨h1.1, reachCells_sub h1⟩) (reachCells_connected ha)
    (fun v => g (φ (inv v))) id (fun K hK y hy => by
      obtain ⟨i, rfl, hi⟩ := hlab K hK y hy
      refine ⟨?_, by simpa using hτ.le⟩
      rw [hinv]
      exact (hg i (hdom i hi)).trans hε) E hE (fun K hK y hy y' hy' hd => by
      obtain ⟨i, rfl, hi⟩ := hlab K hK y hy
      obtain ⟨i', rfl, hi'⟩ := hlab K hK y' hy'
      simp only [hinv, id, g.dist_eq]
      rw [hd]
      refine hedge i i' hi hi' ?_
      have h1 := bar_dist_sq_one a i i'
      rw [hd] at h1
      have h2 : (q3 a i i' : ℝ) = 3 := by linarith
      exact_mod_cast h2)
  -- the label itself is reached
  have hkR : k ∈ Reach a := ideal_path ha (by norm_num) hk
  obtain ⟨K, hK, hkK⟩ := exists_cell ha k
  have h1 := hg' K ((reachCells_finite a).mem_toFinset.2 ⟨hK, k, hkR, hkK⟩) _ hkK
  have h2 := hg' K₀ hm0 _ h0
  simp only [hinv, id] at h1 h2
  have h3 := dist_dist_dist_le (g (φ 0)) (g (φ k)) (g' (bar a (1,1) 0)) (g' (bar a (1,1) k))
  rw [g.dist_eq, g'.dist_eq, Real.dist_eq] at h3
  exact h3.trans (by linarith)

end Crystal.Tail
