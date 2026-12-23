-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Contacts
public import Crystal.Geo.Types
public import Crystal.Regular.ChartTransfer

/-!
# Charts with a prescribed word

A chart of the main statement is a chart in label form for every integer word that has the same
letters, up to a half turn about the axis of the layers.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set
open Crystal.Branch (Ix hcpH)
open Crystal.Regular (bar q3 dq IsWord)

/-- The label zero of a word that starts with zero is the origin. -/
theorem bar_origin {a : ℤ → ℤ} (h0 : a 0 = 0) : bar a (1,1) 0 = 0 := by
  ext i
  fin_cases i <;> simp [bar, h0]

/-- The layer distance in the unit crystal. -/
theorem hcpH_one : hcpH (1,1) = √(2/3) := by
  unfold hcpH
  norm_num

/-- A word with the letters of `σ` describes the same layers. -/
theorem bar_layers {a : ℤ → ℤ} {σ : ℤ → Fin 3} (h : ∀ j, (3:ℤ) ∣ a j - (σ j).val) :
    range (bar a (1,1)) = barlow σ := by
  ext p
  constructor
  · rintro ⟨⟨m, n, j⟩, rfl⟩
    obtain ⟨t, ht⟩ := h j
    have ht' : (a j : ℝ) = (σ j).val + 3*t := by
      exact_mod_cast (by linarith : a j = (σ j).val + 3*t)
    refine ⟨m+t, n+t, j, ?_, ?_, ?_⟩
    · simp only [bar, Matrix.cons_val, ht']; push_cast; ring
    · simp only [bar, Matrix.cons_val, ht']; push_cast; ring
    · simp only [bar, Matrix.cons_val, hcpH_one]
  · rintro ⟨m, n, j, h0, h1, h2⟩
    obtain ⟨t, ht⟩ := h j
    have ht' : (a j : ℝ) = (σ j).val + 3*t := by
      exact_mod_cast (by linarith : a j = (σ j).val + 3*t)
    refine ⟨(m-t, n-t, j), ?_⟩
    ext i
    fin_cases i
    · change bar a (1,1) (m-t, n-t, j) 0 = p 0
      rw [h0]; simp only [bar, Matrix.cons_val, ht']; push_cast; ring
    · change bar a (1,1) (m-t, n-t, j) 1 = p 1
      rw [h1]; simp only [bar, Matrix.cons_val, ht']; push_cast; ring
    · change bar a (1,1) (m-t, n-t, j) 2 = p 2
      rw [h2]; simp only [bar, Matrix.cons_val, hcpH_one]

/-- The letters of `σ` themselves describe the layers of `σ`. -/
theorem bar_letters (σ : ℤ → Fin 3) : range (bar (fun j => ((σ j).val : ℤ)) (1,1)) =
    LinearIsometryEquiv.refl ℝ Point '' barlow σ := by
  rw [bar_layers (σ := σ) fun j => by rw [sub_self]; exact dvd_zero 3]
  exact (image_id _).symm

/-- The half turn in coordinates. -/
theorem turn_coordinates (x : Point) :
    Geo.turn x 0 = -x 0 ∧ Geo.turn x 1 = -x 1 ∧ Geo.turn x 2 = x 2 := ⟨rfl, rfl, rfl⟩

/-- The half turn is an involution. -/
theorem turn_turn (x : Point) : Geo.turn (Geo.turn x) = x := by
  ext i
  fin_cases i
  · change -(-x 0) = x 0; ring
  · change -(-x 1) = x 1; ring
  · rfl

/-- The half turn changes the sign of the letters. -/
theorem turn_bar_neg (a : ℤ → ℤ) (i : Ix) :
    Geo.turn (bar a (1,1) i) = bar (fun j => -a j) (1,1) (-i.1, -i.2.1, i.2.2) := by
  ext k
  fin_cases k
  · change -(bar a (1,1) i 0) = bar _ _ _ 0
    simp only [bar, Matrix.cons_val]; push_cast; ring
  · change -(bar a (1,1) i 1) = bar _ _ _ 1
    simp only [bar, Matrix.cons_val]; push_cast; ring
  · rfl

/-- A word with the negatives of the letters of `σ` describes the layers after a half turn. -/
theorem bar_layers_turn {a : ℤ → ℤ} {σ : ℤ → Fin 3} (h : ∀ j, (3:ℤ) ∣ a j + (σ j).val) :
    range (bar a (1,1)) = Geo.turn '' barlow σ := by
  have h' : ∀ j, (3:ℤ) ∣ -a j - (σ j).val := fun j => by have := h j; omega
  rw [← bar_layers h']
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨(-i.1, -i.2.1, i.2.2), rfl⟩, by rw [← turn_bar_neg, turn_turn]⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨(-i.1, -i.2.1, i.2.2), ?_⟩
    rw [turn_bar_neg]
    simp only [neg_neg]

/-- Different labels of a word are different points. -/
theorem bar_injective {a : ℤ → ℤ} (ha : IsWord a) : Function.Injective (bar a (1,1)) := by
  intro i k h
  have e := Regular.bar_dist_sq_one a i k
  rw [h, dist_self] at e
  have : (q3 a i k : ℝ) = 0 := by linarith
  exact (Regular.q3_eq_zero_iff ha).mp (by exact_mod_cast this)

/-- The distance of a label from the origin. -/
theorem dq_origin {a : ℤ → ℤ} (h0 : a 0 = 0) (i : Ix) : dq a 0 i = ‖bar a (1,1) i‖ := by
  rw [dq, bar_origin h0, dist_zero_left]

/-- A chart onto the layers of `σ` is a chart in label form for every word that describes these
layers up to a linear isometry. -/
theorem chart_of_word {C : Charts} (hc : C.valid) {S : Set Point} {x : Point} (hx : x ∈ S)
    {σ : ℤ → Fin 3} {f : Point ≃ᵢ Point} {U : Set Point} {φ : Point → Point} (fx : f x = 0)
    (φx : φ x = 0) (US : U ⊆ S) (full : S ∩ Metric.closedBall x C.collar ⊆ U) (inj : InjOn φ U)
    (cod : φ '' U ⊆ barlow σ) (onto : barlow σ ∩ Metric.closedBall 0 C.collar ⊆ φ '' U)
    (disp : ∀ y ∈ U, dist (f y) (φ y) ≤ C.ε) {a : ℤ → ℤ} (ha : IsWord a) (h0 : a 0 = 0)
    (T : Point ≃ₗᵢ[ℝ] Point) (hT : range (bar a (1,1)) = T '' barlow σ) :
    ∃ ψ, Regular.Chart S x C.collar C.ε a ψ := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  have key : ∀ i, ∃ u, (q3 a 0 i : ℝ) ≤ 3*C.collar^2 → u ∈ U ∧ T (φ u) = bar a (1,1) i := by
    intro i
    by_cases hi : (q3 a 0 i : ℝ) ≤ 3*C.collar^2
    · obtain ⟨p, hp, e⟩ := hT ▸ mem_range_self (f := bar a (1,1)) i
      rw [← Regular.dq_le_iff a 0 i (by linarith), dq_origin h0, ← e, T.norm_map] at hi
      obtain ⟨u, hu, rfl⟩ := onto ⟨hp, mem_closedBall_zero_iff.mpr hi⟩
      exact ⟨u, fun _ => ⟨hu, e⟩⟩
    · exact ⟨x, fun h => absurd h hi⟩
  choose ψ hψ using key
  have xU : x ∈ U := full ⟨hx, Metric.mem_closedBall_self (by linarith)⟩
  refine ⟨ψ, ha, ?_, fun i hi => US (hψ i hi).1, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hψ 0 (by rw [Regular.q3_self]; push_cast; positivity)
    refine inj h1 xU ?_
    rw [bar_origin h0] at h2
    rw [φx]
    exact (map_eq_zero_iff T T.injective).mp h2
  · intro i hi k hk e
    have h1 := (hψ i hi).2
    rw [e, (hψ k hk).2] at h1
    exact (bar_injective ha h1).symm
  · intro y hy hd
    have hyU : y ∈ U := full ⟨hy, Metric.mem_closedBall.mpr (by linarith)⟩
    obtain ⟨i, hi⟩ : T (φ y) ∈ range (bar a (1,1)) := hT ▸ ⟨_, cod ⟨y, hyU, rfl⟩, rfl⟩
    have hq : (q3 a 0 i : ℝ) ≤ 3*C.collar^2 := by
      rw [← Regular.dq_le_iff a 0 i (by linarith), dq_origin h0, hi, T.norm_map]
      have h1 := disp y hyU
      have h2 : dist (f y) 0 = dist y x := by rw [← fx, f.dist_eq]
      have h3 := dist_triangle (φ y) (f y) 0
      rw [dist_zero_right, dist_comm (φ y)] at h3
      linarith
    refine ⟨i, hq, inj (hψ i hq).1 hyU (T.injective ?_)⟩
    rw [(hψ i hq).2, hi]
  · refine ⟨f.trans T.toIsometryEquiv, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hψ i hi
    rw [← h2]
    change dist (T (f (ψ i))) (T (φ (ψ i))) ≤ _
    rw [T.dist_map]
    exact disp _ h1

/-- The letters of a Barlow word as integers. -/
theorem word_letters {σ : ℤ → Fin 3} (h : ∀ k, σ k ≠ σ (k+1)) :
    IsWord fun j => ((σ j).val : ℤ) := by
  intro j hd
  have h1 := (σ j).isLt
  have h2 := (σ (j+1)).isLt
  have h3 : (σ j).val ≠ (σ (j+1)).val := fun e => h j (Fin.ext e)
  dsimp only at hd
  omega

end Crystal.Main
