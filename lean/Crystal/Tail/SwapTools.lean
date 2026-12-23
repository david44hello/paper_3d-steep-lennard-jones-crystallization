-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.LabelTypes
public import Crystal.Tail.MarkCounts
public import Crystal.Paths.Labelling
public import Crystal.Regular.StackingIdentity

/-! Points of a separated set in a ball, balls of the contact graph and translated labellings. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular Crystal.Paths

variable {Λ : AddSubgroup E3} {Z : Set E3} {q : Cr} {z : ℝ × ℝ} {τ E ρ : ℝ} {m n : ℕ} {i : Ix}
  {φ Ψ : Ix → E3} {x y : E3}

/-! ### Points in a ball -/

/-- A separated set has finitely many points in every ball. -/
theorem finite_ball (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (ρ : ℝ) :
    (Z ∩ closedBall x ρ).Finite :=
  (ball_count hZ x (abs_nonneg ρ)).1.subset
    (inter_subset_inter_right Z (closedBall_subset_closedBall (le_abs_self ρ)))

/-- The points of a separated set in a ball. -/
def ballPts (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (ρ : ℝ) : Finset E3 :=
  (finite_ball hZ x ρ).toFinset

theorem mem_ballPts {hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y} :
    y ∈ ballPts hZ x ρ ↔ y ∈ Z ∧ dist y x ≤ ρ := by
  simp [ballPts]

theorem card_ballPts (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (hρ : 0 ≤ ρ) :
    ((ballPts hZ x ρ).card : ℝ) ≤ (4*ρ+2)^3 := by
  have h := (ball_count hZ x hρ).2
  rwa [ncard_eq_toFinset_card _ (finite_ball hZ x ρ)] at h

/-! ### Balls of the contact graph -/

theorem XB_sub (hx : x ∈ Z) (n : ℕ) : XB Z x n ⊆ Z := by
  cases n with
  | zero => rintro y rfl; exact hx
  | succ n => exact fun y hy => hy.1

theorem XB_dist (h : y ∈ XB Z x n) : dist y x ≤ 1.1*n := by
  induction n generalizing y with
  | zero => obtain rfl : y = x := h; simp
  | succ n ih =>
    obtain ⟨-, y₀, h1, h2⟩ := h
    have h3 := dist_triangle y y₀ x
    have h4 := ih h1
    push_cast
    norm_num at h2 h4 ⊢
    linarith

theorem XB_cons {y₀ : E3} (h0 : y₀ ∈ Z) (h1 : dist y₀ x < 11/10) (h : y ∈ XB Z y₀ n) :
    y ∈ XB Z x (n+1) := by
  induction n generalizing y with
  | zero => obtain rfl : y = y₀ := h; exact ⟨h0, x, rfl, h1⟩
  | succ n ih =>
    obtain ⟨h2, y₁, h3, h4⟩ := h
    exact ⟨h2, y₁, ih h3, h4⟩

/-- Balls of the contact graph are symmetric. -/
theorem XB_symm (hx : x ∈ Z) (h : y ∈ XB Z x n) : x ∈ XB Z y n := by
  induction n generalizing y with
  | zero => exact (show y = x from h).symm
  | succ n ih =>
    obtain ⟨-, y₀, h1, h2⟩ := h
    exact XB_cons (XB_sub hx n h1) (by rwa [dist_comm]) (ih h1)

/-! ### Labellings -/

/-- A translation that preserves the point set carries charts to charts. -/
theorem IsChart.translate {l : E3} (hl : ∀ y, l + y ∈ Z ↔ y ∈ Z) (h : IsChart q z Z τ E i φ) :
    IsChart q z Z τ E i fun k => l + φ k := by
  refine ⟨fun k hk => (hl _).2 (h.mem k hk), ?_, fun y hy hd => ?_, fun k k' h1 h2 h3 => ?_⟩
  · obtain ⟨g, hg⟩ := h.near
    refine ⟨g.trans (IsometryEquiv.addLeft l), fun k hk => ?_⟩
    rw [IsometryEquiv.trans_apply, IsometryEquiv.addLeft_apply, dist_add_left]
    exact hg k hk
  · obtain ⟨k, hk, he⟩ := h.onto (-l + y) (by rw [← hl]; simpa using hy) (by
      rw [← dist_add_left l]; simpa using hd)
    exact ⟨k, hk, by simp only [he]; abel⟩
  · rw [dist_add_left]
    exact h.strain k k' h1 h2 h3

/-- A translation that preserves the point set carries labellings to labellings. -/
theorem IsLab.translate {l : E3} (hl : ∀ y, l + y ∈ Z ↔ y ∈ Z) (h : IsLab q z Z τ E i m Ψ) :
    IsLab q z Z τ E i m fun k => l + Ψ k := fun j hj => by
  obtain ⟨ψ, h1, h2⟩ := h j hj
  exact ⟨_, IsChart.translate hl h1, fun k hk => by simp only [h2 k hk]⟩

/-- The type of a labelled site is the type of the crystal. -/
theorem label_crOf (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsLab q z Z τ E i n Ψ) {j : Ix}
    (hj : j ∈ B q i n) : crOf Z (Ψ j) = q := by
  have h1 := label_isH hz ht h hj
  unfold crOf
  cases q with
  | F => exact ite_eq_right (by simp [h1])
  | H => exact ite_eq_left (h1.2 rfl)

theorem crOf_translate (hZ : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) (x : E3) :
    crOf Z (l + x) = crOf Z x := by
  unfold crOf
  simp only [hZ.isH hl]

end Crystal.Tail
