-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.PureBall
public import Crystal.Paths.MatchCharts

/-! Types of sites, basal contacts and reference lengths, read off from a labelling. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 IsChart IsLab Adz B dist_near dist_compare dist_sq_one)

variable {Z G : Set E3} {τ E L₀ zF : ℝ} {zH z : ℝ × ℝ} {q : Cr} {i j k l : Ix} {n : ℕ}
  {ψ Ψ : Ix → E3}

/-- The distance of two labels in the unit crystal in terms of the distance of their images. -/
theorem unit_dist_bounds (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsChart q z Z τ E j ψ)
    (hk : dsq3 q j k ≤ 12) (hl : dsq3 q j l ≤ 12) :
    0 ≤ dist (pt q (1,1) k) (pt q (1,1) l) ∧
      dist (pt q (1,1) k) (pt q (1,1) l)^2 = (dsq3 q k l : ℝ)/3 ∧
      dist (ψ k) (ψ l) ≤ 1.005*dist (pt q (1,1) k) (pt q (1,1) l) + 0.01 ∧
      0.995*dist (pt q (1,1) k) (pt q (1,1) l) - 0.01 ≤ dist (ψ k) (ψ l) := by
  obtain ⟨g, hg⟩ := h.near
  have h1 := dist_near (hg k hk) (hg l hl)
  have h2 := dist_compare hz k l
  rw [abs_le] at h1 h2
  exact ⟨dist_nonneg, dist_sq_one q k l, by linarith, by linarith⟩

/-- Contacts inside a chart. -/
theorem chart_contact (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsChart q z Z τ E j ψ)
    (hk : dsq3 q j k ≤ 12) (hl : dsq3 q j l ≤ 12) : Ct Z (ψ k) (ψ l) ↔ dsq3 q k l = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := unit_dist_bounds hz ht h hk hl
  constructor
  · rintro ⟨-, -, hne, hd⟩
    have h4 : (dsq3 q k l : ℝ) < 6 := by nlinarith
    have h5 : dsq3 q k l < 6 := by exact_mod_cast h4
    rcases Paths.dsq3_values h5.le with e | e | e
    · exact absurd (congrArg ψ e.2) hne
    · exact e
    · omega
  · intro hkl
    rw [hkl] at h1
    have h4 : dist (pt q (1,1) k) (pt q (1,1) l) = 1 := by
      push_cast at h1
      nlinarith
    rw [h4] at h2 h3
    refine ⟨h.mem k hk, h.mem l hl, fun he => ?_, by linarith⟩
    rw [he, dist_self] at h3
    norm_num at h3

/-- Pairs at distance near `√(8/3)` inside a chart. -/
theorem chart_cap (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsChart q z Z τ E j ψ)
    (hk : dsq3 q j k ≤ 12) (hl : dsq3 q j l ≤ 12) : Cap (ψ k) (ψ l) ↔ dsq3 q k l = 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := unit_dist_bounds hz ht h hk hl
  constructor
  · rintro ⟨hd1, hd2⟩
    have h4 : (6 : ℝ) < dsq3 q k l := by nlinarith
    have h5 : (dsq3 q k l : ℝ) < 9 := by nlinarith
    have h6 : 6 < dsq3 q k l := by exact_mod_cast h4
    have h7 : dsq3 q k l < 9 := by exact_mod_cast h5
    rw [dsq3_eq_q3] at h6 h7 ⊢
    rcases table (isWord_off q) h7 with e | e | e | e <;> omega
  · intro hkl
    rw [hkl] at h1
    push_cast at h1
    have h4 : 1.63 < dist (pt q (1,1) k) (pt q (1,1) l) := by nlinarith
    have h5 : dist (pt q (1,1) k) (pt q (1,1) l) < 1.64 := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- The contacts of the centre of a chart are the images of the contacts of its label. -/
theorem chart_exists_contact (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200)
    (h : IsChart q z Z τ E j ψ) {w : E3} (hw : Ct Z (ψ j) w) :
    ∃ k, dsq3 q j k = 3 ∧ ψ k = w := by
  obtain ⟨k, hk, rfl⟩ := h.onto w hw.2.1 (by
    have := hw.2.2.2
    rw [dist_comm]
    norm_num at this ⊢
    exact this)
  have hk12 : dsq3 q j k ≤ 12 := (Paths.mem_star.1 hk).trans (by norm_num)
  exact ⟨k, (chart_contact hz ht h (by simp) hk12).1 hw, rfl⟩

theorem off_H_aligned (j : ℤ) : (3:ℤ) ∣ off .H (j+1) - off .H (j-1) := by
  have h : off .H (j+1) = off .H (j-1) := by
    simp only [off, Int.even_add_one, Int.even_sub_one]
  rw [h, sub_self]
  exact dvd_zero 3

/-- The centre of a chart into the hexagonal crystal has a hexagonal environment, and the centre of
a chart into the cubic crystal does not. -/
theorem chart_isH (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsChart q z Z τ E j ψ) :
    isH Z (ψ j) ↔ q = .H := by
  constructor
  · rintro ⟨w, w', h1, h2, h3⟩
    obtain ⟨k, hk, rfl⟩ := chart_exists_contact hz ht h h1
    obtain ⟨l, hl, rfl⟩ := chart_exists_contact hz ht h h2
    have h4 := (chart_cap hz ht h (by omega) (by omega)).1 h3
    rw [dsq3_eq_q3] at hk hl h4
    obtain ⟨h5, h6⟩ := cap_layers (isWord_off q) hk hl h4
    cases q with
    | H => rfl
    | F =>
      simp only [off] at h6
      omega
  · rintro rfl
    have h1 : dsq3 .H j (j.1+1, j.2.1, j.2.2) = 3 := by simp [dsq3]
    rw [dsq3_eq_q3] at h1
    obtain ⟨p, p', h2, h3, -, -, h4⟩ :=
      ideal_basal (isWord_off .H) (off_H_aligned _) h1 rfl
    rw [← dsq3_eq_q3] at h2 h3 h4
    exact ⟨ψ p, ψ p', (chart_contact hz ht h (by simp) (by omega)).2 h2,
      (chart_contact hz ht h (by simp) (by omega)).2 h3,
      (chart_cap hz ht h (by omega) (by omega)).2 h4⟩

/-- In a chart into the hexagonal crystal the basal contacts of the centre are those inside its
layer. -/
theorem chart_isBasal {z : ℝ × ℝ} (hz : Adz .H (1/1000) z) (ht : τ ≤ 1/200)
    (h : IsChart .H z Z τ E j ψ) (hk : dsq3 .H j k = 3) :
    isBasal Z (ψ j) (ψ k) ↔ k.2.2 = j.2.2 := by
  constructor
  · rintro ⟨w, w', h1, h2, h3, h4, h5⟩
    obtain ⟨p, hp, rfl⟩ := chart_exists_contact hz ht h h1
    obtain ⟨p', hp', rfl⟩ := chart_exists_contact hz ht h h2
    have h6 := (chart_contact hz ht h (by omega) (by omega)).1 h3
    have h7 := (chart_contact hz ht h (by omega) (by omega)).1 h4
    have h8 := (chart_cap hz ht h (by omega) (by omega)).1 h5
    rw [dsq3_eq_q3] at hp hp' h6 h7 h8
    have h9 := (cap_layers (isWord_off .H) hp hp' h8).1
    have h10 := (cap_layers (isWord_off .H) h6 h7 h8).1
    omega
  · intro hl
    have hk' := hk
    rw [dsq3_eq_q3] at hk'
    obtain ⟨p, p', h2, h3, h4, h5, h6⟩ :=
      ideal_basal (isWord_off .H) (off_H_aligned _) hk' hl
    rw [← dsq3_eq_q3] at h2 h3 h4 h5 h6
    exact ⟨ψ p, ψ p', (chart_contact hz ht h (by simp) (by omega)).2 h2,
      (chart_contact hz ht h (by simp) (by omega)).2 h3,
      (chart_contact hz ht h (by omega) (by omega)).2 h4,
      (chart_contact hz ht h (by omega) (by omega)).2 h5,
      (chart_cap hz ht h (by omega) (by omega)).2 h6⟩

/-- Every labelled site has the type of the crystal. -/
theorem label_isH (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsLab q z Z τ E i n Ψ)
    (hj : j ∈ B q i n) : isH Z (Ψ j) ↔ q = .H := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  rw [← he j (Paths.mem_star.2 (by simp))]
  exact chart_isH hz ht hψ

/-- The images of a contact of the labelled ball are in contact. -/
theorem label_contact (hz : Adz q (1/1000) z) (ht : τ ≤ 1/200) (h : IsLab q z Z τ E i n Ψ)
    (hj : j ∈ B q i n) (hk : dsq3 q j k = 3) : Ct Z (Ψ j) (Ψ k) := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  rw [← he j (Paths.mem_star.2 (by simp)), ← he k (Paths.mem_star.2 hk.le)]
  exact (chart_contact hz ht hψ (by simp) (by omega)).2 hk

/-- A contact of the hexagonal crystal is basal exactly when it lies in one layer. -/
theorem label_isBasal {z : ℝ × ℝ} (hz : Adz .H (1/1000) z) (ht : τ ≤ 1/200)
    (h : IsLab .H z Z τ E i n Ψ) (hj : j ∈ B .H i n) (hk : dsq3 .H j k = 3) :
    isBasal Z (Ψ j) (Ψ k) ↔ k.2.2 = j.2.2 := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  rw [← he j (Paths.mem_star.2 (by simp)), ← he k (Paths.mem_star.2 hk.le)]
  exact chart_isBasal hz ht hψ hk

/-- Far from the exceptional sites the reference length of a labelled contact is its length in the
relaxed crystal. -/
theorem label_refLen (hz : Adz q (1/1000) (zOf zF zH q)) (ht : τ ≤ 1/200)
    (h : IsLab q (zOf zF zH q) Z τ E i n Ψ) (hj : j ∈ B q i n) (hk : dsq3 q j k = 3)
    (hB : ∀ w ∈ Bad Z G, L₀ < dist (Ψ j) w ∧ L₀ < dist (Ψ k) w) :
    refLen Z G L₀ zF zH (Ψ j) (Ψ k) = dz q (zOf zF zH q) j k := by
  have h0 := Paths.adz_bounds hz
  have h1 := abs_le.1 hz.2.1
  rw [refLen_of_far hB, dz, dist_contact_eq h0.1.le (by linarith) h0.2.1.le hk]
  have h2 := label_isH hz ht h hj
  cases q with
  | F => rw [ite_eq_right (by rw [h2]; simp)]; exact (ite_self _).symm
  | H =>
    rw [ite_eq_left (h2.2 rfl)]
    simp only [label_isBasal hz ht h hj hk]
    rfl

/-- Far from the exceptional sites the deviation of a labelled contact from its reference length is
its strain relative to the relaxed crystal. -/
theorem label_dd (hz : Adz q (1/1000) (zOf zF zH q)) (ht : τ ≤ 1/200)
    (h : IsLab q (zOf zF zH q) Z τ E i n Ψ) (hj : j ∈ B q i n) (hk : dsq3 q j k = 3)
    (hB : ∀ w ∈ Bad Z G, L₀ < dist (Ψ j) w ∧ L₀ < dist (Ψ k) w) :
    dd Z G L₀ zF zH (Ψ j) (Ψ k) = dist (Ψ j) (Ψ k) - dz q (zOf zF zH q) j k := by
  rw [dd, label_refLen hz ht h hj hk hB]

end Crystal.Tail
