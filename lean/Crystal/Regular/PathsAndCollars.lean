-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ChartTransfer
public import Crystal.Regular.IdealPath
public import Crystal.Regular.IdealSum

/-! Far from the exceptional sites and the changes of type the stacking is a pure crystal. -/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

variable {Z G : Set E3} {x : E3} {r ε ρ : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}

/-! ### Collars of one type -/

theorem mem_G_of_not_bad {y : E3} (hy : y ∈ Z) (hB : y ∉ Bad Z G) : y ∈ G := by
  by_contra h
  exact hB (Or.inl ⟨hy, h⟩)

/-- Two regular sites in contact, one of them not exceptional, have the same type. -/
theorem same_type_of_not_bad {y y' : E3} (hy : y ∈ G) (hy' : y' ∈ G) (hc : Ct Z y y')
    (hB : y ∉ Bad Z G) : isH Z y ↔ isH Z y' := by
  by_contra h
  exact hB (Or.inr ⟨hy, y', hy', hc, h⟩)

/-- Without an exceptional site within distance `ρ + 2` all sites of the chart up to distance `ρ`
are regular and have the type of the base site. -/
theorem same_type (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) (hρ : 1 ≤ ρ) (hr : ρ+4 ≤ r)
    (hB : ∀ w ∈ Bad Z G, ρ+2 < dist x w) {i : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*ρ^2) :
    φ i ∈ G ∧ (isH Z (φ i) ↔ isH Z x) := by
  have hr5 : 5 ≤ r := by linarith
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(ρ+6/5)^2 := by rw [q3_self]; push_cast; positivity
  have hd : ∀ k : Ix, (q3 a 0 k : ℝ) ≤ 3*(ρ+6/5)^2 → (q3 a 0 k : ℝ) ≤ 3*r^2 :=
    fun k hk => dom_mono (by linarith) (by linarith) hk
  have hnb : ∀ k : Ix, (q3 a 0 k : ℝ) ≤ 3*(ρ+6/5)^2 → φ k ∉ Bad Z G := by
    intro k hk hb
    have h1 := h.dist_base_le hr5 hε (by linarith) (by linarith) hk
    rw [dist_comm] at h1
    linarith [hB _ hb]
  have key : ∀ k : Ix, Relation.ReflTransGen
      (fun p q => q3 a p q = 3 ∧ (q3 a 0 q : ℝ) ≤ 3*(ρ+6/5)^2) 0 k →
      (q3 a 0 k : ℝ) ≤ 3*(ρ+6/5)^2 ∧ φ k ∈ G ∧ (isH Z (φ k) ↔ isH Z x) := by
    intro k hk
    induction hk with
    | refl =>
      refine ⟨h0, mem_G_of_not_bad (h.mem 0 (hd 0 h0)) (hnb 0 h0), ?_⟩
      rw [h.base]
    | tail _ hpq ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have h4 := mem_G_of_not_bad (h.mem _ (hd _ hpq.2)) (hnb _ hpq.2)
      refine ⟨hpq.2, h4, ?_⟩
      rw [← h3]
      exact (same_type_of_not_bad h2 h4 ((h.contact_iff hε (hd _ h1) (hd _ hpq.2)).2 hpq.1)
        (hnb _ h1)).symm
  exact (key i (ideal_path h.word (by linarith) hi)).2

/-! ### Pure words -/

/-- Every layer contains a site whose planar distance from the origin is at most `1/√3`. -/
theorem exists_near_axis (ha : IsWord a) (j : ℤ) : ∃ k : Ix, k.2.2 = j ∧ q3 a 0 k ≤ 1 + 2*j^2 := by
  have hn := isNormal_red ha 0
  refine ⟨(mv a 0).symm (pole (red a 0) j), ?_, ?_⟩
  · have h1 := mv_layer a 0 ((mv a 0).symm (pole (red a 0) j))
    rw [Equiv.apply_symm_apply] at h1
    simpa [pole] using h1.symm
  · rw [← q3_mv a 0, mv_self, Equiv.apply_symm_apply]
    exact q3_pole_le hn.zero hn.bound j

/-- Without an exceptional site nearby all layers up to height `J` have the same type. -/
theorem same_layers (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) (hρ : 1 ≤ ρ) (hr : ρ+4 ≤ r)
    (hB : ∀ w ∈ Bad Z G, ρ+2 < dist x w) {J : ℕ} (hJ : 2/3*(J:ℝ)^2 + 1/3 ≤ ρ^2) {j : ℤ}
    (hj : |j| ≤ J) : (3:ℤ) ∣ a (j+1) - a (j-1) ↔ isH Z x := by
  obtain ⟨k, rfl, hk⟩ := exists_near_axis h.word j
  have h1 : (q3 a 0 k : ℝ) ≤ 1 + 2*(k.2.2:ℝ)^2 := by exact_mod_cast hk
  have h2 : (k.2.2:ℝ)^2 ≤ (J:ℝ)^2 := by
    have h3 : k.2.2^2 ≤ (J:ℤ)^2 := sq_le_sq' (abs_le.1 hj).1 (abs_le.1 hj).2
    exact_mod_cast h3
  have h4 : (q3 a 0 k : ℝ) ≤ 3*ρ^2 := by linarith
  rw [← h.isH_iff (by linarith) hε (dom_mono (by linarith) (by linarith) h4)]
  exact (same_type h hε hρ hr hB h4).2

/-- The crystal with the type of a site. -/
def crOf (Z : Set E3) (x : E3) : Cr := if isH Z x then .H else .F

/-- A word whose central layers all have the same type is the word of a pure crystal there, up to a
reflection of the letters. -/
theorem pure_word (ha : IsWord a) (q : Cr) (J : ℕ)
    (h : ∀ j : ℤ, |j| ≤ J → ((3:ℤ) ∣ a (j+1) - a (j-1) ↔ q = .H)) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ j : ℤ, |j| ≤ J+1 → (3:ℤ) ∣ a j - a 0 - c*off q j := by
  have h0 := ha 0
  rw [zero_add] at h0
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (3:ℤ) ∣ a 1 - a 0 - c := by
    have h1 : (a 1 - a 0) % 3 = 1 ∨ (a 1 - a 0) % 3 = 2 := by omega
    rcases h1 with h1 | h1
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  refine ⟨c, hc, ?_⟩
  -- two consecutive layers determine the next one, upwards and downwards
  have key : ∀ n : ℕ, n ≤ J →
      ((3:ℤ) ∣ a n - a 0 - c*off q n ∧ (3:ℤ) ∣ a (n+1) - a 0 - c*off q (n+1)) ∧
      ((3:ℤ) ∣ a (-n) - a 0 - c*off q (-n) ∧ (3:ℤ) ∣ a (-n-1) - a 0 - c*off q (-n-1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e0 := h 0 (by simp)
      have e1 := ha (-1)
      cases q with
      | F =>
        norm_num [off] at e0 e1 ⊢
        refine ⟨hc1, ?_⟩
        rcases hc with rfl | rfl <;> omega
      | H =>
        norm_num [off] at e0 e1 ⊢
        exact ⟨hc1, by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨⟨u0, u1⟩, d0, d1⟩ := ih (by omega)
      have e0 := h (n+1) (by rw [abs_le]; omega)
      have e1 := h (-(n+1)) (by rw [abs_le]; omega)
      have w0 := ha n
      have w1 := ha (n+1)
      have w2 := ha (-(n+1))
      have w3 := ha (-(n+1)-1)
      push_cast
      rw [show (n:ℤ)+1-1 = n by ring] at e0
      rw [show -((n:ℤ)+1)+1 = -n by ring] at e1 w2
      rw [show -((n:ℤ)+1)-1+1 = -(n+1) by ring] at w3
      rw [show -(n:ℤ)-1 = -(n+1) by ring] at d1
      cases q with
      | F =>
        simp only [off, reduceCtorEq, iff_false] at e0 e1 u0 u1 d0 d1 ⊢
        rcases hc with rfl | rfl <;> omega
      | H =>
        simp only [iff_true] at e0 e1
        have o1 : off .H ((n:ℤ)+1+1) = off .H n := by
          simp only [off, Int.even_add_one, not_not]
        have o2 : off .H (-((n:ℤ)+1)-1) = off .H (-n) := by
          simp only [off, even_neg, Int.even_sub_one, Int.even_add_one, not_not]
        rw [o1, o2]
        generalize c*off .H (n:ℤ) = p0 at *
        generalize c*off .H ((n:ℤ)+1) = p1 at *
        generalize c*off .H (-(n:ℤ)) = p2 at *
        generalize c*off .H (-((n:ℤ)+1)) = p3 at *
        omega
  intro j hj
  rcases Int.natAbs_eq j with e | e
  · rcases Nat.eq_zero_or_pos j.natAbs with e0 | e0
    · rw [Int.natAbs_eq_zero.1 e0]
      exact_mod_cast (key 0 (Nat.zero_le _)).1.1
    · have h1 := (key (j.natAbs - 1) (by rw [abs_le] at hj; omega)).1.2
      rwa [show ((j.natAbs - 1 : ℕ):ℤ) + 1 = j by omega] at h1
  · rcases Nat.eq_zero_or_pos j.natAbs with e0 | e0
    · rw [Int.natAbs_eq_zero.1 e0]
      exact_mod_cast (key 0 (Nat.zero_le _)).1.1
    · have h1 := (key (j.natAbs - 1) (by rw [abs_le] at hj; omega)).2.2
      rwa [show -((j.natAbs - 1 : ℕ):ℤ) - 1 = j by omega] at h1

/-- Without an exceptional site nearby the word of the chart is the word of a pure crystal up to
height `J + 1`, up to a reflection of the letters. -/
theorem pure_collar (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) (hρ : 1 ≤ ρ) (hr : ρ+4 ≤ r)
    (hB : ∀ w ∈ Bad Z G, ρ+2 < dist x w) {J : ℕ} (hJ : 2/3*(J:ℝ)^2 + 1/3 ≤ ρ^2) :
    (∀ j : ℤ, |j| ≤ J → fw a j = fw a 0) ∧ ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ j : ℤ, |j| ≤ J+1 → (3:ℤ) ∣ a j - a 0 - c*off (crOf Z x) j := by
  have h1 := fun (j : ℤ) (hj : |j| ≤ J) => same_layers h hε hρ hr hB hJ hj
  constructor
  · intro j hj
    have h2 := h1 0 (by simp)
    unfold fw
    simp only [h1 j hj, h2]
  · refine pure_word h.word _ J fun j hj => ?_
    rw [h1 j hj]
    unfold crOf
    split_ifs with h2 <;> simp [h2]

/-- The rotation by a half turn about the stacking axis for `c = -1`, the identity for `c = 1`. -/
def turn (c : ℤ) (v : E3) : E3 := !₂[c*v 0, c*v 1, v 2]

/-- The change of indices from the pure crystal to a stacking with the same central layers. -/
def pureEquiv (a : ℤ → ℤ) (q : Cr) (c : ℤ) (hc : c*c = 1) : Ix ≃ Ix where
  toFun i := (c*i.1 - (a i.2.2 - a 0 - c*off q i.2.2)/3,
    c*i.2.1 - (a i.2.2 - a 0 - c*off q i.2.2)/3, i.2.2)
  invFun i := (c*(i.1 + (a i.2.2 - a 0 - c*off q i.2.2)/3),
    c*(i.2.1 + (a i.2.2 - a 0 - c*off q i.2.2)/3), i.2.2)
  left_inv i := by
    ext
    · linear_combination i.1*hc
    · linear_combination i.2.1*hc
    · rfl
  right_inv i := by
    ext
    · linear_combination (i.1 + (a i.2.2 - a 0 - c*off q i.2.2)/3)*hc
    · linear_combination (i.2.1 + (a i.2.2 - a 0 - c*off q i.2.2)/3)*hc
    · rfl

/-- The central layers of the stacking are those of the pure crystal, up to a translation and a half
turn about the axis. -/
theorem bar_pureEquiv (z : ℝ × ℝ) {q : Cr} {c : ℤ} (hc : c*c = 1) {i : Ix}
    (h : (3:ℤ) ∣ a i.2.2 - a 0 - c*off q i.2.2) :
    bar a z (pureEquiv a q c hc i) - bar a z 0 = turn c (pt q z i) := by
  obtain ⟨t, ht⟩ := h
  have h1 : (a i.2.2 - a 0 - c*off q i.2.2)/3 = t := by omega
  have h2 : (a i.2.2 : ℝ) = a 0 + c*off q i.2.2 + 3*t := by
    have h3 : a i.2.2 = a 0 + c*off q i.2.2 + 3*t := by linarith
    rw [h3]; push_cast; ring
  ext l
  fin_cases l <;> simp [bar, turn, pt, pureEquiv, h1, h2] <;> ring

/-- Without an exceptional site nearby the chart maps to a pure crystal: there is a change of indices
that keeps the layers, fixes the origin and turns the layers up to height `J + 1` into those of the
crystal with the type of the site, up to a half turn about the axis. -/
theorem pure_patch (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) (hρ : 1 ≤ ρ) (hr : ρ+4 ≤ r)
    (hB : ∀ w ∈ Bad Z G, ρ+2 < dist x w) {J : ℕ} (hJ : 2/3*(J:ℝ)^2 + 1/3 ≤ ρ^2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∃ e : Ix ≃ Ix, e 0 = 0 ∧ (∀ i, (e i).2.2 = i.2.2) ∧
      ∀ i : Ix, |i.2.2| ≤ J+1 → ∀ z : ℝ × ℝ,
        bar a z (e i) - bar a z 0 = turn c (pt (crOf Z x) z i) := by
  obtain ⟨-, c, hc, h1⟩ := pure_collar h hε hρ hr hB hJ
  have hcc : c*c = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨c, hc, pureEquiv a (crOf Z x) c hcc, ?_, fun i => rfl, fun i hi z =>
    bar_pureEquiv z hcc (h1 _ hi)⟩
  have h2 : off (crOf Z x) 0 = 0 := by cases crOf Z x <;> simp [off]
  simp [pureEquiv, h2]

/-! ### Reference lengths -/

theorem isBasal_comm {y y' : E3} : isBasal Z y y' ↔ isBasal Z y' y := by
  unfold isBasal
  constructor <;> rintro ⟨w, w', h1, h2, h3, h4, h5⟩ <;> exact ⟨w, w', h3, h4, h1, h2, h5⟩

theorem ct_comm {y y' : E3} : Ct Z y y' ↔ Ct Z y' y := by
  unfold Ct
  rw [dist_comm y y', ne_comm]
  tauto

/-- Far from the exceptional sites both ends of a contact are regular and have the same type. -/
theorem refLen_far {L₀ : ℝ} (hL : 0 ≤ L₀) {y y' : E3} (hc : Ct Z y y')
    (hB : ¬ ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀) :
    y ∈ G ∧ y' ∈ G ∧ (isH Z y ↔ isH Z y') := by
  have h1 : y ∉ Bad Z G := fun h => hB ⟨y, h, Or.inl (by rw [dist_self]; exact hL)⟩
  have h2 : y' ∉ Bad Z G := fun h => hB ⟨y', h, Or.inr (by rw [dist_self]; exact hL)⟩
  have h3 := mem_G_of_not_bad hc.1 h1
  have h4 := mem_G_of_not_bad hc.2.1 h2
  exact ⟨h3, h4, same_type_of_not_bad h3 h4 hc h1⟩

/-- The reference length does not depend on the orientation of the contact. -/
theorem refLen_comm {L₀ zF : ℝ} {zH : ℝ × ℝ} (hL : 0 ≤ L₀) {y y' : E3} (hc : Ct Z y y') :
    refLen Z G L₀ zF zH y y' = refLen Z G L₀ zF zH y' y := by
  have h1 : (∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀) ↔
      ∃ w ∈ Bad Z G, dist y' w ≤ L₀ ∨ dist y w ≤ L₀ := by simp only [or_comm]
  unfold refLen
  by_cases hB : ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀
  · rw [ite_eq_left hB, ite_eq_left (h1.1 hB)]
  · rw [ite_eq_right hB, ite_eq_right (fun h => hB (h1.2 h))]
    have h2 := (refLen_far hL hc hB).2.2
    simp only [h2, isBasal_comm (y := y)]

end Crystal.Regular
