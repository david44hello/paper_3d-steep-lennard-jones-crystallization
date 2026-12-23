-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.IdealCells

/-! Contacts, types and cells near a regular site are read off from its chart. -/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

/-! ### Distances in the ideal stacking -/

variable {a : ℤ → ℤ}

/-- The distance of two sites in the unit stacking. -/
def dq (a : ℤ → ℤ) (i k : Ix) : ℝ := dist (bar a (1,1) i) (bar a (1,1) k)

theorem dq_sq (a : ℤ → ℤ) (i k : Ix) : dq a i k^2 = (q3 a i k : ℝ)/3 := bar_dist_sq_one a i k

theorem dq_nonneg (a : ℤ → ℤ) (i k : Ix) : 0 ≤ dq a i k := dist_nonneg

theorem dq_comm (a : ℤ → ℤ) (i k : Ix) : dq a i k = dq a k i := dist_comm _ _

theorem dq_triangle (a : ℤ → ℤ) (i k l : Ix) : dq a i l ≤ dq a i k + dq a k l :=
  dist_triangle _ _ _

/-- The condition `q3 a i k ≤ 3 ρ ^ 2` bounds the distance by `ρ`. -/
theorem dq_le_iff (a : ℤ → ℤ) (i k : Ix) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dq a i k ≤ ρ ↔ (q3 a i k : ℝ) ≤ 3*ρ^2 := by
  have h1 := dq_sq a i k
  have h2 := dq_nonneg a i k
  constructor
  · intro h; nlinarith
  · intro h; exact abs_le_of_sq_le_sq' (by linarith) hρ |>.2

theorem dq_contact {i k : Ix} (h : q3 a i k = 3) : dq a i k = 1 := by
  have h1 := dq_sq a i k
  rw [h] at h1
  have h2 := dq_nonneg a i k
  norm_num at h1
  rcases h1 with h1 | h1
  · exact h1
  · linarith

theorem dq_partner {i k : Ix} (h : q3 a i k = 6) : dq a i k ≤ 1.42 := by
  rw [dq_le_iff a i k (by norm_num), h]; norm_num

/-! ### Distances in the chart -/

variable {Z : Set E3} {x : E3} {r ε : ℝ} {φ : Ix → E3}

/-- The chart changes distances by at most twice its tolerance. -/
theorem Chart.abs_dist_sub_le (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) {k k' : Ix}
    (hk : (q3 a 0 k : ℝ) ≤ 3*r^2) (hk' : (q3 a 0 k' : ℝ) ≤ 3*r^2) :
    |dist (φ k) (φ k') - dq a k k'| ≤ 1/25 := by
  obtain ⟨g, hg⟩ := h.near
  have h1 := hg k hk
  have h2 := hg k' hk'
  have h3 := dist_dist_dist_le (g (φ k)) (g (φ k')) (bar a (1,1) k) (bar a (1,1) k')
  rw [g.dist_eq, Real.dist_eq] at h3
  exact h3.trans (by linarith)

theorem Chart.zero_mem (hr : 5 ≤ r) : (q3 a 0 0 : ℝ) ≤ 3*r^2 := by
  rw [q3_self]; push_cast; positivity

theorem dom_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') {i : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*ρ^2) :
    (q3 a 0 i : ℝ) ≤ 3*ρ'^2 := by nlinarith

/-- A site at distance at most `d` from a site of the patch of radius `ρ` lies in the patch of
radius `ρ + d`. -/
theorem dom_step {ρ d : ℝ} (h0 : 0 ≤ ρ) {i k : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*ρ^2)
    (hd : dq a i k ≤ d) : (q3 a 0 k : ℝ) ≤ 3*(ρ+d)^2 := by
  have h1 := dq_nonneg a i k
  rw [← dq_le_iff a 0 i h0] at hi
  rw [← dq_le_iff a 0 k (by linarith)]
  linarith [dq_triangle a 0 i k]

theorem dom_contact {ρ : ℝ} (h0 : 0 ≤ ρ) {i k : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*ρ^2)
    (hk : q3 a i k = 3) : (q3 a 0 k : ℝ) ≤ 3*(ρ+1)^2 := dom_step h0 hi (dq_contact hk).le

/-- The contacts inside the chart. -/
theorem Chart.contact_iff (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) {k k' : Ix}
    (hk : (q3 a 0 k : ℝ) ≤ 3*r^2) (hk' : (q3 a 0 k' : ℝ) ≤ 3*r^2) :
    Ct Z (φ k) (φ k') ↔ q3 a k k' = 3 := by
  have h1 := abs_le.1 (h.abs_dist_sub_le hε hk hk')
  have h2 := dq_sq a k k'
  have h3 := dq_nonneg a k k'
  constructor
  · rintro ⟨-, -, hne, hd⟩
    have h4 : dq a k k' ≤ 1.14 := by linarith
    have h5 : (q3 a k k' : ℝ) < 4 := by nlinarith
    have h6 : q3 a k k' < 4 := by exact_mod_cast h5
    rcases table h.word (show q3 a k k' < 9 by linarith) with h7 | h7 | h7 | h7
    · exact absurd (congrArg φ h7.2) hne
    · exact h7.1
    · omega
    · omega
  · intro hq
    refine ⟨h.mem k hk, h.mem k' hk', fun he => ?_, ?_⟩
    · have := h.inj hk hk' he
      rw [this, q3_self] at hq
      exact absurd hq (by norm_num)
    · rw [dq_contact hq] at h1
      norm_num at h1 ⊢
      linarith

/-- The pairs at distance near `√(8/3)` inside the chart. -/
theorem Chart.cap_iff (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) {k k' : Ix}
    (hk : (q3 a 0 k : ℝ) ≤ 3*r^2) (hk' : (q3 a 0 k' : ℝ) ≤ 3*r^2) :
    Cap (φ k) (φ k') ↔ q3 a k k' = 8 := by
  have h1 := abs_le.1 (h.abs_dist_sub_le hε hk hk')
  have h2 := dq_sq a k k'
  have h3 := dq_nonneg a k k'
  constructor
  · rintro ⟨hd1, hd2⟩
    have h4 : dq a k k' ≤ 1.72 := by linarith
    have h5 : 1.46 ≤ dq a k k' := by linarith
    have h6 : (q3 a k k' : ℝ) < 9 := by nlinarith
    have h7 : (6 : ℝ) < q3 a k k' := by nlinarith
    have h6' : q3 a k k' < 9 := by exact_mod_cast h6
    have h7' : 6 < q3 a k k' := by exact_mod_cast h7
    rcases table h.word h6' with h8 | h8 | h8 | h8 <;> omega
  · intro hq
    rw [hq] at h2
    have h4 : 1.63 ≤ dq a k k' := by
      by_contra h'; push Not at h'; norm_num at h2; nlinarith
    have h5 : dq a k k' ≤ 1.635 := by
      by_contra h'; push Not at h'; norm_num at h2; nlinarith
    constructor <;> linarith

/-- The contacts of a site of the chart are its contacts in the ideal stacking. -/
theorem Chart.contacts_bijOn (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) : BijOn φ {k | q3 a i k = 3} {y | Ct Z (φ i) y} := by
  have hi' : (q3 a 0 i : ℝ) ≤ 3*r^2 := dom_mono (by linarith) (by linarith) hi
  have hd : ∀ k, q3 a i k = 3 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    dom_mono (by linarith) (by linarith) (dom_contact (by linarith) hi hk)
  refine ⟨fun k hk => (h.contact_iff hε hi' (hd k hk)).2 hk,
    fun k hk k' hk' he => h.inj (hd k hk) (hd k' hk') he, ?_⟩
  intro y hy
  have h1 := abs_le.1 (h.abs_dist_sub_le hε hi' (Chart.zero_mem hr))
  rw [h.base, dq_comm] at h1
  have h2 := (dq_le_iff a 0 i (by linarith)).2 hi
  have h3 : dist y (φ i) < 1.1 := by rw [dist_comm]; exact hy.2.2.2
  obtain ⟨k, hk, rfl⟩ := h.surj y hy.2.1 (by linarith [dist_triangle y (φ i) x])
  exact ⟨k, (h.contact_iff hε hi' hk).1 hy, rfl⟩

/-! ### The type of a site -/

/-- Two contacts of a site at squared distance `8/3` lie in the two adjacent layers. -/
theorem cap_layers (ha : IsWord a) {i k k' : Ix} (hk : q3 a i k = 3) (hk' : q3 a i k' = 3)
    (hq : q3 a k k' = 8) : ((k.2.2 = i.2.2 + 1 ∧ k'.2.2 = i.2.2 - 1) ∨
      (k.2.2 = i.2.2 - 1 ∧ k'.2.2 = i.2.2 + 1)) ∧ (3:ℤ) ∣ a k'.2.2 - a k.2.2 := by
  have h1 : |k.2.2 - i.2.2| ≤ 1 := by
    rcases table ha (show q3 a i k < 9 by omega) with h | h | h | h
    · omega
    · exact h.2
    · omega
    · omega
  have h2 : |k'.2.2 - i.2.2| ≤ 1 := by
    rcases table ha (show q3 a i k' < 9 by omega) with h | h | h | h
    · omega
    · exact h.2
    · omega
    · omega
  have h3 : |k'.2.2 - k.2.2| = 2 ∧ (3:ℤ) ∣ a k'.2.2 - a k.2.2 := by
    rcases table ha (show q3 a k k' < 9 by omega) with h | h | h | h
    · omega
    · omega
    · omega
    · exact ⟨h.2.1, h.2.2.1⟩
  refine ⟨?_, h3.2⟩
  have h4 := h3.1
  rw [abs_le] at h1 h2
  rw [abs_eq (by norm_num)] at h4
  omega

/-- The finite check behind the types: in a hexagonal environment the contacts of the origin inside
its layer have common contacts with it above and below. -/
theorem check_hex : ∀ x ∈ ({1,2} : Finset ℤ), ∀ k ∈ star x x, k.2.2 = 0 →
    ∃ p ∈ star x x, ∃ p' ∈ star x x, q3 (cw x x) k p = 3 ∧ q3 (cw x x) k p' = 3 ∧
      q3 (cw x x) p p' = 8 := by decide +kernel

theorem check_star_flat : ∀ x ∈ ({1,2} : Finset ℤ), ∀ y ∈ ({1,2} : Finset ℤ),
    ((1,0,0) : Ix) ∈ star x y := by decide

/-- In a hexagonal layer the contacts inside the layer have common contacts with the site above and
below it. -/
theorem ideal_basal (ha : IsWord a) {i k : Ix} (ht : (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1))
    (hk : q3 a i k = 3) (hl : k.2.2 = i.2.2) : ∃ p p', q3 a i p = 3 ∧ q3 a i p' = 3 ∧
      q3 a k p = 3 ∧ q3 a k p' = 3 ∧ q3 a p p' = 8 := by
  have h := isNormal_red ha i
  have hsub := (check_star_card _ h.one _ h.neg).2.2.1
  rw [contact_mv_iff ha] at hk
  have h1 := check_hex _ h.one (mv a i k)
  rw [← red_eq_iff] at ht
  have h2 : ∀ q ∈ star (red a i 1) (red a i (-1)), |q.2.2| ≤ 1 := fun q hq =>
    layer_of_nearBox (hsub hq)
  rw [← ht] at hk h2
  obtain ⟨p, hp, p', hp', e1, e2, e3⟩ := h1 hk (by rw [mv_layer, hl, sub_self])
  refine ⟨(mv a i).symm p, (mv a i).symm p', ?_, ?_, ?_, ?_, ?_⟩
  · rw [contact_mv_iff ha, Equiv.apply_symm_apply, ← ht]; exact hp
  · rw [contact_mv_iff ha, Equiv.apply_symm_apply, ← ht]; exact hp'
  · rw [← q3_mv a i, Equiv.apply_symm_apply, q3_cw h.zero (h2 _ hk) (h2 _ hp), ← ht]; exact e1
  · rw [← q3_mv a i, Equiv.apply_symm_apply, q3_cw h.zero (h2 _ hk) (h2 _ hp'), ← ht]; exact e2
  · rw [← q3_mv a i, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      q3_cw h.zero (h2 _ hp) (h2 _ hp'), ← ht]; exact e3

/-- A site of the chart is hexagonal exactly when the letters above and below it agree. -/
theorem Chart.isH_iff (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) :
    isH Z (φ i) ↔ (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1) := by
  have hb := h.contacts_bijOn hr hε hi
  have hd : ∀ k, q3 a i k = 3 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    dom_mono (by linarith) (by linarith) (dom_contact (by linarith) hi hk)
  constructor
  · rintro ⟨w, w', hw, hw', hc⟩
    obtain ⟨k, hk, rfl⟩ := hb.surjOn hw
    obtain ⟨k', hk', rfl⟩ := hb.surjOn hw'
    rw [h.cap_iff hε (hd k hk) (hd k' hk')] at hc
    obtain ⟨h1 | h1, h2⟩ := cap_layers h.word hk hk' hc <;> rw [h1.1, h1.2] at h2
    · rwa [dvd_sub_comm]
    · exact h2
  · intro ht
    have hn := isNormal_red h.word i
    have hs : q3 a i ((mv a i).symm (1,0,0)) = 3 := by
      rw [contact_mv_iff h.word, Equiv.apply_symm_apply]
      exact check_star_flat _ hn.one _ hn.neg
    obtain ⟨p, p', h1, h2, -, -, h3⟩ := ideal_basal h.word ht hs (by
      have := mv_layer a i ((mv a i).symm (1,0,0))
      rw [Equiv.apply_symm_apply] at this
      dsimp only at this
      omega)
    exact ⟨φ p, φ p', hb.mapsTo h1, hb.mapsTo h2, (h.cap_iff hε (hd p h1) (hd p' h2)).2 h3⟩

/-- The type of a site of the chart is the type of its layer. -/
theorem Chart.ff_eq (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) : ff Z (φ i) = fw a i.2.2 := by
  unfold ff fw
  simp only [h.isH_iff hr hε hi]

/-- The types and the contacts of a site are those of the ideal stacking. -/
theorem type_transfer (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) :
    (isH Z (φ i) ↔ (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1)) ∧
      BijOn φ {k | q3 a i k = 3} {y | Ct Z (φ i) y} :=
  ⟨h.isH_iff hr hε hi, h.contacts_bijOn hr hε hi⟩

/-- At a hexagonal site the basal contacts are those inside the layer. -/
theorem Chart.isBasal_iff (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i k : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) (hH : isH Z (φ i)) (hk : q3 a i k = 3) :
    isBasal Z (φ i) (φ k) ↔ k.2.2 = i.2.2 := by
  have hb := h.contacts_bijOn hr hε hi
  have hd : ∀ k, q3 a i k = 3 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    dom_mono (by linarith) (by linarith) (dom_contact (by linarith) hi hk)
  constructor
  · rintro ⟨w, w', hw, hw', hv, hv', hc⟩
    obtain ⟨p, hp, rfl⟩ := hb.surjOn hw
    obtain ⟨p', hp', rfl⟩ := hb.surjOn hw'
    rw [h.contact_iff hε (hd k hk) (hd p hp)] at hv
    rw [h.contact_iff hε (hd k hk) (hd p' hp')] at hv'
    rw [h.cap_iff hε (hd p hp) (hd p' hp')] at hc
    have h1 := (cap_layers h.word hp hp' hc).1
    have h2 := (cap_layers h.word hv hv' hc).1
    omega
  · intro hl
    obtain ⟨p, p', h1, h2, h3, h4, h5⟩ :=
      ideal_basal h.word ((h.isH_iff hr hε hi).1 hH) hk hl
    exact ⟨φ p, φ p', hb.mapsTo h1, hb.mapsTo h2, (h.contact_iff hε (hd k hk) (hd p h1)).2 h3,
      (h.contact_iff hε (hd k hk) (hd p' h2)).2 h4, (h.cap_iff hε (hd p h1) (hd p' h2)).2 h5⟩

/-! ### Cells -/

theorem Chart.card_image (h : Chart Z x r ε a φ) {T : Finset Ix}
    (hT : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) : (T.image φ).card = T.card :=
  Finset.card_image_of_injOn fun k hk k' hk' he => h.inj (hT k hk) (hT k' hk') he

/-- The tetrahedra inside the chart. -/
theorem Chart.isTet_image (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) {T : Finset Ix}
    (hT : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) : isTet Z (T.image φ) ↔ idTet a T := by
  unfold isTet idTet
  rw [h.card_image hT]
  refine and_congr_right fun _ => ?_
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun k hk => forall₂_congr fun k' hk' => ?_
  rw [h.contact_iff hε (hT k hk) (hT k' hk'), ne_eq, h.inj.eq_iff (hT k hk) (hT k' hk')]

/-- The octahedra inside the chart. -/
theorem Chart.isOct_image (h : Chart Z x r ε a φ) (hε : ε ≤ 1/50) {T : Finset Ix}
    (hT : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) : isOct Z (T.image φ) ↔ idOct a T := by
  unfold isOct idOct
  rw [h.card_image hT]
  refine and_congr_right fun _ => ?_
  have h1 : ((T.image φ : Finset E3) : Set E3) ⊆ Z := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact h.mem k (hT k hk)
  rw [and_iff_right h1]
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun k hk => ?_
  constructor
  · rintro ⟨y, ⟨hy1, hy2, hy3⟩, hy4⟩
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy1
    refine ⟨k', ⟨hk', fun e => hy2 (congrArg φ e), ?_⟩, ?_⟩
    · rwa [ne_eq, ← h.contact_iff hε (hT k hk) (hT k' hk')]
    · rintro l ⟨hl1, hl2, hl3⟩
      refine h.inj (hT l hl1) (hT k' hk') (hy4 (φ l) ⟨Finset.mem_image_of_mem φ hl1, ?_, ?_⟩)
      · exact fun e => hl2 (h.inj (hT l hl1) (hT k hk) e)
      · rwa [h.contact_iff hε (hT k hk) (hT l hl1)]
  · rintro ⟨k', ⟨hk', h2, h3⟩, h4⟩
    refine ⟨φ k', ⟨Finset.mem_image_of_mem φ hk', ?_, ?_⟩, ?_⟩
    · exact fun e => h2 (h.inj (hT k' hk') (hT k hk) e)
    · rwa [h.contact_iff hε (hT k hk) (hT k' hk')]
    · rintro y ⟨hy1, hy2, hy3⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy1
      refine congrArg φ (h4 l ⟨hl, fun e => hy2 (congrArg φ e), ?_⟩)
      rwa [ne_eq, ← h.contact_iff hε (hT k hk) (hT l hl)]

theorem Chart.mem_image_iff (h : Chart Z x r ε a φ) {T : Finset Ix}
    (hT : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) {i : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*r^2) :
    φ i ∈ T.image φ ↔ i ∈ T := by
  constructor
  · intro hm
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 hm
    rwa [← h.inj (hT k hk) hi he]
  · exact Finset.mem_image_of_mem φ

theorem Chart.image_inj (h : Chart Z x r ε a φ) {T T' : Finset Ix}
    (hT : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) (hT' : ∀ k ∈ T', (q3 a 0 k : ℝ) ≤ 3*r^2)
    (he : T.image φ = T'.image φ) : T = T' := by
  ext k
  constructor
  · intro hk
    exact (h.mem_image_iff hT' (hT k hk)).1 (he ▸ Finset.mem_image_of_mem φ hk)
  · intro hk
    exact (h.mem_image_iff hT (hT' k hk)).1 (he ▸ Finset.mem_image_of_mem φ hk)

/-- A finite set of sites close to the base site comes from a finite set of indices. -/
theorem Chart.exists_image (h : Chart Z x r ε a φ) {S : Finset E3}
    (hS : ∀ y ∈ S, y ∈ Z ∧ dist y x ≤ r - 1) :
    ∃ T : Finset Ix, (∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2) ∧ T.image φ = S := by
  have h1 : (S : Set E3) ⊆ φ '' {k | (q3 a 0 k : ℝ) ≤ 3*r^2} := by
    intro y hy
    obtain ⟨k, hk, he⟩ := h.surj y (hS y hy).1 (hS y hy).2
    exact ⟨k, hk, he⟩
  obtain ⟨T, hT, he⟩ := Finset.subset_set_image_iff.1 h1
  exact ⟨T, fun k hk => hT hk, he⟩

theorem Chart.dist_base_le (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (hρ : ρ ≤ r) {i : Ix} (hi : (q3 a 0 i : ℝ) ≤ 3*ρ^2) :
    dist (φ i) x ≤ ρ + 1/25 := by
  have h1 := abs_le.1 (h.abs_dist_sub_le hε (dom_mono h0 hρ hi) (Chart.zero_mem hr))
  rw [h.base, dq_comm] at h1
  linarith [(dq_le_iff a 0 i h0).2 hi]

theorem idTet_dq {T : Finset Ix} (hT : idTet a T) {i k : Ix} (hi : i ∈ T) (hk : k ∈ T) :
    dq a i k ≤ 1 := by
  by_cases h : i = k
  · rw [h, dq_le_iff a _ _ (by norm_num), q3_self]; norm_num
  · exact (dq_contact (hT.2 i hi k hk h)).le

theorem idOct_dq (ha : IsWord a) {T : Finset Ix} (hT : idOct a T) {i k : Ix} (hi : i ∈ T)
    (hk : k ∈ T) : dq a i k ≤ 2 := by
  by_cases h : i = k
  · rw [h, dq_le_iff a _ _ (by norm_num), q3_self]; norm_num
  · by_cases h1 : q3 a i k = 3
    · rw [dq_contact h1]; norm_num
    · have h2 := (((ideal_oct ha i).2 T hT hi).2.2 i hi k hk h h1).1
      linarith [dq_partner h2]

/-- Two vertices of an octahedron have a common contact in it, or are in contact. -/
theorem isOct_dist {S : Finset E3} (hS : isOct Z S) {y y' : E3} (hy : y ∈ S) (hy' : y' ∈ S) :
    dist y' y ≤ 2.2 := by
  by_cases h : y' = y
  · rw [h, dist_self]; norm_num
  by_cases h1 : Ct Z y y'
  · rw [dist_comm]; linarith [h1.2.2.2]
  obtain ⟨z, -, hz⟩ := hS.2.2 y hy
  obtain ⟨z', -, hz'⟩ := hS.2.2 y' hy'
  have h1' : ¬ Ct Z y' y := fun h' => h1 ⟨h'.2.1, h'.1, Ne.symm h'.2.2.1, by
    rw [dist_comm]; exact h'.2.2.2⟩
  have e1 := hz y' ⟨hy', h, h1⟩
  have e2 := hz' y ⟨hy, Ne.symm h, h1'⟩
  obtain ⟨w, hw⟩ : ((S.erase y).erase y').Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h, hy'⟩),
      Finset.card_erase_of_mem hy, hS.1]
    norm_num
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have c1 : Ct Z y w := by
    by_contra h'
    exact hw1 ((hz w ⟨hw3, hw2, h'⟩).trans e1.symm)
  have c2 : Ct Z y' w := by
    by_contra h'
    exact hw2 ((hz' w ⟨hw3, hw1, h'⟩).trans e2.symm)
  have d1 := c1.2.2.2
  have d2 := c2.2.2.2
  linarith [dist_triangle y' w y, dist_comm y w]

/-- The tetrahedra at a site of the chart are those of the ideal stacking. -/
theorem Chart.tet_bijOn (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2) : BijOn (fun T : Finset Ix => T.image φ)
      {T | idTet a T ∧ i ∈ T} {S | isTet Z S ∧ φ i ∈ S} := by
  have hi' : (q3 a 0 i : ℝ) ≤ 3*r^2 := dom_mono (by linarith) (by linarith) hi
  have hd : ∀ T : Finset Ix, idTet a T → i ∈ T → ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2 :=
    fun T hT hiT k hk => dom_mono (by linarith) (by linarith)
      (dom_step (by linarith) hi (idTet_dq hT hiT hk))
  refine ⟨?_, ?_, ?_⟩
  · rintro T ⟨hT, hiT⟩
    exact ⟨(h.isTet_image hε (hd T hT hiT)).2 hT, Finset.mem_image_of_mem φ hiT⟩
  · rintro T ⟨hT, hiT⟩ T' ⟨hT', hiT'⟩ he
    exact h.image_inj (hd T hT hiT) (hd T' hT' hiT') he
  · rintro S ⟨hS, hiS⟩
    have h1 := h.dist_base_le hr hε (by linarith) (by linarith) hi
    obtain ⟨T, hT, rfl⟩ := h.exists_image (S := S) fun y hy => by
      by_cases he : y = φ i
      · rw [he]; exact ⟨h.mem i hi', by linarith⟩
      · have h2 := hS.2 y hy (φ i) hiS he
        exact ⟨h2.1, by linarith [h2.2.2.2, dist_triangle y (φ i) x]⟩
    exact ⟨T, ⟨(h.isTet_image hε hT).1 hS, (h.mem_image_iff hT hi').1 hiS⟩, rfl⟩

/-- The octahedra at a site of the chart are those of the ideal stacking. -/
theorem Chart.oct_bijOn (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2) : BijOn (fun T : Finset Ix => T.image φ)
      {T | idOct a T ∧ i ∈ T} {S | isOct Z S ∧ φ i ∈ S} := by
  have hi' : (q3 a 0 i : ℝ) ≤ 3*r^2 := dom_mono (by linarith) (by linarith) hi
  have hd : ∀ T : Finset Ix, idOct a T → i ∈ T → ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2 :=
    fun T hT hiT k hk => dom_mono (by linarith) (by linarith)
      (dom_step (by linarith) hi (idOct_dq h.word hT hiT hk))
  refine ⟨?_, ?_, ?_⟩
  · rintro T ⟨hT, hiT⟩
    exact ⟨(h.isOct_image hε (hd T hT hiT)).2 hT, Finset.mem_image_of_mem φ hiT⟩
  · rintro T ⟨hT, hiT⟩ T' ⟨hT', hiT'⟩ he
    exact h.image_inj (hd T hT hiT) (hd T' hT' hiT') he
  · rintro S ⟨hS, hiS⟩
    have h1 := h.dist_base_le hr hε (by linarith) (by linarith) hi
    obtain ⟨T, hT, rfl⟩ := h.exists_image (S := S) fun y hy =>
      ⟨hS.2.1 hy, by linarith [isOct_dist hS hiS hy, dist_triangle y (φ i) x]⟩
    exact ⟨T, ⟨(h.isOct_image hε hT).1 hS, (h.mem_image_iff hT hi').1 hiS⟩, rfl⟩

/-- The octahedral partners of a site of the chart are those of the ideal stacking. -/
theorem Chart.partners_bijOn (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-4)^2) : BijOn φ {k | q3 a i k = 6} {y | Opp Z (φ i) y} := by
  have hi' : (q3 a 0 i : ℝ) ≤ 3*r^2 := dom_mono (by linarith) (by linarith) hi
  have hb := h.oct_bijOn hr hε hi
  have hd : ∀ k, q3 a i k = 6 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    dom_mono (by linarith) (by linarith) (dom_step (by linarith) hi (dq_partner hk))
  refine ⟨?_, fun k hk k' hk' he => h.inj (hd k hk) (hd k' hk') he, ?_⟩
  · intro k hk
    obtain ⟨T, hT, hiT, hkT, hne, hq⟩ := (opposite_iff h.word i k).2 hk
    refine ⟨T.image φ, (hb.mapsTo ⟨hT, hiT⟩).1, Finset.mem_image_of_mem φ hiT,
      Finset.mem_image_of_mem φ hkT, fun e => hne (h.inj hi' (hd k hk) e), ?_⟩
    rwa [h.contact_iff hε hi' (hd k hk)]
  · rintro y ⟨S, hS, hiS, hyS, hne, hct⟩
    obtain ⟨T, ⟨hT, hiT⟩, rfl⟩ := hb.surjOn ⟨hS, hiS⟩
    obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.1 hyS
    have hk : (q3 a 0 k : ℝ) ≤ 3*r^2 := dom_mono (by linarith) (by linarith)
      (dom_step (by linarith) hi (idOct_dq h.word hT hiT hkT))
    refine ⟨k, (opposite_iff h.word i k).1 ⟨T, hT, hiT, hkT, fun e => hne (congrArg φ e), ?_⟩, rfl⟩
    rwa [ne_eq, ← h.contact_iff hε hi' hk]

/-- The octahedral partners of the base site. -/
theorem Chart.opp_iff (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) (y : E3) :
    Opp Z x y ↔ ∃ k, q3 a 0 k = 6 ∧ φ k = y := by
  have hb := h.partners_bijOn hr hε (i := 0) (by rw [q3_self]; push_cast; positivity)
  rw [h.base] at hb
  have := hb.image_eq
  rw [Set.ext_iff] at this
  exact (this y).symm

end Crystal.Regular
