-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ChartLabels
public import Crystal.Regular.SiteTail
public import Crystal.Regular.Counts
public import Crystal.Geo.MassTransport

/-! The ideal site sums of the regular sites, summed over a period, are those of the two pure
crystals up to a multiple of the number of wall contacts and a bounded cost at each exceptional
site. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3}

/-! ### Invariance under translations -/

/-- The set `Z` is mapped to itself by the translations in `Λ`. -/
def Invariant (Λ : AddSubgroup E3) (Z : Set E3) : Prop := ∀ l ∈ Λ, ∀ x, l + x ∈ Z ↔ x ∈ Z

theorem invariant_of (h : ∀ l ∈ Λ, ∀ x ∈ Z, l + x ∈ Z) : Invariant Λ Z := fun l hl x =>
  ⟨fun hx => by simpa using h (-l) (neg_mem hl) _ hx, h l hl x⟩

theorem Invariant.ct (h : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) (x y : E3) :
    Ct Z (l + x) (l + y) ↔ Ct Z x y := by
  unfold Ct
  rw [h l hl, h l hl, dist_add_left, ne_eq, add_right_inj]

theorem Invariant.isH (h : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) (x : E3) :
    isH Z (l + x) ↔ Regular.isH Z x := by
  unfold Regular.isH
  rw [(Equiv.addLeft l).surjective.exists]
  refine exists_congr fun w => ?_
  rw [(Equiv.addLeft l).surjective.exists]
  refine exists_congr fun w' => ?_
  simp only [Equiv.coe_addLeft, h.ct hl, Cap, dist_add_left]

theorem Invariant.ff (h : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) (x : E3) :
    ff Z (l + x) = Regular.ff Z x := by
  unfold Regular.ff
  simp only [h.isH hl]

theorem Invariant.lap (h : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) {g : E3 → ℝ}
    (hg : ∀ y, g (l + y) = g y) (x : E3) : Lap Z g (l + x) = Lap Z g x := by
  unfold Lap
  symm
  refine finsum_mem_eq_of_bijOn (l + ·) ⟨fun y hy => (h.ct hl x y).2 hy,
    (add_right_injective l).injOn, fun y hy => ?_⟩ fun y _ => by rw [hg, hg]
  refine ⟨-l + y, ?_, by simp⟩
  rw [mem_ofPred_eq, ← h.ct hl, add_neg_cancel_left]
  exact hy

theorem Invariant.hh (h : Invariant Λ Z) {l : E3} (hl : l ∈ Λ) (x : E3) :
    hh Z (l + x) = Regular.hh Z x := by
  unfold Regular.hh
  rw [h.lap hl (h.ff hl), h.ff hl]

/-! ### Contacts as a finite set -/

/-- The contacts of a site of a separated set. -/
def contacts (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) : Finset E3 :=
  (contact_count hZ x).1.toFinset

variable (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y)

theorem mem_contacts {x y : E3} : y ∈ contacts hZ x ↔ Ct Z x y := by
  unfold contacts; rw [Finite.mem_toFinset]; rfl

theorem card_contacts (x : E3) : (contacts hZ x).card ≤ 125 := by
  have h := contact_count hZ x
  rw [ncard_eq_toFinset_card _ h.1] at h
  exact h.2

theorem lap_eq_sum (g : E3 → ℝ) (x : E3) : Lap Z g x = ∑ y ∈ contacts hZ x, (g y - g x) :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- Exchange of the two ends of a contact in a sum over a period. -/
theorem contact_exchange (hR : Reps Λ Z D) {u : E3 → E3 → ℝ}
    (hu : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y) :
    ∑ x ∈ D, ∑ y ∈ contacts hZ x, u x y = ∑ x ∈ D, ∑ y ∈ contacts hZ x, u y x := by
  have hI := invariant_of hR.inv
  have key : ∀ x (v : E3 → ℝ), ∑ᶠ y, (if Ct Z x y then v y else 0) = ∑ y ∈ contacts hZ x, v y := by
    intro x v
    rw [finsum_eq_sum_of_support_subset (s := contacts hZ x)]
    · exact Finset.sum_congr rfl fun y hy => ite_eq_left ((mem_contacts hZ).1 hy)
    · intro y hy
      rw [Finset.mem_coe, mem_contacts hZ]
      by_contra h
      exact hy (ite_eq_right h)
  have hc : ∀ x y, Ct Z x y ↔ Ct Z y x := fun x y => by
    unfold Ct; rw [dist_comm]; constructor <;> exact fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2⟩
  have hct : ∀ x y, (if Ct Z x y then u x y else 0) ≠ 0 → Ct Z x y := fun x y h => by
    by_contra h'
    exact h (ite_eq_right h')
  have h1 := (Geo.mass_transport_of_finite (u := fun x y => if Ct Z x y then u x y else 0)
    ⟨hR.sub, hR.inv, hR.rep⟩ (fun l hl x y => by simp only [hI.ct hl, hu l hl])
    (fun x y h => ⟨(hct x y h).1, (hct x y h).2.1⟩)
    fun x _ => (contact_count hZ x).1.subset fun y hy => hct x y hy).2
  calc _ = ∑ x ∈ D, ∑ᶠ y, (if Ct Z x y then u x y else 0) :=
        Finset.sum_congr rfl fun x _ => (key x _).symm
    _ = ∑ y ∈ D, ∑ᶠ x, (if Ct Z x y then u x y else 0) := h1
    _ = _ := Finset.sum_congr rfl fun y _ => by simp only [hc _ y, key]

/-! ### The contribution of one contact -/

/-- The part of the difference between an ideal site sum and its pure value that belongs to one
contact. -/
def flux (W : ℝ → ℝ) (Z : Set E3) (x y : E3) : ℝ :=
  D2 W/6*(ff Z y - ff Z x) + W √6/6*(ff Z x*(ff Z y - ff Z x)) + W √6/3*(hh Z y - hh Z x)

/-- The difference between the ideal site sum and its pure value is a sum over the contacts. -/
theorem Sid_sub_pure {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3} (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) (W : ℝ → ℝ) :
    Sid W a 0 - (if isH Z x then SH W else SF W) = ∑ y ∈ contacts hZ x, flux W Z x y := by
  have h1 : ∑ y ∈ contacts hZ x, flux W Z x y = D2 W/6*Lap Z (ff Z) x
      + W √6/6*(ff Z x*Lap Z (ff Z) x) + W √6/3*Lap Z (hh Z) x := by
    unfold flux
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← lap_eq_sum hZ, ← lap_eq_sum hZ]
  have h2 : hh Z x = ff Z x + ff Z x*Lap Z (ff Z) x/6 := rfl
  rw [h1, Sx_intrinsic h hr hε, h2]
  by_cases h3 : isH Z x
  · have h4 : ff Z x = 0 := ite_eq_left h3
    rw [ite_eq_left h3, h4]
    ring
  · have h4 : ff Z x = 1 := ite_eq_right h3
    rw [ite_eq_right h3, h4, SF_eq]
    ring

/-- The two directions of a contact together give a multiple of the indicator of a wall contact. -/
theorem flux_add_flux (W : ℝ → ℝ) (Z : Set E3) (x y : E3) :
    flux W Z x y + flux W Z y x = -(W √6/6)*(if isH Z x ↔ isH Z y then 0 else 1) := by
  unfold flux ff
  by_cases h1 : isH Z x <;> by_cases h2 : isH Z y <;> simp [h1, h2] <;> ring

/-- The types at a regular site and its contacts lie between `0` and `1`. -/
theorem types_bounds {x y : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3} (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) (hy : y = x ∨ Ct Z x y) :
    (0 ≤ ff Z y ∧ ff Z y ≤ 1) ∧ 0 ≤ hh Z y ∧ hh Z y ≤ 1 := by
  constructor
  · unfold ff; split_ifs <;> norm_num
  · have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
    obtain ⟨k, hk, rfl⟩ : ∃ k, q3 a 0 k ≤ 3 ∧ φ k = y := by
      rcases hy with rfl | hy
      · exact ⟨0, by rw [q3_self]; norm_num, h.base⟩
      · rw [← h.base] at hy
        obtain ⟨k, hk, he⟩ := (h.contacts_bijOn hr hε h0).surjOn hy
        exact ⟨k, le_of_eq hk, he⟩
    rw [(labels_near h hr hε hk).2]
    exact ⟨hw_nonneg _ _, hw_le_one _ _⟩

/-- The contribution of one contact of a regular site is at most `14/3` times the envelope at
`√(8/3)`. -/
theorem abs_flux_le {x y : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3} (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) (hy : Ct Z x y) {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b)
    (hs : 0 < s) (hA : Adm b s W A P) : |flux W Z x y| ≤ 14/3*A T0 := by
  obtain ⟨⟨f1, f2⟩, h1, h2⟩ := types_bounds h hr hε (Or.inl rfl)
  obtain ⟨⟨f3, f4⟩, h3, h4⟩ := types_bounds h hr hε (Or.inr hy)
  have d1 := abs_D2_le hb hs hA
  have d2 := (abs_W_sqrt_six_le hb hs hA).1.trans (abs_W_sqrt_six_le hb hs hA).2
  have e1 : |ff Z y - ff Z x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e2 : |ff Z x*(ff Z y - ff Z x)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg f1]
    exact (mul_le_mul f2 e1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have e3 : |hh Z y - hh Z x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have g : ∀ c v : ℝ, |v| ≤ 1 → |c*v| ≤ |c| := fun c v hv => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hv
  have g1 := g (D2 W/6) _ e1
  have g2 := g (W √6/6) _ e2
  have g3 := g (W √6/3) _ e3
  rw [abs_div, abs_of_pos (show (0:ℝ) < 6 by norm_num)] at g1 g2
  rw [abs_div, abs_of_pos (show (0:ℝ) < 3 by norm_num)] at g3
  have g4 := abs_add_three (D2 W/6*(ff Z y - ff Z x)) (W √6/6*(ff Z x*(ff Z y - ff Z x)))
    (W √6/3*(hh Z y - hh Z x))
  unfold flux
  linarith

/-! ### The identity -/

/-- The number of wall contacts as a sum over the contacts. -/
theorem Mcount_eq (G : Set E3) (D : Finset E3) : Mcount Z G D = 1/2*∑ x ∈ D, ∑ y ∈ contacts hZ x,
    (if x ∈ G ∧ y ∈ G then (if isH Z x ↔ isH Z y then 0 else 1) else (0:ℝ)) := by
  unfold Mcount
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ G
  · have h1 : {y | y ∈ G ∧ Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)}
        = (((contacts hZ x).filter fun y => y ∈ G ∧ ¬ (isH Z x ↔ isH Z y) : Finset E3) : Set E3) := by
      ext y
      simp only [mem_ofPred_eq, Finset.coe_filter, mem_contacts hZ]
      tauto
    rw [ite_eq_left hx, h1, ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h2 : y ∈ G <;> by_cases h3 : isH Z x ↔ isH Z y <;> simp [hx, h2, h3]
  · rw [ite_eq_right hx]
    exact (Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1).symm

/-- The stacking identity for charts of any accuracy. Summed over a period, the ideal site sums of
the regular sites differ from those of the pure crystals by `-W(√6)/6` for each wall contact, up to
a bounded multiple of the envelope at `√(8/3)` for each exceptional site. -/
theorem stacking_identity_of_charts {a : E3 → ℤ → ℤ} {φ : E3 → Ix → E3} {r ε b s P : ℝ}
    {W A : ℝ → ℝ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D)
    (hGi : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G) (hr : 5 ≤ r) (hε : ε ≤ 1/50)
    (hc : ∀ x ∈ G, Chart Z x r ε (a x) (φ x)) (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    |∑ x ∈ D with x ∈ G, (Sid W (a x) 0 - (if isH Z x then SH W else SF W))
      + W √6*Mcount Z G D/6| ≤ 600*A T0*(D.filter (· ∉ G)).card := by
  have hI := invariant_of hR.inv
  have hJ := invariant_of hGi
  have hB : 0 ≤ A T0 := env_nonneg h T0_pos
  have hfl : ∀ l ∈ Λ, ∀ x y, flux W Z (l + x) (l + y) = flux W Z x y := fun l hl x y => by
    unfold flux; rw [hI.ff hl, hI.ff hl, hI.hh hl, hI.hh hl]
  -- the contacts inside the regular part and those that leave it
  let tI : E3 → E3 → ℝ := fun x y => if x ∈ G ∧ y ∈ G then flux W Z x y else 0
  let tO : E3 → E3 → ℝ := fun x y => if x ∈ G ∧ y ∉ G then flux W Z x y else 0
  let o : E3 → E3 → ℝ := fun x y => if x ∈ G ∧ y ∉ G then 1 else 0
  have h1 : ∑ x ∈ D with x ∈ G, (Sid W (a x) 0 - (if isH Z x then SH W else SF W))
      = ∑ x ∈ D, ∑ y ∈ contacts hZ x, tI x y + ∑ x ∈ D, ∑ y ∈ contacts hZ x, tO x y := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    by_cases hx : x ∈ G
    · rw [ite_eq_left hx, Sid_sub_pure hZ (hc x hx) hr hε]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ G <;> simp [tI, tO, hx, hy]
    · rw [ite_eq_right hx]
      exact (Finset.sum_eq_zero fun y _ => by simp [tI, tO, hx]).symm
  -- inside the regular part only the wall contacts remain
  have h2 : ∑ x ∈ D, ∑ y ∈ contacts hZ x, tI x y = -(W √6*Mcount Z G D/6) := by
    have e1 := contact_exchange hZ hR (u := tI) fun l hl x y => by
      simp only [tI, hJ l hl, hfl l hl]
    have e2 : ∑ x ∈ D, ∑ y ∈ contacts hZ x, tI x y + ∑ x ∈ D, ∑ y ∈ contacts hZ x, tI y x
        = -(W √6/6)*∑ x ∈ D, ∑ y ∈ contacts hZ x,
          (if x ∈ G ∧ y ∈ G then (if isH Z x ↔ isH Z y then 0 else 1) else (0:ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x ∈ G <;> by_cases hy : y ∈ G <;>
        simp only [tI, hx, hy, and_true, and_false, ite_true, ite_false, add_zero,
          mul_zero, flux_add_flux]
    rw [Mcount_eq hZ]
    linarith
  -- the contacts that leave the regular part are counted at their exceptional ends
  have h3 : |∑ x ∈ D, ∑ y ∈ contacts hZ x, tO x y|
      ≤ 14/3*A T0*∑ x ∈ D, ∑ y ∈ contacts hZ x, o x y := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    by_cases hxy : x ∈ G ∧ y ∉ G
    · simp only [tO, o, ite_eq_left hxy, mul_one]
      exact abs_flux_le (hc x hxy.1) hr hε ((mem_contacts hZ).1 hy) hb hs h
    · simp only [tO, o, ite_eq_right hxy, mul_zero, abs_zero, le_refl]
  have h4 : ∑ x ∈ D, ∑ y ∈ contacts hZ x, o x y ≤ 125*(D.filter (· ∉ G)).card := by
    rw [contact_exchange hZ hR (u := o) fun l hl x y => by simp only [o, hJ l hl],
      Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ G
    · simp [o, hx]
    · have e1 : ∑ y ∈ contacts hZ x, o y x ≤ ∑ y ∈ contacts hZ x, (1:ℝ) :=
        Finset.sum_le_sum fun y _ => by simp only [o]; split_ifs <;> norm_num
      have e2 : ((contacts hZ x).card : ℝ) ≤ 125 := by exact_mod_cast card_contacts hZ x
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at e1
      rw [ite_eq_left hx, mul_one]
      exact e1.trans e2
  have h5 : (0:ℝ) ≤ (D.filter (· ∉ G)).card := Nat.cast_nonneg _
  rw [h1, h2, neg_add_eq_sub, sub_add_cancel]
  refine h3.trans ?_
  calc _ ≤ 14/3*A T0*(125*(D.filter (· ∉ G)).card) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hB h5]

/-- The ideal site sums differ in total from those of the pure crystals by a multiple of the number
of wall contacts, up to a bounded cost at each exceptional site. -/
theorem stacking_identity {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3}
    {a : E3 → ℤ → ℤ} {φ : E3 → Ix → E3} {b s P : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D) (_hG : G ⊆ Z)
    (hGi : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G) (hc : ∀ x ∈ G, Chart Z x 5 (1/50) (a x) (φ x))
    (hb : 1 < b) (hs : 0 < s) (h : Adm b s W A P) :
    |∑ x ∈ D with x ∈ G, (Sid W (a x) 0 - (if isH Z x then SH W else SF W))
      + W √6*Mcount Z G D/6| ≤ 600*A T0*(D.filter (· ∉ G)).card :=
  stacking_identity_of_charts hZ hR hGi le_rfl le_rfl hc hb hs h

end Crystal.Regular
