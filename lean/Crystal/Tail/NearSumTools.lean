-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.NearRoot

/-! Sums over the sites of a period: external contacts, and the comparison of the total coefficients
of a configuration with those of the pure crystals. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Adz IsLab GoodAt Ctx)
open Crystal.Patch (assigned atType)

seal B

variable {Z G N : Set E3} {x y y' l : E3} {L₀ zF r ε : ℝ} {zH : ℝ × ℝ} {Λ : AddSubgroup E3}
  {D : Finset E3} {W A : ℝ → ℝ} {P K b s : ℝ} {m : ℕ} {q : Cr}

/-! ### External contacts -/

section
variable (hZ : ∀ x, l + x ∈ Z ↔ x ∈ Z) (hG : ∀ x, l + x ∈ G ↔ x ∈ G)
include hZ

theorem cell_add {S : Finset E3} (h : isTet Z S ∨ isOct Z S) :
    isTet Z (S.image (l + ·)) ∨ isOct Z (S.image (l + ·)) := by
  have hc : (S.image (l + ·)).card = S.card :=
    Finset.card_image_of_injective _ (add_right_injective l)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨hc.trans h1, ?_⟩
    simp only [Finset.forall_mem_image]
    exact fun x hx y hy hne => (Ct_add hZ x y).2 (h2 x hx y hy fun h => hne (by rw [h]))
  · refine Or.inr ⟨hc.trans h1, fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact (hZ x).2 (h2 (Finset.mem_coe.2 hx))
    · simp only [Finset.forall_mem_image]
      intro x hx
      obtain ⟨y, ⟨h4, h5, h6⟩, h7⟩ := h3 x hx
      refine ⟨l + y, ⟨Finset.mem_image_of_mem _ h4, fun h => h5 (add_right_injective l h),
        fun h => h6 ((Ct_add hZ x y).1 h)⟩, ?_⟩
      rintro w ⟨h8, h9, h10⟩
      obtain ⟨y', h11, rfl⟩ := Finset.mem_image.1 h8
      rw [h7 y' ⟨h11, fun h => h9 (by rw [h]), fun h => h10 ((Ct_add hZ x y').2 h)⟩]

include hG in
theorem ext_add (h : Ct Z y y' ∧ y' ∉ G ∧
    ∃ S, (isTet Z S ∨ isOct Z S) ∧ y ∈ S ∧ y' ∈ S ∧ ∃ w ∈ S, w ∈ G) :
    Ct Z (l+y) (l+y') ∧ l+y' ∉ G ∧
      ∃ S, (isTet Z S ∨ isOct Z S) ∧ l+y ∈ S ∧ l+y' ∈ S ∧ ∃ w ∈ S, w ∈ G := by
  obtain ⟨h1, h2, S, h3, h4, h5, w, h6, h7⟩ := h
  exact ⟨(Ct_add hZ y y').2 h1, fun h => h2 ((hG y').1 h), S.image (l + ·), cell_add hZ h3,
    Finset.mem_image_of_mem _ h4, Finset.mem_image_of_mem _ h5, l+w,
    Finset.mem_image_of_mem _ h6, (hG w).2 h7⟩

end

/-- The squared length errors of the external contacts are periodic. -/
theorem extSq_add (h : Cfg Λ Z G D r ε) (hl : l ∈ Λ) (y : E3) :
    extSq Z G (l+y) = extSq Z G y := by
  have hZ := h.mem_Z hl
  have hG := h.mem_G hl
  have hZ' := h.mem_Z (neg_mem hl)
  have hG' := h.mem_G (neg_mem hl)
  unfold extSq
  simp only [hG]
  by_cases hy : y ∈ G
  · rw [ite_eq_left hy, ite_eq_left hy]
  rw [ite_eq_right hy, ite_eq_right hy]
  symm
  refine finsum_mem_eq_of_bijOn (l + ·) ⟨fun y' hy' => ext_add hZ hG hy',
    (add_right_injective l).injOn, fun y' hy' => ⟨-l + y', ?_, by simp⟩⟩ fun y' _ => by
      rw [dist_add_left]
  have := ext_add hZ' hG' hy'
  rwa [neg_add_cancel_left] at this

theorem sum_extSq (Z G : Set E3) (D : Finset E3) : ∑ y ∈ D, extSq Z G y = 2*Qext Z G D := by
  unfold Qext extSq
  rw [← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ G
  · rw [ite_eq_left hy, ite_eq_right (not_not_intro hy)]
  · rw [ite_eq_right hy, ite_eq_left hy]

theorem sum_ballExt_le (h : Cfg Λ Z G D r ε) :
    ∑ x ∈ D, ballExt Z G x ≤ 5488*Qext Z G D := by
  have h1 := ball_sums_le h (by norm_num : (0:ℝ) ≤ 3) (q := extSq Z G) extSq_nonneg
    fun l hl y => extSq_add h hl y
  rw [sum_extSq] at h1
  unfold ballExt
  refine h1.trans (le_of_eq ?_)
  ring

/-- The number of regular sites near an exceptional site. -/
theorem sum_extInd_le (h : Cfg Λ Z G D r ε) :
    ∑ x ∈ D, extInd Z G x ≤ 17576*(D.filter (· ∉ G)).card := by
  obtain ⟨S, hS⟩ : ∃ S : Set E3, S = Z \ G := ⟨_, rfl⟩
  have h1 := near_count_le h (by norm_num : (0:ℝ) ≤ 6) (S := S) (by rw [hS]; exact sdiff_subset)
    fun l hl x => by rw [hS, mem_sdiff, mem_sdiff, h.mem_Z hl, h.mem_G hl]
  have h3 : ∑ x ∈ D, extInd Z G x = (D.filter fun x => ∃ w ∈ S, dist x w ≤ 6).card := by
    unfold extInd NearExt
    rw [Finset.sum_boole, hS]
  rw [h3]
  refine h1.trans ?_
  rw [show ((4:ℝ)*6+2)^3 = 17576 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact_mod_cast Finset.card_le_card fun x hx => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx
    rw [hS] at h5
    exact Finset.mem_filter.2 ⟨h4, h5.2⟩

/-! ### Balls of strain -/

theorem ballStrain_mono (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {R R' : ℝ} (hR : 0 ≤ R')
    (h : R ≤ R') (x : E3) : ballStrain Z G L₀ zF zH R x ≤ ballStrain Z G L₀ zF zH R' x := by
  have hf := (ball_count hZ x hR).1
  have hsub : Z ∩ closedBall x R ⊆ Z ∩ closedBall x R' :=
    inter_subset_inter_right _ (closedBall_subset_closedBall h)
  have hf' := hf.subset hsub
  unfold ballStrain
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finite.toFinset_subset_toFinset.2 hsub)
    fun _ _ _ => strainSq_nonneg _

/-! ### Coefficients -/

/-- The total coefficients are bounded by the size of the coefficients at one root. -/
theorem exists_alph_bound (m : ℕ) : ∃ Cb ≥ 0, ∀ (q : Cr) (K₀ : ℝ) (a : Ix → Ix → Ix → ℝ),
    0 ≤ K₀ → Coef q m K₀ a → ∀ k, |alph q m a 0 k| ≤ Cb*K₀ := by
  refine ⟨((B .F 0 m).card : ℝ) + (B .H 0 m).card, by positivity, fun q K₀ a hK ha k => ?_⟩
  have h1 : ∀ x, |a x 0 k| ≤ K₀ := fun x => by
    by_cases h : ((0:Ix), k) ∈ EP q x m
    · exact (Finset.single_le_sum (f := fun e : Ix × Ix => |a x e.1 e.2|)
        (fun _ _ => abs_nonneg _) h).trans (ha.l1 x)
    · rw [ha.supp x 0 k h, abs_zero]; exact hK
  have h2 : |alph q m a 0 k| ≤ (B q 0 m).card*K₀ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ K₀
      fun x _ => h1 x).trans_eq (nsmul_eq_mul _ _))
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hK)
  cases q
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem near_assigned_le{a : Cr → Ix → Ix → Ix → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q k, |alph q m (a q) 0 k| ≤ c) (y y' : E3) : |assigned Z G L₀ m a y y'| ≤ c := by
  unfold assigned abar
  split_ifs
  · rwa [abs_zero]
  · exact h _ _
  · exact h _ _
  · exact h _ _

theorem dsq3_flat (q : Cr) : dsq3 q 0 (1,0,0) = 3 := by simp [dsq3]
theorem dsq3_steep (q : Cr) : dsq3 q 0 (0,0,1) = 3 := by cases q <;> simp [dsq3, off]

/-- Far from the exceptional sites the coefficient assigned to a contact is the total coefficient of
the corresponding contact of the pure crystal. -/
theorem near_assigned_far{a : Cr → Ix → Ix → Ix → ℝ} {Kq : Cr → ℝ} (ha : ∀ q, Coef q m (Kq q) (a q))
    (hB : ∀ w ∈ Bad Z G, L₀ < dist y w ∧ L₀ < dist y' w) {k : Ix} (hk : dsq3 (crOf Z y) 0 k = 3)
    (hb : crOf Z y = .H → (isBasal Z y y' ↔ k.2.2 = 0)) :
    assigned Z G L₀ m a y y' = alph (crOf Z y) m (a (crOf Z y)) 0 k := by
  have h0 : ¬ ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀ := by
    rintro ⟨w, hw, h | h⟩
    · exact absurd h (not_le.2 (hB w hw).1)
    · exact absurd h (not_le.2 (hB w hw).2)
  unfold assigned abar
  rw [ite_eq_right h0]
  by_cases hH : isH Z y
  · have hq : crOf Z y = .H := crOf_eq_H.2 hH
    rw [ite_eq_left hH, hq]
    rw [hq] at hk
    by_cases h1 : isBasal Z y y'
    · rw [ite_eq_left h1]
      refine (ha .H).alph_const (dsq3_flat _) hk fun _ => ?_
      have := (hb hq).1 h1
      simp [this]
    · rw [ite_eq_right h1]
      refine (ha .H).alph_const (dsq3_steep _) hk fun _ => ?_
      have := mt (hb hq).2 h1
      simp [Ne.symm this]
  · have hq : crOf Z y = .F := ite_eq_right hH
    rw [ite_eq_right hH, hq]
    rw [hq] at hk
    exact (ha .F).alph_const (dsq3_flat _) hk fun h => by simp at h

/-- The linear terms of one site: the coefficients of the configuration against the assigned ones.
If they agree near the site there is no error, and otherwise the error is paid by the squared
strains at the site. -/
theorem linear_site (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {ah as : E3 → E3 → ℝ} {c σ : ℝ}
    (hσ : 0 ≤ σ) (hc : c^2 ≤ 4*σ) (hs : ∀ y', ah y y' ≠ 0 → tG Z G y y')
    (hb : ∀ y', |as y y' - ah y y'| ≤ c) {Far : Prop}
    (hf : Far → ∀ y', Ct Z y y' → tG Z G y y' → ah y y' = as y y') :
    ∑ᶠ y', (if tG Z G y y' then as y y'*dd Z G L₀ zF zH y y' else 0)
        - strainSq Z G L₀ zF zH y - (if Far then 0 else 125*σ)
      ≤ ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' := by
  have hfin := tG_finite (G := G) hZ y
  set T := hfin.toFinset with hT
  have hmem : ∀ y', y' ∈ T ↔ tG Z G y y' := fun y' => hfin.mem_toFinset
  have hcard : (T.card : ℝ) ≤ 125 := by
    have h2 := contact_count hZ y
    have h3 : T.card ≤ 125 := by
      rw [hT, ← ncard_eq_toFinset_card _ hfin]
      exact (ncard_le_ncard (fun y' hy' => hy'.1) h2.1).trans h2.2
    exact_mod_cast h3
  have e1 : ∑ᶠ y', (if tG Z G y y' then as y y'*dd Z G L₀ zF zH y y' else 0)
      = ∑ y' ∈ T, as y y'*dd Z G L₀ zF zH y y' := by
    rw [finsum_eq_sum_of_support_subset (s := T)]
    · exact Finset.sum_congr rfl fun y' hy' => ite_eq_left ((hmem y').1 hy')
    · intro y' hy'
      by_contra h
      exact hy' (ite_eq_right fun h' => h (Finset.mem_coe.2 ((hmem y').2 h')))
  have e2 : ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' = ∑ y' ∈ T, ah y y'*dd Z G L₀ zF zH y y' := by
    refine finsum_eq_sum_of_support_subset _ fun y' hy' => ?_
    exact Finset.mem_coe.2 ((hmem y').2 (hs y' (left_ne_zero_of_mul hy')))
  have e3 : strainSq Z G L₀ zF zH y = ∑ y' ∈ T, dd Z G L₀ zF zH y y'^2 :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [e1, e2, e3]
  have h0 : 0 ≤ ∑ y' ∈ T, dd Z G L₀ zF zH y y'^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hF : Far
  · rw [ite_eq_left hF]
    have : ∑ y' ∈ T, as y y'*dd Z G L₀ zF zH y y' = ∑ y' ∈ T, ah y y'*dd Z G L₀ zF zH y y' :=
      Finset.sum_congr rfl fun y' hy' => by
        have h1 := (hmem y').1 hy'
        rw [hf hF y' h1.1 h1]
    linarith
  · rw [ite_eq_right hF]
    have h1 := sum_lower T (N := 125) (c := σ) (f := fun y' => ah y y'*dd Z G L₀ zF zH y y'
      - as y y'*dd Z G L₀ zF zH y y' + dd Z G L₀ zF zH y y'^2) hσ hcard fun y' _ => by
        have h2 : (as y y' - ah y y')^2 ≤ c^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y') 2
        nlinarith [sq_nonneg (dd Z G L₀ zF zH y y' - (as y y' - ah y y')/2)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    linarith

end Crystal.Tail
