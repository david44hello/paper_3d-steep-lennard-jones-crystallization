-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.LocalWords

/-! The tetrahedra and octahedra of an ideal stacking at a given site. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Regular
open Crystal.Branch

/-- A word with letters `0`, `1`, `2` and the letter `0` on the central layer. -/
structure IsNormal (c : ℤ → ℤ) : Prop where
  zero : c 0 = 0
  one : c 1 ∈ ({1,2} : Finset ℤ)
  neg : c (-1) ∈ ({1,2} : Finset ℤ)
  bound : ∀ j, 0 ≤ c j ∧ c j ≤ 2

theorem isNormal_red {a : ℤ → ℤ} (ha : IsWord a) (i : Ix) : IsNormal (red a i) :=
  ⟨red_zero a i, red_one ha i, red_neg_one ha i, fun j => by unfold red; omega⟩

variable {c : ℤ → ℤ}

theorem IsNormal.abs_sub_le (h : IsNormal c) (j j' : ℤ) : |c j - c j'| ≤ 2 := by
  have h1 := h.bound j
  have h2 := h.bound j'
  rw [abs_le]; omega

theorem mem_nearBox {k : Ix} : k ∈ nearBox ↔ |k.1| ≤ 2 ∧ |k.2.1| ≤ 2 ∧ |k.2.2| ≤ 1 := by
  simp only [nearBox, Finset.mem_product, Finset.mem_Icc, abs_le]

theorem IsNormal.nearBox_of_le (h : IsNormal c) {k : Ix} (hk : q3 c 0 k ≤ 6) : k ∈ nearBox := by
  have h1 := index_bounds (h.abs_sub_le _ _) hk
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
  exact mem_nearBox.2 ⟨h1.1, h1.2.1, h1.2.2.1⟩

theorem layer_of_nearBox {k : Ix} (hk : k ∈ nearBox) : |k.2.2| ≤ 1 := (mem_nearBox.1 hk).2.2

/-- The contacts of the origin. -/
theorem IsNormal.contact_iff (h : IsNormal c) (k : Ix) :
    q3 c 0 k = 3 ↔ k ∈ star (c 1) (c (-1)) := by
  constructor
  · intro hk
    have hb := h.nearBox_of_le (by rw [hk]; norm_num)
    rw [q3_cw h.zero (by simp) (layer_of_nearBox hb)] at hk
    exact (check_star _ h.one _ h.neg k hb).1 hk
  · intro hk
    have hb := (check_star_card _ h.one _ h.neg).2.2.1 hk
    rw [q3_cw h.zero (by simp) (layer_of_nearBox hb)]
    exact (check_star _ h.one _ h.neg k hb).2 hk

/-- The octahedral partners of the origin. -/
theorem IsNormal.partner_iff (h : IsNormal c) (k : Ix) :
    q3 c 0 k = 6 ↔ k ∈ six (c 1) (c (-1)) := by
  unfold six
  rw [Finset.mem_filter]
  constructor
  · intro hk
    have hb := h.nearBox_of_le hk.le
    rw [q3_cw h.zero (by simp) (layer_of_nearBox hb)] at hk
    exact ⟨hb, hk⟩
  · rintro ⟨hb, hk⟩
    rwa [q3_cw h.zero (by simp) (layer_of_nearBox hb)]

theorem flatPairs_cw (h : IsNormal c) {S : Finset Ix} (hS : ∀ k ∈ S, |k.2.2| ≤ 1) :
    flatPairs c S = flatPairs (cw (c 1) (c (-1))) S := by
  unfold flatPairs
  congr 1
  refine Finset.filter_congr fun e he => ?_
  rw [Finset.mem_product] at he
  rw [q3_cw h.zero (hS _ he.1) (hS _ he.2)]

theorem steepPairs_cw (h : IsNormal c) {S : Finset Ix} (hS : ∀ k ∈ S, |k.2.2| ≤ 1) :
    steepPairs c S = steepPairs (cw (c 1) (c (-1))) S := by
  unfold steepPairs
  congr 1
  refine Finset.filter_congr fun e he => ?_
  rw [Finset.mem_product] at he
  rw [q3_cw h.zero (hS _ he.1) (hS _ he.2)]

/-- The tetrahedra at the origin are the triples of contacts in mutual contact. -/
theorem IsNormal.tet_iff (h : IsNormal c) (S : Finset Ix) :
    (idTet c S ∧ 0 ∈ S) ↔ ∃ T ∈ triples (c 1) (c (-1)), insert 0 T = S := by
  have hsub := (check_star_card _ h.one _ h.neg).2.2.1
  have h0 := (check_star_card _ h.one _ h.neg).2.2.2
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : S.erase 0 ⊆ star (c 1) (c (-1)) := fun k hk => by
      rw [Finset.mem_erase] at hk
      exact (h.contact_iff k).1 (h2 0 h3 k hk.2 (Ne.symm hk.1))
    refine ⟨S.erase 0, ?_, Finset.insert_erase h3⟩
    unfold triples
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨h4, by rw [Finset.card_erase_of_mem h3, h1]⟩, fun k hk k' hk' hne => ?_⟩
    rw [← q3_cw h.zero (layer_of_nearBox (hsub (h4 hk))) (layer_of_nearBox (hsub (h4 hk')))]
    exact h2 k (Finset.mem_of_mem_erase hk) k' (Finset.mem_of_mem_erase hk') hne
  · rintro ⟨T, hT, rfl⟩
    unfold triples at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT
    refine ⟨⟨by rw [Finset.card_insert_of_notMem fun h' => h0 (h1 h'), h2], ?_⟩,
      Finset.mem_insert_self _ _⟩
    intro k hk k' hk' hne
    rw [Finset.mem_insert] at hk hk'
    rcases hk with rfl | hk <;> rcases hk' with rfl | hk'
    · exact absurd rfl hne
    · exact (h.contact_iff k').2 (h1 hk')
    · rw [q3_comm]; exact (h.contact_iff k).2 (h1 hk)
    · rw [q3_cw h.zero (layer_of_nearBox (hsub (h1 hk))) (layer_of_nearBox (hsub (h1 hk')))]
      exact h3 k hk k' hk' hne

theorem octAt_layers {x y : ℤ} (hx : x ∈ ({1,2} : Finset ℤ)) (hy : y ∈ ({1,2} : Finset ℤ))
    {o : Ix} (ho : o ∈ nearBox) : ∀ k ∈ octAt x y o, |k.2.2| ≤ 1 := by
  intro k hk
  unfold octAt waist at hk
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter] at hk
  rcases hk with rfl | rfl | hk
  · simp
  · exact layer_of_nearBox ho
  · exact layer_of_nearBox ((check_star_card _ hx _ hy).2.2.1 hk.1)

theorem IsNormal.octAt_isOct (h : IsNormal c) {o : Ix} (ho : o ∈ six (c 1) (c (-1))) :
    idOct c (octAt (c 1) (c (-1)) o) := by
  have hl := octAt_layers h.one h.neg (Finset.mem_filter.1 ho).1
  obtain ⟨h1, -, h2, -⟩ := check_oct _ h.one _ h.neg o ho
  refine ⟨h1, fun k hk => ?_⟩
  obtain ⟨k', hk', h3, h4, h5⟩ := h2 k hk
  refine ⟨k', ⟨hk', h3, by rwa [q3_cw h.zero (hl _ hk) (hl _ hk')]⟩, ?_⟩
  rintro l ⟨hl1, hl2, hl3⟩
  exact h5 l hl1 hl2 (by rwa [← q3_cw h.zero (hl _ hk) (hl _ hl1)])

/-- The octahedra at the origin are spanned by its partners. -/
theorem IsNormal.oct_iff (h : IsNormal c) (S : Finset Ix) :
    (idOct c S ∧ 0 ∈ S) ↔ ∃ o ∈ six (c 1) (c (-1)), octAt (c 1) (c (-1)) o = S := by
  have hsub := (check_star_card _ h.one _ h.neg).2.2.1
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨o, ⟨ho1, ho2, ho3⟩, ho4⟩ := h2 0 h3
    obtain ⟨z, -, hz⟩ := h2 o ho1
    have hz0 : z = 0 := (hz 0 ⟨h3, Ne.symm ho2, by rwa [q3_comm]⟩).symm
    -- the other four sites are contacts of both
    have hcom : ∀ k ∈ (S.erase 0).erase o, q3 c 0 k = 3 ∧ q3 c o k = 3 := by
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      obtain ⟨hk1, hk2, hk3⟩ := hk
      constructor
      · by_contra h'
        exact hk1 (ho4 k ⟨hk3, hk2, h'⟩)
      · by_contra h'
        exact hk2 ((hz k ⟨hk3, hk1, h'⟩).trans hz0)
    have hcard : ((S.erase 0).erase o).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ho2, ho1⟩), Finset.card_erase_of_mem h3, h1]
    have hstar : ∀ k ∈ (S.erase 0).erase o, k ∈ star (c 1) (c (-1)) := fun k hk =>
      (h.contact_iff k).1 (hcom k hk).1
    -- the partner is close to the origin
    have hbd : ∀ k ∈ (S.erase 0).erase o, |o.1| ≤ 2 ∧ |o.2.1| ≤ 2 ∧ |k.2.2 - o.2.2| ≤ 1 := by
      intro k hk
      have e1 := index_bounds (h.abs_sub_le _ _) (show q3 c 0 k ≤ 6 by rw [(hcom k hk).1]; norm_num)
      have e2 := index_bounds (h.abs_sub_le _ _) (show q3 c o k ≤ 6 by rw [(hcom k hk).2]; norm_num)
      have e3 := e1.2.2.2 (hcom k hk).1.le
      have e4 := e2.2.2.2 (hcom k hk).2.le
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at e3
      have e5 := e2.2.2.1
      simp only [abs_le] at e3 e4 e5 ⊢
      omega
    obtain ⟨k₀, hk₀⟩ : ((S.erase 0).erase o).Nonempty := by
      rw [← Finset.card_pos, hcard]; norm_num
    have ho5 : |o.2.2| ≤ 1 := by
      by_contra h'
      have hlay : ∀ k ∈ (S.erase 0).erase o, |k.2.2| ≤ 1 := fun k hk =>
        layer_of_nearBox (hsub (hstar k hk))
      have h6 := check_layers _ h.one _ h.neg
      have h7 : 2 ≤ o.2.2 ∨ o.2.2 ≤ -2 := by rw [abs_le] at h'; omega
      rcases h7 with h7 | h7
      · have h8 : (S.erase 0).erase o ⊆ (star (c 1) (c (-1))).filter fun k => k.2.2 = 1 := by
          intro k hk
          have e1 := hlay k hk
          have e2 := (hbd k hk).2.2
          rw [abs_le] at e1 e2
          exact Finset.mem_filter.2 ⟨hstar k hk, by omega⟩
        have := Finset.card_le_card h8
        omega
      · have h8 : (S.erase 0).erase o ⊆ (star (c 1) (c (-1))).filter fun k => k.2.2 = -1 := by
          intro k hk
          have e1 := hlay k hk
          have e2 := (hbd k hk).2.2
          rw [abs_le] at e1 e2
          exact Finset.mem_filter.2 ⟨hstar k hk, by omega⟩
        have := Finset.card_le_card h8
        omega
    have hobox : o ∈ nearBox := mem_nearBox.2 ⟨(hbd k₀ hk₀).1, (hbd k₀ hk₀).2.1, ho5⟩
    have hw : (S.erase 0).erase o ⊆ waist (c 1) (c (-1)) o := by
      intro k hk
      refine Finset.mem_filter.2 ⟨hstar k hk, ?_⟩
      rw [← q3_cw h.zero ho5 (layer_of_nearBox (hsub (hstar k hk)))]
      exact (hcom k hk).2
    obtain ⟨h9, h10⟩ := check_waist _ h.one _ h.neg o hobox ho2
      (by rwa [← q3_cw h.zero (by simp) ho5]) (by rw [← hcard]; exact Finset.card_le_card hw)
    refine ⟨o, h9, ?_⟩
    have h11 := Finset.eq_of_subset_of_card_le hw (by rw [h10, hcard])
    unfold octAt
    rw [← h11, Finset.insert_erase (Finset.mem_erase.2 ⟨ho2, ho1⟩), Finset.insert_erase h3]
  · rintro ⟨o, ho, rfl⟩
    exact ⟨h.octAt_isOct ho, Finset.mem_insert_self _ _⟩

/-! ### Transfer to an arbitrary site -/

theorem idTet_mv (a : ℤ → ℤ) (i : Ix) (S : Finset Ix) :
    idTet (red a i) (S.map (mv a i).toEmbedding) ↔ idTet a S := by
  unfold idTet
  rw [Finset.card_map]
  simp only [Finset.forall_mem_map, Equiv.coe_toEmbedding, q3_mv, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem idOct_mv (a : ℤ → ℤ) (i : Ix) (S : Finset Ix) :
    idOct (red a i) (S.map (mv a i).toEmbedding) ↔ idOct a S := by
  unfold idOct
  rw [Finset.card_map]
  simp only [Finset.forall_mem_map, Equiv.coe_toEmbedding]
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  rw [← (mv a i).existsUnique_congr_right]
  simp only [q3_mv, ne_eq, EmbeddingLike.apply_eq_iff_eq, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]

theorem zero_mem_mv (a : ℤ → ℤ) (i : Ix) (S : Finset Ix) :
    0 ∈ S.map (mv a i).toEmbedding ↔ i ∈ S := by
  rw [← mv_self a i, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem flatPairs_mv (a : ℤ → ℤ) (i : Ix) (S : Finset Ix) :
    flatPairs (red a i) (S.map (mv a i).toEmbedding) = flatPairs a S := by
  unfold flatPairs
  refine (Finset.card_equiv ((mv a i).prodCongr (mv a i)) fun e => ?_).symm
  simp [q3_mv, mv_layer]

theorem steepPairs_mv (a : ℤ → ℤ) (i : Ix) (S : Finset Ix) :
    steepPairs (red a i) (S.map (mv a i).toEmbedding) = steepPairs a S := by
  unfold steepPairs
  refine (Finset.card_equiv ((mv a i).prodCongr (mv a i)) fun e => ?_).symm
  simp [q3_mv, mv_layer]

/-- A family of cells at a site corresponds to a family of cells at the origin. -/
theorem ncard_mv (e : Ix ≃ Ix) (Q : Finset (Finset Ix)) (R : Finset Ix → Prop)
    (h : ∀ S : Finset Ix, R S ↔ S.map e.toEmbedding ∈ Q) : {S | R S}.ncard = Q.card := by
  rw [← ncard_coe_finset, ← ncard_image_of_injective {S | R S} (Finset.map_injective e.toEmbedding)]
  congr 1
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact (h S).1 hS
  · intro hT
    exact ⟨T.map e.symm.toEmbedding, (h _).2 (by simpa [Finset.map_map] using hT),
      by simp [Finset.map_map]⟩

variable {a : ℤ → ℤ}

/-- Every site of an ideal stacking belongs to eight tetrahedra. Each of them has three contacts
inside a layer and three contacts between adjacent layers, counted here as ordered pairs. -/
theorem ideal_tet (ha : IsWord a) (i : Ix) : {S : Finset Ix | idTet a S ∧ i ∈ S}.ncard = 8 ∧
    ∀ S, idTet a S → i ∈ S → flatPairs a S = 6 ∧ steepPairs a S = 6 := by
  have h := isNormal_red ha i
  have h1 := check_triples _ h.one _ h.neg
  have hc := check_star_card _ h.one _ h.neg
  have key : ∀ S : Finset Ix, (idTet a S ∧ i ∈ S) ↔ S.map (mv a i).toEmbedding ∈
      (triples (red a i 1) (red a i (-1))).image (insert 0) := fun S => by
    rw [Finset.mem_image, ← h.tet_iff, idTet_mv, zero_mem_mv]
  have hstar : ∀ T ∈ triples (red a i 1) (red a i (-1)), T ⊆ star (red a i 1) (red a i (-1)) :=
    fun T hT => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).1
  constructor
  · rw [ncard_mv (mv a i) _ _ key, Finset.card_image_of_injOn, h1.1]
    intro T hT T' hT' he
    have n1 : (0 : Ix) ∉ T := fun h' => hc.2.2.2 (hstar T hT h')
    have n2 : (0 : Ix) ∉ T' := fun h' => hc.2.2.2 (hstar T' hT' h')
    rw [← Finset.erase_insert n1, he, Finset.erase_insert n2]
  · intro S hS hi
    obtain ⟨T, hT, hTS⟩ := Finset.mem_image.1 ((key S).1 ⟨hS, hi⟩)
    have hl : ∀ k ∈ insert 0 T, |k.2.2| ≤ 1 := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simp
      · exact layer_of_nearBox (hc.2.2.1 (hstar T hT hk))
    rw [← flatPairs_mv a i, ← steepPairs_mv a i, ← hTS, flatPairs_cw h hl, steepPairs_cw h hl]
    exact h1.2 T hT

/-- Every site of an ideal stacking belongs to six octahedra. Each of them has six contacts inside
the layers and six contacts between adjacent layers, counted here as ordered pairs. The three
opposite pairs have squared distance `2` and lie in adjacent layers. -/
theorem ideal_oct (ha : IsWord a) (i : Ix) : {S : Finset Ix | idOct a S ∧ i ∈ S}.ncard = 6 ∧
    ∀ S, idOct a S → i ∈ S → flatPairs a S = 12 ∧ steepPairs a S = 12 ∧
      ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → q3 a k k' ≠ 3 → q3 a k k' = 6 ∧ |k'.2.2 - k.2.2| = 1 := by
  have h := isNormal_red ha i
  have h1 := check_oct _ h.one _ h.neg
  have hc := check_star_card _ h.one _ h.neg
  have key : ∀ S : Finset Ix, (idOct a S ∧ i ∈ S) ↔ S.map (mv a i).toEmbedding ∈
      (six (red a i 1) (red a i (-1))).image (octAt (red a i 1) (red a i (-1))) := fun S => by
    rw [Finset.mem_image, ← h.oct_iff, idOct_mv, zero_mem_mv]
  constructor
  · rw [ncard_mv (mv a i) _ _ key, Finset.card_image_of_injOn, hc.2.1]
    intro o ho o' ho' he
    refine (h1 o' ho').2.1 o ho ?_
    rw [← he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro S hS hi
    obtain ⟨o, ho, hoS⟩ := Finset.mem_image.1 ((key S).1 ⟨hS, hi⟩)
    have hl := octAt_layers h.one h.neg (Finset.mem_filter.1 ho).1
    obtain ⟨-, -, -, h2, h3, h4⟩ := h1 o ho
    refine ⟨?_, ?_, fun k hk k' hk' hne hq => ?_⟩
    · rw [← flatPairs_mv a i, ← hoS, flatPairs_cw h hl, h2]
    · rw [← steepPairs_mv a i, ← hoS, steepPairs_cw h hl, h3]
    · have e1 : mv a i k ∈ octAt (red a i 1) (red a i (-1)) o := by
        rw [hoS]; exact Finset.mem_map_of_mem _ hk
      have e2 : mv a i k' ∈ octAt (red a i 1) (red a i (-1)) o := by
        rw [hoS]; exact Finset.mem_map_of_mem _ hk'
      have h5 := h4 _ e1 _ e2 (fun h' => hne ((mv a i).injective h'))
      rw [← q3_cw h.zero (hl _ e1) (hl _ e2), q3_mv, mv_layer, mv_layer, sub_sub_sub_cancel_right]
        at h5
      exact h5 hq

/-- Two sites are opposite in an octahedron exactly when their squared distance is `2`. -/
theorem opposite_iff (ha : IsWord a) (i k : Ix) :
    (∃ S, idOct a S ∧ i ∈ S ∧ k ∈ S ∧ i ≠ k ∧ q3 a i k ≠ 3) ↔ q3 a i k = 6 := by
  constructor
  · rintro ⟨S, hS, hi, hk, hne, hq⟩
    exact (((ideal_oct ha i).2 S hS hi).2.2 i hi k hk hne hq).1
  · intro hq
    have h := isNormal_red ha i
    have ho : mv a i k ∈ six (red a i 1) (red a i (-1)) := by
      rw [← h.partner_iff, ← mv_self a i, q3_mv, hq]
    refine ⟨(octAt (red a i 1) (red a i (-1)) (mv a i k)).map (mv a i).symm.toEmbedding,
      ?_, ?_, ?_, ?_, by rw [hq]; norm_num⟩
    · rw [← idOct_mv a i, Finset.map_map]
      simpa using h.octAt_isOct ho
    · rw [Finset.mem_map_equiv, Equiv.symm_symm, mv_self]
      exact Finset.mem_insert_self _ _
    · rw [Finset.mem_map_equiv, Equiv.symm_symm]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rintro rfl
      rw [q3_self] at hq
      exact absurd hq (by norm_num)

/-- The contacts of a site, moved to the origin. -/
theorem contact_mv_iff (ha : IsWord a) (i k : Ix) :
    q3 a i k = 3 ↔ mv a i k ∈ star (red a i 1) (red a i (-1)) := by
  rw [← (isNormal_red ha i).contact_iff, ← mv_self a i, q3_mv]

/-- The octahedral partners of a site, moved to the origin. -/
theorem partner_mv_iff (ha : IsWord a) (i k : Ix) :
    q3 a i k = 6 ↔ mv a i k ∈ six (red a i 1) (red a i (-1)) := by
  rw [← (isNormal_red ha i).partner_iff, ← mv_self a i, q3_mv]

theorem ncard_of_mv (e : Ix ≃ Ix) (Q : Finset Ix) (R : Ix → Prop) (h : ∀ k, R k ↔ e k ∈ Q) :
    {k | R k}.ncard = Q.card := by
  rw [← ncard_coe_finset, ← ncard_image_of_injective {k | R k} e.injective]
  congr 1
  ext k
  constructor
  · rintro ⟨k', hk, rfl⟩
    exact (h k').1 hk
  · intro hk
    exact ⟨e.symm k, (h _).2 (by simpa using hk), by simp⟩

/-- Every site of an ideal stacking has twelve contacts. -/
theorem ncard_contacts (ha : IsWord a) (i : Ix) : {k | q3 a i k = 3}.ncard = 12 := by
  have h := isNormal_red ha i
  rw [ncard_of_mv (mv a i) _ _ (contact_mv_iff ha i), (check_star_card _ h.one _ h.neg).1]

/-- Every site of an ideal stacking has six octahedral partners. -/
theorem ncard_partners (ha : IsWord a) (i : Ix) : {k | q3 a i k = 6}.ncard = 6 := by
  have h := isNormal_red ha i
  rw [ncard_of_mv (mv a i) _ _ (partner_mv_iff ha i), (check_star_card _ h.one _ h.neg).2.1]

end Crystal.Regular
