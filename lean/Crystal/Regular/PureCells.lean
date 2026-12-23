-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.CellVolumes
public import Crystal.Regular.ChartLabels
public import Crystal.Branch.ContactCurvature

/-! Contacts, cells and octahedral partners of a stacking whose bond lengths are close to one. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

/-- Both bond lengths differ from `1` by at most `1/40`. -/
structure NearOne (z : ℝ × ℝ) : Prop where
  l1 : 39/40 ≤ z.1
  u1 : z.1 ≤ 41/40
  l2 : 39/40 ≤ z.2
  u2 : z.2 ≤ 41/40

theorem box_nearOne {b s : ℝ} {z : ℝ × ℝ} (hb : 1 < b) (hs : 5 ≤ s) (hz : z ∈ box b s) :
    NearOne z := by
  obtain ⟨-, d1, -⟩ := radius_bounds hb hs
  have h1 : ‖z - (1,1)‖ < cb b/s := by rw [← dist_eq_norm]; exact mem_ball.1 hz
  have h2 : |z.1 - 1| ≤ 1/40 := (norm_fst_le (z - (1,1))).trans (h1.le.trans d1)
  have h3 : |z.2 - 1| ≤ 1/40 := (norm_snd_le (z - (1,1))).trans (h1.le.trans d1)
  rw [abs_le] at h2 h3
  constructor <;> linarith

variable {a : ℤ → ℤ} {z : ℝ × ℝ}

theorem NearOne.sq_le (hz : NearOne z) : z.1^2 ≤ 3*z.2^2 := by
  nlinarith [hz.l1, hz.u1, hz.l2, hz.u2]

/-! ### Distances -/

/-- Distances of the stacking are at least those of a slightly smaller unit stacking. -/
theorem NearOne.dist_lower (hz : NearOne z) (i k : Ix) :
    3/10*(q3 a i k : ℝ) ≤ dist (bar a z i) (bar a z k)^2 := by
  rw [bar_dist_sq a hz.sq_le]
  have h1 : (0:ℝ) ≤ p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1) := by
    exact_mod_cast p3_nonneg _ _ _
  have h2 : (q3 a i k : ℝ) = p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1)
      + 2*((k.2.2 - i.2.2 : ℤ) : ℝ)^2 := by unfold q3; push_cast; ring
  rw [h2]
  have h3 : 0 ≤ ((k.2.2 - i.2.2 : ℤ) : ℝ)^2 := sq_nonneg _
  have h4 : 9/10 ≤ z.1^2 := by nlinarith [hz.l1]
  have h5 : z.1^2 ≤ 1681/1600 := by nlinarith [hz.l1, hz.u1]
  have h6 : 1521/1600 ≤ z.2^2 := by nlinarith [hz.l2]
  have h7 := mul_le_mul_of_nonneg_left h4 h1
  have h8 := mul_le_mul_of_nonneg_left (show 6/10 ≤ z.2^2 - z.1^2/3 by linarith) h3
  linarith

theorem NearOne.injective (hz : NearOne z) (ha : IsWord a) : Function.Injective (bar a z) := by
  intro i k h
  have h1 := hz.dist_lower (a := a) i k
  rw [h, dist_self] at h1
  have h2 : (q3 a i k : ℝ) ≤ 0 := by linarith
  have h3 : q3 a i k ≤ 0 := by exact_mod_cast h2
  exact (q3_eq_zero_iff ha).1 (le_antisymm h3 (q3_nonneg a i k))

/-- The length of a contact is `z.1` inside a layer and `z.2` between adjacent layers. -/
theorem NearOne.dist_contact (hz : NearOne z) (ha : IsWord a) {i k : Ix} (h : q3 a i k = 3) :
    dist (bar a z i) (bar a z k) = if k.2.2 - i.2.2 = 0 then z.1 else z.2 := by
  have h1 := bar_dist_sq a hz.sq_le i k
  have h0 := dist_nonneg (x := bar a z i) (y := bar a z k)
  have hj : |k.2.2 - i.2.2| ≤ 1 := by
    rcases table ha (show q3 a i k < 9 by omega) with h | h | h | h <;> omega
  rw [h] at h1
  split_ifs with h2
  · refine (sq_eq_sq₀ h0 (by linarith [hz.l1])).1 ?_
    rw [h1, h2]
    norm_num
  · have h3 : (k.2.2 - i.2.2)^2 = 1 := by
      have : k.2.2 - i.2.2 = 1 ∨ k.2.2 - i.2.2 = -1 := by rw [abs_le] at hj; omega
      rcases this with h | h <;> rw [h] <;> norm_num
    have h4 : ((k.2.2 - i.2.2 : ℤ) : ℝ)^2 = 1 := by exact_mod_cast h3
    refine (sq_eq_sq₀ h0 (by linarith [hz.l2])).1 ?_
    rw [h1, h4]
    norm_num

/-- The length of an octahedral diagonal. -/
theorem NearOne.dist_partner (hz : NearOne z) (ha : IsWord a) {i k : Ix} (h : q3 a i k = 6) :
    dist (bar a z i) (bar a z k) = √(z.1^2 + z.2^2) := by
  have h1 := bar_dist_sq a hz.sq_le i k
  have hj : |k.2.2 - i.2.2| = 1 := by
    rcases table ha (show q3 a i k < 9 by omega) with h | h | h | h <;> omega
  have h3 : (k.2.2 - i.2.2)^2 = 1 := by rw [← sq_abs, hj]; norm_num
  have h4 : ((k.2.2 - i.2.2 : ℤ) : ℝ)^2 = 1 := by exact_mod_cast h3
  rw [h, h4] at h1
  rw [← sqrt_sq (dist_nonneg (x := bar a z i) (y := bar a z k)), h1]
  congr 1
  push_cast
  ring

/-- The contacts of the stacking are the ideal contacts. -/
theorem NearOne.ct_iff (hz : NearOne z) (ha : IsWord a) (i k : Ix) :
    Ct (range (bar a z)) (bar a z i) (bar a z k) ↔ q3 a i k = 3 := by
  constructor
  · rintro ⟨-, -, hne, hd⟩
    have h1 := hz.dist_lower (a := a) i k
    have h2 := dist_nonneg (x := bar a z i) (y := bar a z k)
    have h3 : (q3 a i k : ℝ) < 5 := by nlinarith
    have h4 : q3 a i k < 5 := by exact_mod_cast h3
    rcases table ha (show q3 a i k < 9 by omega) with h | h | h | h
    · exact absurd (by rw [h.2]) hne
    · exact h.1
    · omega
    · omega
  · intro h
    refine ⟨mem_range_self _, mem_range_self _, fun he => ?_, ?_⟩
    · rw [hz.injective ha he, q3_self] at h
      omega
    · rw [hz.dist_contact ha h]
      split_ifs
      · linarith [hz.u1]
      · linarith [hz.u2]

/-! ### Sums over contacts -/

/-- A sum over the contacts of a site of a function of the layer difference. -/
theorem contact_sum_layers (ha : IsWord a) (g : ℤ → ℝ) (i : Ix) :
    ∑ᶠ k ∈ {k | q3 a i k = 3}, g (k.2.2 - i.2.2) = 6*g 0 + 3*g 1 + 3*g (-1) := by
  have hn := isNormal_red ha i
  have h1 : BijOn (mv a i) {k | q3 a i k = 3} (star (red a i 1) (red a i (-1)) : Set Ix) := by
    refine ⟨fun k hk => (contact_mv_iff ha i k).1 hk, (mv a i).injective.injOn, fun k hk => ?_⟩
    refine ⟨(mv a i).symm k, ?_, by simp⟩
    rw [mem_ofPred_eq, contact_mv_iff ha, Equiv.apply_symm_apply]
    exact hk
  rw [finsum_mem_eq_of_bijOn (g := fun k : Ix => g k.2.2) (mv a i) h1
    fun k _ => by rw [mv_layer], finsum_mem_coe_finset, sum_star_layers g _ hn.one _ hn.neg]

theorem NearOne.contacts_bijOn (hz : NearOne z) (ha : IsWord a) (i : Ix) :
    BijOn (bar a z) {k | q3 a i k = 3} {y | Ct (range (bar a z)) (bar a z i) y} := by
  refine ⟨fun k hk => (hz.ct_iff ha i k).2 hk, (hz.injective ha).injOn, ?_⟩
  intro y hy
  obtain ⟨k, rfl⟩ := hy.2.1
  exact ⟨k, (hz.ct_iff ha i k).1 hy, rfl⟩

/-- A sum over the ideal contacts of a function of the length. -/
theorem NearOne.sum_contacts (hz : NearOne z) (ha : IsWord a) (g : ℝ → ℝ) (i : Ix) :
    ∑ᶠ k ∈ {k | q3 a i k = 3}, g (dist (bar a z i) (bar a z k)) = 6*g z.1 + 6*g z.2 := by
  rw [finsum_mem_congr rfl (g := fun k : Ix => (fun j : ℤ => g (if j = 0 then z.1 else z.2))
    (k.2.2 - i.2.2)) fun k hk => by rw [hz.dist_contact ha hk],
    contact_sum_layers ha fun j : ℤ => g (if j = 0 then z.1 else z.2)]
  norm_num
  ring

/-! ### Sums over a cell -/

/-- The edge sum of a set of sites. -/
theorem NearOne.eSum_image (hz : NearOne z) (ha : IsWord a) (g : ℝ → ℝ) (T : Finset Ix) :
    eSum (range (bar a z)) g (T.image (bar a z))
      = ((flatPairs a T : ℝ)*g z.1 + (steepPairs a T : ℝ)*g z.2)/2 := by
  have hinj := (hz.injective ha).injOn (s := (T : Set Ix))
  unfold eSum flatPairs steepPairs
  congr 1
  rw [Finset.sum_image hinj, Finset.sum_congr rfl fun k _ => Finset.sum_image hinj,
    ← Finset.sum_product', ← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ite_congr (propext (hz.ct_iff ha e.1 e.2)) (fun _ => rfl) (fun _ => rfl)]
  by_cases h : q3 a e.1 e.2 = 3
  · have hj : |e.2.2.2 - e.1.2.2| ≤ 1 := by
      rcases table ha (show q3 a e.1 e.2 < 9 by omega) with h | h | h | h <;> omega
    rw [hz.dist_contact ha h]
    by_cases h1 : e.2.2.2 - e.1.2.2 = 0
    · rw [h1]
      simp [h, show e.1.2.2 = e.2.2.2 by omega]
    · have h2 : |e.2.2.2 - e.1.2.2| = 1 := by
        rw [abs_eq (by norm_num)]; rw [abs_le] at hj; omega
      simp [h, h1, h2, show ¬ e.1.2.2 = e.2.2.2 by omega]
  · simp [h]

/-- The sum over the three diagonals of an octahedron. -/
theorem NearOne.oSum_image (hz : NearOne z) (ha : IsWord a) (g : ℝ → ℝ) {T : Finset Ix}
    (hT : idOct a T) :
    oSum (range (bar a z)) g (T.image (bar a z)) = 3*g √(z.1^2 + z.2^2) := by
  have hi := hz.injective ha
  have hinj := hi.injOn (s := (T : Set Ix))
  unfold oSum
  rw [Finset.sum_image hinj, Finset.sum_congr rfl (g := fun _ => g √(z.1^2 + z.2^2)),
    Finset.sum_const, hT.1]
  · norm_num; ring
  intro k hk
  rw [Finset.sum_image hinj]
  obtain ⟨k', ⟨h1, h2, h3⟩, h4⟩ := hT.2 k hk
  have hc : ∀ l, (bar a z k ≠ bar a z l ∧ ¬ Ct (range (bar a z)) (bar a z k) (bar a z l))
      ↔ (l ≠ k ∧ q3 a k l ≠ 3) := fun l => by
    rw [hz.ct_iff ha, hi.ne_iff, ne_comm]
  rw [Finset.sum_eq_single k']
  · rw [ite_eq_left ((hc k').2 ⟨h2, h3⟩), hz.dist_partner ha
      (((ideal_oct ha k).2 T hT hk).2.2 k hk k' h1 h2.symm h3).1]
  · intro l hl hne
    rw [ite_eq_right]
    intro h
    exact hne (h4 l ⟨hl, (hc l).1 h⟩)
  · exact fun h => absurd h1 h

/-- The tetrahedra of the stacking are the ideal tetrahedra. -/
theorem NearOne.isTet_image (hz : NearOne z) (ha : IsWord a) (T : Finset Ix) :
    isTet (range (bar a z)) (T.image (bar a z)) ↔ idTet a T := by
  have hi := hz.injective ha
  unfold isTet idTet
  rw [Finset.card_image_of_injective _ hi]
  refine and_congr_right fun _ => ?_
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun k _ => forall₂_congr fun k' _ => ?_
  rw [hz.ct_iff ha, hi.ne_iff]

/-- The octahedra of the stacking are the ideal octahedra. -/
theorem NearOne.isOct_image (hz : NearOne z) (ha : IsWord a) (T : Finset Ix) :
    isOct (range (bar a z)) (T.image (bar a z)) ↔ idOct a T := by
  have hi := hz.injective ha
  unfold isOct idOct
  rw [Finset.card_image_of_injective _ hi]
  refine and_congr_right fun _ => ?_
  have h1 : ((T.image (bar a z) : Finset E3) : Set E3) ⊆ range (bar a z) := by
    rw [Finset.coe_image]; exact image_subset_range _ _
  rw [and_iff_right h1]
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun k _ => ?_
  constructor
  · rintro ⟨y, ⟨hy, h2, h3⟩, h4⟩
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
    refine ⟨k', ⟨hk', fun h => h2 (by rw [h]), fun h => h3 ((hz.ct_iff ha k k').2 h)⟩, ?_⟩
    rintro l ⟨h5, h6, h7⟩
    exact hi (h4 _ ⟨Finset.mem_image_of_mem _ h5, hi.ne h6, by rwa [hz.ct_iff ha]⟩)
  · rintro ⟨k', ⟨hk', h2, h3⟩, h4⟩
    refine ⟨bar a z k', ⟨Finset.mem_image_of_mem _ hk', hi.ne h2, by rwa [hz.ct_iff ha]⟩, ?_⟩
    rintro y ⟨hy, h6, h7⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    rw [h4 l ⟨hl, fun h => h6 (by rw [h]), fun h => h7 ((hz.ct_iff ha k l).2 h)⟩]

/-- The cells at a site are the images of the ideal cells. -/
theorem NearOne.cells_bijOn (hz : NearOne z) (ha : IsWord a) (i : Ix) :
    BijOn (fun T : Finset Ix => T.image (bar a z)) {T | (idTet a T ∨ idOct a T) ∧ i ∈ T}
      {S | (isTet (range (bar a z)) S ∨ isOct (range (bar a z)) S) ∧ bar a z i ∈ S} := by
  have hi := hz.injective ha
  refine ⟨?_, (Finset.image_injective hi).injOn, ?_⟩
  · rintro T ⟨hT, hiT⟩
    exact ⟨by rwa [hz.isTet_image ha, hz.isOct_image ha], Finset.mem_image_of_mem _ hiT⟩
  · rintro S ⟨hS, hiS⟩
    have h1 : (S : Set E3) ⊆ bar a z '' univ := by
      rw [image_univ]
      rcases hS with hS | hS
      · intro y hy
        by_cases h : y = bar a z i
        · rw [h]; exact mem_range_self i
        · exact (hS.2 y hy _ hiS h).1
      · exact hS.2.1
    obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 h1
    rw [hz.isTet_image ha, hz.isOct_image ha] at hS
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 hiS
    exact ⟨T, ⟨hS, hi he ▸ hk⟩, rfl⟩

theorem finsum_const_on {α : Type*} {t : Set α} {g : α → ℝ} {c : ℝ} (ht : t.ncard ≠ 0)
    (h : ∀ x ∈ t, g x = c) : ∑ᶠ x ∈ t, g x = t.ncard*c := by
  have hf := finite_of_ncard_ne_zero ht
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_congr rfl fun x hx =>
    h x (hf.mem_toFinset.1 hx), Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ hf]

/-- A sum over the cells at a site of a function that is constant on the tetrahedra and on the
octahedra. -/
theorem NearOne.sum_cells (hz : NearOne z) (ha : IsWord a) (i : Ix) {G : Finset E3 → ℝ} {t o : ℝ}
    (h4 : ∀ T, idTet a T → G (T.image (bar a z)) = t)
    (h6 : ∀ T, idOct a T → G (T.image (bar a z)) = o) :
    ∑ᶠ S ∈ {S | (isTet (range (bar a z)) S ∨ isOct (range (bar a z)) S) ∧ bar a z i ∈ S}, G S
      = 8*t + 6*o := by
  have c4 := (ideal_tet ha i).1
  have c6 := (ideal_oct ha i).1
  rw [← finsum_mem_eq_of_bijOn (f := fun T : Finset Ix => G (T.image (bar a z))) _
    (hz.cells_bijOn ha i) fun _ _ => rfl]
  have h1 : {T : Finset Ix | (idTet a T ∨ idOct a T) ∧ i ∈ T}
      = {T | idTet a T ∧ i ∈ T} ∪ {T | idOct a T ∧ i ∈ T} := by
    ext T
    simp only [mem_union, mem_ofPred_eq, or_and_right]
  have h2 : Disjoint {T : Finset Ix | idTet a T ∧ i ∈ T} {T | idOct a T ∧ i ∈ T} := by
    rw [Set.disjoint_left]
    rintro T ⟨h, -⟩ ⟨h', -⟩
    have e1 := h.1
    have e2 := h'.1
    omega
  rw [h1, finsum_mem_union h2 (finite_of_ncard_ne_zero (by rw [c4]; norm_num))
    (finite_of_ncard_ne_zero (by rw [c6]; norm_num)),
    finsum_const_on (by rw [c4]; norm_num) fun T hT => h4 T hT.1,
    finsum_const_on (by rw [c6]; norm_num) fun T hT => h6 T hT.1, c4, c6]
  norm_num

/-! ### Octahedral partners -/

/-- The octahedral partners of a site are the sites with `q3 = 6`. -/
theorem NearOne.opp_iff (hz : NearOne z) (ha : IsWord a) (i k : Ix) :
    Opp (range (bar a z)) (bar a z i) (bar a z k) ↔ q3 a i k = 6 := by
  have hi := hz.injective ha
  rw [← opposite_iff ha i k]
  constructor
  · rintro ⟨S, hS, h1, h2, h3, h4⟩
    obtain ⟨T, ⟨-, hiT⟩, rfl⟩ := (hz.cells_bijOn ha i).surjOn ⟨Or.inr hS, h1⟩
    refine ⟨T, (hz.isOct_image ha T).1 hS, hiT, ?_, fun h => h3 (by rw [h]), ?_⟩
    · obtain ⟨l, hl, he⟩ := Finset.mem_image.1 h2
      exact hi he ▸ hl
    · rwa [hz.ct_iff ha] at h4
  · rintro ⟨T, hT, h1, h2, h3, h4⟩
    exact ⟨T.image (bar a z), (hz.isOct_image ha T).2 hT, Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2, hi.ne h3, by rwa [hz.ct_iff ha]⟩

end Crystal.Regular
