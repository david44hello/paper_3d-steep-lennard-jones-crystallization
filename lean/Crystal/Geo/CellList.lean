-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Shells

/-! The tetrahedra and octahedra of a packing of layers: complete list and incidence counts. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Geo

variable {σ : ℤ → ZMod 3} {P Q x x' : Z3} {S : Set Z3} {k k' : Fin 3}

/-! ### The listed cells -/

/-- The vertices of the two tetrahedra of a unit cell. -/
def tetLab (ε : ℤ) : Fin 3 → Fin 4 → Z3
  | 2 => ![e' ε + d' ε, e' ε + g' ε, d' ε + g' ε, e' ε + d' ε + g' ε]
  | _ => ![0, e' ε, d' ε, g' ε]

/-- The vertices of the octahedron of a unit cell, in opposite pairs. -/
def octLab (ε : ℤ) (a : Fin 3 × Bool) : Z3 :=
  if a.2 then ![e' ε, d' ε, g' ε] a.1 else ![d' ε + g' ε, e' ε + g' ε, e' ε + d' ε] a.1

theorem tetLab_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ k ∈ ({0, 2} : Finset (Fin 3)),
    Finset.univ.image (tetLab ε k) = cell0 ε k ∧
    (∀ i j, tetLab ε k i = tetLab ε k j → i = j) ∧
    ∀ i j, i ≠ j → N (tetLab ε k i - tetLab ε k j) = 9 := by decide +kernel

theorem octLab_check : ∀ ε ∈ ({1, -1} : Finset ℤ),
    Finset.univ.image (octLab ε) = cell0 ε 1 ∧
    (∀ a b, octLab ε a = octLab ε b → a = b) ∧
    (∀ i, N (octLab ε (i, true) - octLab ε (i, false)) = 18) ∧
    ∀ i j s t, i ≠ j → N (octLab ε (i, s) - octLab ε (j, t)) = 9 := by decide +kernel

theorem eps_mem (σ : ℤ → ZMod 3) (i : ℤ) : eps σ i ∈ ({1, -1} : Finset ℤ) := by
  simpa using eps_eq σ i

/-- The first and the third part of a unit cell are regular tetrahedra. -/
theorem isTet_cell (σ : ℤ → ZMod 3) (x : Z3) (hk : k = 0 ∨ k = 2) :
    IsTet nz (cellAt σ x k : Set Z3) := by
  obtain ⟨h1, h2, h3⟩ := tetLab_check _ (eps_mem σ x.2.2) k (by simpa using hk)
  refine ⟨fun i => x + tetLab (eps σ x.2.2) k i, fun i j h => h2 i j (add_left_cancel h), ?_,
    fun i j hij => ?_⟩
  · rw [cellAt, ← h1, Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
    rfl
  · rw [nz, add_sub_add_left_eq_sub]; exact h3 i j hij

/-- The middle part of a unit cell is a regular octahedron. -/
theorem isOct_cell (σ : ℤ → ZMod 3) (x : Z3) : IsOct nz fz (cellAt σ x 1 : Set Z3) := by
  obtain ⟨h1, h2, h3, h4⟩ := octLab_check _ (eps_mem σ x.2.2)
  refine ⟨fun i => x + octLab (eps σ x.2.2) i, fun i j h => h2 i j (add_left_cancel h), ?_,
    fun i => ?_, fun i j s t hij => ?_⟩
  · rw [cellAt, ← h1, Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
    rfl
  · rw [fz, add_sub_add_left_eq_sub]; exact h3 i
  · rw [nz, add_sub_add_left_eq_sub]; exact h4 i j s t hij

/-- Offsets of the vertices of a cell, with the residues of the two layers. -/
theorem cell0_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ k, ∀ c ∈ cell0 ε k,
    (c.2.2 = 0 ∨ c.2.2 = 1) ∧ ∀ ε' ∈ ({1, -1} : Finset ℤ), Residue ε ε' c := by decide +kernel

/-- The vertices of the cells are sites. -/
theorem cell_subset (h : Adj σ) (hx : x ∈ Site σ) (k : Fin 3) :
    (cellAt σ x k : Set Z3) ⊆ Site σ := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨h1, h2⟩ := cell0_check _ (eps_mem σ x.2.2) k c hc
  exact site_of_residue h hx (h1.imp_right Or.inl) (h2 _ (dn_mem σ x))

/-! ### Uniqueness -/

theorem cell0_translate : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ), ∀ k k',
    ∀ c ∈ cell0 ε k, ∀ u ∈ cell0 ε' k',
    cell0 ε k = (cell0 ε' k').image (c - u + ·) → c - u = 0 ∧ k = k' := by decide +kernel

theorem cell0_nonempty : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ k, ∃ c, c ∈ cell0 ε k := by
  intro ε _ k
  fin_cases k
  · exact ⟨0, by simp [cell0]⟩
  · exact ⟨e' ε, by simp [cell0]⟩
  · exact ⟨e' ε + d' ε, by simp [cell0]⟩

/-- A cell determines its corner and its place in the unit cell. -/
theorem cell_inj (h : cellAt σ x k = cellAt σ x' k') : x = x' ∧ k = k' := by
  obtain ⟨c, hc⟩ := cell0_nonempty _ (eps_mem σ x.2.2) k
  have h1 : x + c ∈ cellAt σ x' k' := by
    rw [← h]; exact Finset.mem_image_of_mem _ hc
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h1
  have hcu : c - u = x' - x := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm c x, ← he]
  have h2 : cell0 (eps σ x.2.2) k = (cell0 (eps σ x'.2.2) k').image (c - u + ·) := by
    have h3 := congrArg (Finset.image (-x + ·)) h
    rw [cellAt, cellAt, Finset.image_image, Finset.image_image] at h3
    have h4 : ((fun y => -x + y) ∘ fun y => x + y) = id := by funext y; simp
    have h5 : ((fun y => -x + y) ∘ fun y => x' + y) = fun y => c - u + y := by
      funext y; simp only [Function.comp_apply]; rw [hcu]; abel
    rwa [h4, h5, Finset.image_id] at h3
  obtain ⟨h3, h4⟩ := cell0_translate _ (eps_mem σ x.2.2) _ (eps_mem σ x'.2.2) k k' c hc u hu h2
  rw [hcu, sub_eq_zero] at h3
  exact ⟨h3.symm, h4⟩

/-! ### The cells at a site -/

/-- Offsets of the corners of the cells of one kind that contain a given site. -/
def corners (ε ε' : ℤ) (k : Fin 3) : Finset Z3 :=
  ((cell0 ε k).filter fun c => c.2.2 = 0).image Neg.neg ∪
    ((cell0 (-ε') k).filter fun c => c.2.2 = 1).image Neg.neg

/-- The eight tetrahedra at a site. -/
def tetIdx (ε ε' : ℤ) : Finset (Z3 × Fin 3) :=
  (corners ε ε' 0).image (fun δ => (δ, 0)) ∪ (corners ε ε' 2).image (fun δ => (δ, 2))

/-- The six octahedra at a site. -/
def octIdx (ε ε' : ℤ) : Finset (Z3 × Fin 3) := (corners ε ε' 1).image fun δ => (δ, 1)

/-- A cell at a site, relative to the site. -/
def shiftCell (ε ε' : ℤ) (p : Z3 × Fin 3) : Finset Z3 :=
  (cell0 (if p.1.2.2 = 0 then ε else -ε') p.2).image (p.1 + ·)

theorem tetIdx_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ p ∈ tetIdx ε ε', (p.1.2.2 = 0 ∨ p.1.2.2 = -1) ∧ Residue ε ε' p.1 ∧
      0 ∈ shiftCell ε ε' p ∧ (p.2 = 0 ∨ p.2 = 2) := by decide +kernel

theorem octIdx_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ p ∈ octIdx ε ε', (p.1.2.2 = 0 ∨ p.1.2.2 = -1) ∧ Residue ε ε' p.1 ∧
      0 ∈ shiftCell ε ε' p ∧ p.2 = 1 := by decide +kernel

/-- Three mutually touching contacts complete a listed tetrahedron. -/
theorem tet_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', B a b = 9 → ∀ c ∈ Star ε ε', B a c = 9 → B b c = 9 →
    ∃ p ∈ tetIdx ε ε', ({0, a, b, c} : Finset Z3) = shiftCell ε ε' p := by decide +kernel

/-- A site, one of its six second neighbours, and the common contacts of the two. -/
def octSet (ε ε' : ℤ) (o : Z3) : Finset Z3 :=
  insert 0 (insert o ((Star ε ε').filter fun a => B o a = 18))

/-- A second neighbour completes a listed octahedron. -/
theorem oct_check : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ), ∀ o ∈ Far ε ε',
    (octSet ε ε' o).card = 6 ∧ ∃ p ∈ octIdx ε ε', octSet ε ε' o = shiftCell ε ε' p := by
  decide +kernel

theorem eps_shift (hp : Q.2.2 = 0 ∨ Q.2.2 = -1) :
    eps σ (P + Q).2.2 = if Q.2.2 = 0 then up σ P else -dn σ P := by
  rcases hp with h | h
  · simp only [Prod.snd_add, h, add_zero, ite_true]; rfl
  · simp only [Prod.snd_add, h, dn, neg_neg]
    rw [ite_eq_right (by norm_num)]; rfl

theorem cell_shift {p : Z3 × Fin 3} (hp : p.1.2.2 = 0 ∨ p.1.2.2 = -1) :
    cellAt σ (P + p.1) p.2 = (shiftCell (up σ P) (dn σ P) p).image (P + ·) := by
  rw [cellAt, eps_shift hp, shiftCell, Finset.image_image]
  congr 1
  funext y
  simp only [Function.comp_apply, add_assoc]

theorem corner_site (h : Adj σ) (hP : P ∈ Site σ) {p : Z3 × Fin 3}
    (hp : p.1.2.2 = 0 ∨ p.1.2.2 = -1) (hr : Residue (up σ P) (dn σ P) p.1) : P + p.1 ∈ Site σ :=
  site_of_residue h hP (hp.imp_right Or.inr) hr

theorem others_four : ∀ i : Fin 4, ∃ i₁ i₂ i₃ : Fin 4, i ≠ i₁ ∧ i ≠ i₂ ∧ i ≠ i₃ ∧ i₁ ≠ i₂ ∧
    i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ ∀ j, j = i ∨ j = i₁ ∨ j = i₂ ∨ j = i₃ := by decide

theorem mem_star_of_contact (h : Adj σ) (hP : P ∈ Site σ) (hQ : Q ∈ Site σ) (hn : nz P Q) :
    Q - P ∈ Star (up σ P) (dn σ P) := by
  have : Q - P ∈ {Δ | P + Δ ∈ Site σ ∧ N Δ = 9} :=
    ⟨by rwa [add_sub_cancel], by rw [N_sub_comm]; exact hn⟩
  rw [contacts h hP] at this
  exact this

theorem mem_far_of_second (h : Adj σ) (hP : P ∈ Site σ) (hQ : Q ∈ Site σ) (hn : fz P Q) :
    Q - P ∈ Far (up σ P) (dn σ P) := by
  have : Q - P ∈ {Δ | P + Δ ∈ Site σ ∧ N Δ = 18} :=
    ⟨by rwa [add_sub_cancel], by rw [N_sub_comm]; exact hn⟩
  rw [seconds h hP] at this
  exact this

theorem B_eq_of_N {a b : Z3} {l m n : ℤ} (ha : N a = l) (hb : N b = m) (hab : N (a - b) = n) :
    B a b = l + m - n := by
  have := N_sub a b
  linarith

/-- Every regular tetrahedron at a site is one of the eight listed ones. -/
theorem tet_rooted (h : Adj σ) (hP : P ∈ Site σ) (hS : S ⊆ Site σ) (hT : IsTet nz S)
    (hPS : P ∈ S) : ∃ p ∈ tetIdx (up σ P) (dn σ P), S = (cellAt σ (P + p.1) p.2 : Set Z3) := by
  obtain ⟨v, -, rfl, hv⟩ := hT
  obtain ⟨i, rfl⟩ := hPS
  obtain ⟨i₁, i₂, i₃, h1, h2, h3, h12, h13, h23, hall⟩ := others_four i
  have hs : ∀ j, v j ∈ Site σ := fun j => hS ⟨j, rfl⟩
  have hN : ∀ {j}, i ≠ j → N (v j - v i) = 9 := fun hj => by rw [N_sub_comm]; exact hv i _ hj
  have hB : ∀ {j l}, i ≠ j → i ≠ l → j ≠ l → B (v j - v i) (v l - v i) = 9 := fun hj hl hjl =>
    (B_eq_of_N (hN hj) (hN hl) (n := 9)
      (by rw [sub_sub_sub_cancel_right]; exact hv _ _ hjl)).trans (by norm_num)
  obtain ⟨p, hp, he⟩ := tet_check _ (up_mem σ (v i)) _ (dn_mem σ (v i))
    _ (mem_star_of_contact h hP (hs i₁) (hv _ _ h1)) _
    (mem_star_of_contact h hP (hs i₂) (hv _ _ h2)) (hB h1 h2 h12) _
    (mem_star_of_contact h hP (hs i₃) (hv _ _ h3)) (hB h1 h3 h13) (hB h2 h3 h23)
  refine ⟨p, hp, ?_⟩
  rw [cell_shift (tetIdx_check _ (up_mem σ _) _ (dn_mem σ _) p hp).1, ← he]
  ext y
  simp only [mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨v j - v i, ?_, add_sub_cancel _ _⟩
    rcases hall j with rfl | rfl | rfl | rfl
    · exact Or.inl (sub_self _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm⟩
    · exact ⟨i₁, (add_sub_cancel _ _).symm⟩
    · exact ⟨i₂, (add_sub_cancel _ _).symm⟩
    · exact ⟨i₃, (add_sub_cancel _ _).symm⟩

/-- Every regular octahedron at a site is one of the six listed ones. -/
theorem oct_rooted (h : Adj σ) (hP : P ∈ Site σ) (hS : S ⊆ Site σ) (hO : IsOct nz fz S)
    (hPS : P ∈ S) : ∃ p ∈ octIdx (up σ P) (dn σ P), S = (cellAt σ (P + p.1) p.2 : Set Z3) := by
  obtain ⟨v, hinj, rfl, hf, hn⟩ := hO
  obtain ⟨⟨i, s⟩, rfl⟩ := hPS
  have hs : ∀ a, v a ∈ Site σ := fun a => hS ⟨a, rfl⟩
  have hopp : ∀ j t, fz (v (j, t)) (v (j, !t)) := fun j t => by
    cases t
    · rw [Bool.not_false, fz, N_sub_comm]; exact hf j
    · exact hf j
  have hfar := mem_far_of_second h hP (hs (i, !s)) (hopp i s)
  obtain ⟨hcard, p, hp, he⟩ := oct_check _ (up_mem σ (v (i, s))) _ (dn_mem σ (v (i, s))) _ hfar
  refine ⟨p, hp, ?_⟩
  rw [cell_shift (octIdx_check _ (up_mem σ _) _ (dn_mem σ _) p hp).1, ← he]
  have hsub : Finset.univ.image v ⊆
      (octSet (up σ (v (i, s))) (dn σ (v (i, s))) (v (i, !s) - v (i, s))).image
        (v (i, s) + ·) := by
    intro y hy
    obtain ⟨⟨j, t⟩, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨v (j, t) - v (i, s), ?_, add_sub_cancel _ _⟩
    rw [octSet, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
    by_cases hij : i = j
    · subst hij
      by_cases hst : t = s
      · left; rw [hst, sub_self]
      · right; left
        rw [Bool.eq_not_of_ne hst]
    · right; right
      refine ⟨mem_star_of_contact h hP (hs (j, t)) (hn i j s t hij), ?_⟩
      have h1 : N (v (i, !s) - v (i, s)) = 18 := by rw [N_sub_comm]; exact hopp i s
      have h2 : N (v (j, t) - v (i, s)) = 9 := by rw [N_sub_comm]; exact hn i j s t hij
      rw [B_eq_of_N h1 h2 (n := 9) (by rw [sub_sub_sub_cancel_right]; exact hn i j (!s) t hij)]
      norm_num
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj]
    refine Finset.card_image_le.trans ?_
    rw [hcard]; decide)
  rw [← heq, Finset.coe_image, Finset.coe_univ, image_univ]

/-! ### No foreign cells -/

/-- The regular tetrahedra are the listed ones. -/
theorem tet_iff (h : Adj σ) (hS : S ⊆ Site σ) :
    IsTet nz S ↔ ∃ x ∈ Site σ, S = cellAt σ x 0 ∨ S = cellAt σ x 2 := by
  constructor
  · intro hT
    obtain ⟨v, -, hv, -⟩ := id hT
    have hP : v 0 ∈ S := by rw [hv]; exact ⟨0, rfl⟩
    obtain ⟨p, hp, he⟩ := tet_rooted h (hS hP) hS hT hP
    obtain ⟨h1, h2, -, h4⟩ := tetIdx_check _ (up_mem σ _) _ (dn_mem σ _) p hp
    refine ⟨_, corner_site h (hS hP) h1 h2, ?_⟩
    rcases h4 with h4 | h4 <;> rw [h4] at he
    · exact Or.inl he
    · exact Or.inr he
  · rintro ⟨x, -, rfl | rfl⟩
    · exact isTet_cell σ x (Or.inl rfl)
    · exact isTet_cell σ x (Or.inr rfl)

/-- The regular octahedra are the listed ones. -/
theorem oct_iff (h : Adj σ) (hS : S ⊆ Site σ) :
    IsOct nz fz S ↔ ∃ x ∈ Site σ, S = cellAt σ x 1 := by
  constructor
  · intro hO
    obtain ⟨v, -, hv, -⟩ := id hO
    have hP : v (0, true) ∈ S := by rw [hv]; exact ⟨_, rfl⟩
    obtain ⟨p, hp, he⟩ := oct_rooted h (hS hP) hS hO hP
    obtain ⟨h1, h2, -, h4⟩ := octIdx_check _ (up_mem σ _) _ (dn_mem σ _) p hp
    rw [h4] at he
    exact ⟨_, corner_site h (hS hP) h1 h2, he⟩
  · rintro ⟨x, -, rfl⟩
    exact isOct_cell σ x

/-- A regular tetrahedron has exactly one corner and one place. -/
theorem tet_unique (h : Adj σ) (hS : S ⊆ Site σ) (hT : IsTet nz S) :
    ∃! p : Z3 × Fin 3, p.1 ∈ Site σ ∧ (p.2 = 0 ∨ p.2 = 2) ∧ S = cellAt σ p.1 p.2 := by
  have huniq : ∀ p q : Z3 × Fin 3, S = cellAt σ p.1 p.2 → S = cellAt σ q.1 q.2 → q = p :=
    fun p q hp hq => by
      obtain ⟨h1, h2⟩ := cell_inj (Finset.coe_injective (hq.symm.trans hp))
      exact Prod.ext h1 h2
  obtain ⟨x, hx, he | he⟩ := (tet_iff h hS).mp hT
  · exact ⟨(x, 0), ⟨hx, Or.inl rfl, he⟩, fun q hq => huniq _ q he hq.2.2⟩
  · exact ⟨(x, 2), ⟨hx, Or.inr rfl, he⟩, fun q hq => huniq _ q he hq.2.2⟩

/-- A regular octahedron has exactly one corner. -/
theorem oct_unique (h : Adj σ) (hS : S ⊆ Site σ) (hO : IsOct nz fz S) :
    ∃! x : Z3, x ∈ Site σ ∧ S = cellAt σ x 1 := by
  obtain ⟨x, hx, he⟩ := (oct_iff h hS).mp hO
  exact ⟨x, ⟨hx, he⟩, fun y hy => (cell_inj (Finset.coe_injective (hy.2.symm.trans he))).1⟩

/-! ### Counts -/

theorem tets_at (h : Adj σ) (hP : P ∈ Site σ) : {S | S ⊆ Site σ ∧ IsTet nz S ∧ P ∈ S} =
    (fun p : Z3 × Fin 3 => (cellAt σ (P + p.1) p.2 : Set Z3)) ''
      (tetIdx (up σ P) (dn σ P) : Set (Z3 × Fin 3)) := by
  ext S
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, hp, he⟩ := tet_rooted h hP h1 h2 h3
    exact ⟨p, hp, he.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := tetIdx_check _ (up_mem σ P) _ (dn_mem σ P) p hp
    refine ⟨cell_subset h (corner_site h hP h1 h2) _, isTet_cell σ _ h4, ?_⟩
    rw [Finset.mem_coe, cell_shift h1]
    exact Finset.mem_image.mpr ⟨0, h3, add_zero P⟩

theorem octs_at (h : Adj σ) (hP : P ∈ Site σ) : {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S} =
    (fun p : Z3 × Fin 3 => (cellAt σ (P + p.1) p.2 : Set Z3)) ''
      (octIdx (up σ P) (dn σ P) : Set (Z3 × Fin 3)) := by
  ext S
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, hp, he⟩ := oct_rooted h hP h1 h2 h3
    exact ⟨p, hp, he.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := octIdx_check _ (up_mem σ P) _ (dn_mem σ P) p hp
    refine ⟨cell_subset h (corner_site h hP h1 h2) _, ?_, ?_⟩
    · simp only [h4]; exact isOct_cell σ _
    · rw [Finset.mem_coe, cell_shift h1]
      exact Finset.mem_image.mpr ⟨0, h3, add_zero P⟩

theorem cell_at_inj (σ : ℤ → ZMod 3) (P : Z3) :
    Function.Injective fun p : Z3 × Fin 3 => (cellAt σ (P + p.1) p.2 : Set Z3) := fun p q h => by
  obtain ⟨h1, h2⟩ := cell_inj (Finset.coe_injective h)
  exact Prod.ext (add_left_cancel h1) h2

/-- Incidence counts in the finite list. -/
theorem idx_counts : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (tetIdx ε ε').card = 8 ∧ (octIdx ε ε').card = 6 ∧
    (∀ a ∈ Star ε ε', ((tetIdx ε ε').filter fun p => a ∈ shiftCell ε ε' p).card = 2 ∧
      ((octIdx ε ε').filter fun p => a ∈ shiftCell ε ε' p).card = 2) ∧
    ∀ o ∈ Far ε ε', ((octIdx ε ε').filter fun p => o ∈ shiftCell ε ε' p).card = 1 := by
  decide +kernel

/-- Each site lies in exactly eight tetrahedra and six octahedra. -/
theorem count_vertex (h : Adj σ) (hP : P ∈ Site σ) :
    {S | S ⊆ Site σ ∧ IsTet nz S ∧ P ∈ S}.ncard = 8 ∧
    {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S}.ncard = 6 := by
  obtain ⟨h1, h2, -⟩ := idx_counts _ (up_mem σ P) _ (dn_mem σ P)
  constructor
  · rw [tets_at h hP, ncard_image_of_injective _ (cell_at_inj σ P), ncard_coe_finset, h1]
  · rw [octs_at h hP, ncard_image_of_injective _ (cell_at_inj σ P), ncard_coe_finset, h2]

/-- The listed cells at a site that contain a second site. -/
theorem cells_through (I : Finset (Z3 × Fin 3)) (hI : ∀ p ∈ I, p.1.2.2 = 0 ∨ p.1.2.2 = -1)
    (A : Set (Set Z3)) (hA : A = (fun p : Z3 × Fin 3 => (cellAt σ (P + p.1) p.2 : Set Z3)) ''
      (I : Set (Z3 × Fin 3))) : {S | S ∈ A ∧ Q ∈ S}.ncard =
      (I.filter fun p => Q - P ∈ shiftCell (up σ P) (dn σ P) p).card := by
  have hQ : ∀ p ∈ I, Q ∈ cellAt σ (P + p.1) p.2 ↔ Q - P ∈ shiftCell (up σ P) (dn σ P) p := by
    intro p hp
    rw [cell_shift (hI p hp), Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [add_sub_cancel_left]
    · intro ha
      exact ⟨_, ha, add_sub_cancel _ _⟩
  rw [← ncard_coe_finset, ← ncard_image_of_injective _ (cell_at_inj σ P)]
  congr 1
  ext S
  constructor
  · rintro ⟨h1, h2⟩
    rw [hA] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, (hQ p hp).mp h2⟩), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact ⟨by rw [hA]; exact ⟨p, h1, rfl⟩, (hQ p h1).mpr h2⟩

theorem tets_through (h : Adj σ) (hP : P ∈ Site σ) :
    {S | S ⊆ Site σ ∧ IsTet nz S ∧ P ∈ S ∧ Q ∈ S}.ncard =
      ((tetIdx (up σ P) (dn σ P)).filter fun p =>
        Q - P ∈ shiftCell (up σ P) (dn σ P) p).card := by
  rw [← cells_through (σ := σ) (P := P) (Q := Q) _ (fun p hp =>
    (tetIdx_check _ (up_mem σ P) _ (dn_mem σ P) p hp).1) _ (tets_at h hP)]
  congr 1
  ext S
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem octs_through (h : Adj σ) (hP : P ∈ Site σ) :
    {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S ∧ Q ∈ S}.ncard =
      ((octIdx (up σ P) (dn σ P)).filter fun p =>
        Q - P ∈ shiftCell (up σ P) (dn σ P) p).card := by
  rw [← cells_through (σ := σ) (P := P) (Q := Q) _ (fun p hp =>
    (octIdx_check _ (up_mem σ P) _ (dn_mem σ P) p hp).1) _ (octs_at h hP)]
  congr 1
  ext S
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Each contact lies in exactly two tetrahedra and two octahedra. -/
theorem count_edge (h : Adj σ) (hP : P ∈ Site σ) (hQ : Q ∈ Site σ) (hn : nz P Q) :
    {S | S ⊆ Site σ ∧ IsTet nz S ∧ P ∈ S ∧ Q ∈ S}.ncard = 2 ∧
    {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S ∧ Q ∈ S}.ncard = 2 := by
  obtain ⟨-, -, h1, -⟩ := idx_counts _ (up_mem σ P) _ (dn_mem σ P)
  obtain ⟨h2, h3⟩ := h1 _ (mem_star_of_contact h hP hQ hn)
  exact ⟨(tets_through h hP).trans h2, (octs_through h hP).trans h3⟩

/-- In a regular octahedron only opposite vertices have distance `√2`. -/
theorem oct_opposite {v : Fin 3 × Bool → Z3} (hn : ∀ i j s t, i ≠ j → nz (v (i, s)) (v (j, t)))
    {a b : Fin 3 × Bool} (hab : fz (v a) (v b)) : a.1 = b.1 ∧ a.2 ≠ b.2 := by
  have h1 : a.1 = b.1 := by
    by_contra hne
    have h2 : N (v a - v b) = 9 := hn a.1 b.1 a.2 b.2 hne
    have h3 : N (v a - v b) = 18 := hab
    omega
  refine ⟨h1, fun h2 => ?_⟩
  have h3 : N (v a - v b) = 18 := hab
  rw [Prod.ext h1 h2, sub_self, N_eq_zero.mpr rfl] at h3
  omega

/-- Two sites at distance `√2` lie in exactly one octahedron. -/
theorem oct_of_second (h : Adj σ) (hP : P ∈ Site σ) (hQ : Q ∈ Site σ) (hn : fz P Q) :
    ∃! S : Set Z3, S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S ∧ Q ∈ S := by
  obtain ⟨-, -, -, h1⟩ := idx_counts _ (up_mem σ P) _ (dn_mem σ P)
  have h2 := (octs_through h hP).trans (h1 _ (mem_far_of_second h hP hQ hn))
  obtain ⟨S, hS⟩ := ncard_eq_one.mp h2
  refine ⟨S, ?_, fun T hT => ?_⟩
  · have : S ∈ {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S ∧ Q ∈ S} := by rw [hS]; rfl
    exact this
  · have : T ∈ {S | S ⊆ Site σ ∧ IsOct nz fz S ∧ P ∈ S ∧ Q ∈ S} := hT
    rwa [hS] at this

end Crystal.Geo
