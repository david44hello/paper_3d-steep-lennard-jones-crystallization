-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.SiteDistances

/-! The cells of a close-packed layer sequence at one site: eight tetrahedra and six octahedra.
Every triangle of contacts lies in exactly two cells, and the cells at a site are connected through
common triangles. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos N Site Bar eps up dn Hex Cap)

/-! ### Cells in integer coordinates -/

/-- A regular tetrahedron in integer coordinates. -/
def TetZ (K : Finset Z3) : Prop := K.card = 4 ∧ ∀ P ∈ K, ∀ Q ∈ K, P ≠ Q → N (P - Q) = 9

/-- A regular octahedron in integer coordinates; opposite vertices have the sum `s`. -/
def OctZ (s : Z3) (K : Finset Z3) : Prop := K.card = 6 ∧ ∀ P ∈ K, s - P ∈ K ∧
  N (P - (s - P)) = 18 ∧ ∀ Q ∈ K, Q ≠ P → Q ≠ s - P → N (P - Q) = 9

instance (K : Finset Z3) : Decidable (TetZ K) := by unfold TetZ; infer_instance
instance (s : Z3) (K : Finset Z3) : Decidable (OctZ s K) := by unfold OctZ; infer_instance

/-- The points of space with given integer coordinates. -/
def posCell (K : Finset Z3) : Finset E3 := K.map ⟨pos, pos_injective⟩

/-- A set of integer coordinates moved by `P`. -/
def shift (P : Z3) (K : Finset Z3) : Finset Z3 := K.map (addLeftEmbedding P)

theorem mem_posCell {K : Finset Z3} {P : Z3} : pos P ∈ posCell K ↔ P ∈ K :=
  Finset.mem_map' ⟨pos, pos_injective⟩

theorem exists_of_mem_posCell {K : Finset Z3} {x : E3} (h : x ∈ posCell K) :
    ∃ P ∈ K, pos P = x := Finset.mem_map.mp h

theorem mem_shift {K : Finset Z3} {P D : Z3} : P + D ∈ shift P K ↔ D ∈ K :=
  Finset.mem_map' (addLeftEmbedding P)

theorem exists_of_mem_shift {K : Finset Z3} {P Q : Z3} (h : Q ∈ shift P K) :
    ∃ D ∈ K, P + D = Q := Finset.mem_map.mp h

theorem posCell_injective : Function.Injective posCell := Finset.map_injective _

theorem shift_injective (P : Z3) : Function.Injective (shift P) := Finset.map_injective _

theorem shift_neg_shift (P : Z3) (K : Finset Z3) : shift P (shift (-P) K) = K := by
  ext Q
  constructor
  · intro h
    obtain ⟨D, hD, rfl⟩ := exists_of_mem_shift h
    obtain ⟨D', hD', rfl⟩ := exists_of_mem_shift hD
    rwa [add_neg_cancel_left]
  · intro h
    have h1 : -P + Q ∈ shift (-P) K := mem_shift.mpr h
    have h2 := (mem_shift (P := P)).mpr h1
    rwa [add_neg_cancel_left] at h2

theorem TetZ.shift {K : Finset Z3} (h : TetZ K) (P : Z3) : TetZ (shift P K) := by
  refine ⟨(Finset.card_map _).trans h.1, fun Q hQ R hR hne => ?_⟩
  obtain ⟨D, hD, rfl⟩ := exists_of_mem_shift hQ
  obtain ⟨D', hD', rfl⟩ := exists_of_mem_shift hR
  rw [add_sub_add_left_eq_sub]
  exact h.2 D hD D' hD' fun h1 => hne (by rw [h1])

theorem OctZ.shift {s : Z3} {K : Finset Z3} (h : OctZ s K) (P : Z3) :
    OctZ (P + P + s) (shift P K) := by
  refine ⟨(Finset.card_map _).trans h.1, fun Q hQ => ?_⟩
  obtain ⟨D, hD, rfl⟩ := exists_of_mem_shift hQ
  have h1 : P + P + s - (P + D) = P + (s - D) := by abel
  obtain ⟨h2, h3, h4⟩ := h.2 D hD
  rw [h1]
  refine ⟨mem_shift.mpr h2, by rwa [add_sub_add_left_eq_sub], fun R hR hn1 hn2 => ?_⟩
  obtain ⟨D', hD', rfl⟩ := exists_of_mem_shift hR
  rw [add_sub_add_left_eq_sub]
  exact h4 D' hD' (fun h5 => hn1 (by rw [h5])) fun h5 => hn2 (by rw [h5])

/-- Regular tetrahedra of sites in integer coordinates. -/
theorem isTet_posCell {K : Finset Z3} : IsTet (posCell K) ↔ TetZ K := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Finset.card_map _).symm.trans h1, fun P hP Q hQ hne => ?_⟩
    exact dist_pos_eq_one_iff.mp (h2 (mem_posCell.mpr hP) (mem_posCell.mpr hQ)
      fun h => hne (pos_injective h))
  · rintro ⟨h1, h2⟩
    refine ⟨(Finset.card_map _).trans h1, fun x hx y hy hne => ?_⟩
    obtain ⟨P, hP, rfl⟩ := exists_of_mem_posCell hx
    obtain ⟨Q, hQ, rfl⟩ := exists_of_mem_posCell hy
    exact dist_pos_eq_one_iff.mpr (h2 P hP Q hQ fun h => hne (by rw [h]))

/-- The distance to the centre is half the distance to the opposite point. -/
theorem dist_center_sq (x c : E3) : 4 * dist x c ^ 2 = dist x ((2 : ℝ) • c - x) ^ 2 := by
  have h : x - ((2 : ℝ) • c - x) = (2 : ℝ) • (x - c) := by module
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, mul_pow]
  norm_num

/-- Regular octahedra of sites in integer coordinates. -/
theorem isOct_posCell {K : Finset Z3} : (∃ c, IsOctAt c (posCell K)) ↔ ∃ s, OctZ s K := by
  have hhalf : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  constructor
  · rintro ⟨c, h1, h2⟩
    obtain ⟨x, hx⟩ : (posCell K).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P, hP, rfl⟩ := exists_of_mem_posCell hx
    obtain ⟨P', hP', hPP⟩ := exists_of_mem_posCell (h2 _ hx).2.1
    have hc : (2 : ℝ) • c = pos (P + P') := by rw [pos_add, hPP]; abel
    refine ⟨P + P', (Finset.card_map _).symm.trans h1, fun Q hQ => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h2 _ (mem_posCell.mpr hQ)
    have h6 := dist_center_sq (pos Q) c
    rw [hc, ← pos_sub] at h4 h5 h6
    refine ⟨mem_posCell.mp h4, ?_, fun R hR hn1 hn2 => ?_⟩
    · rw [h3, hhalf, dist_pos_sq] at h6
      have h7 : (N (Q - (P + P' - Q)) : ℝ) = 18 := by linarith
      exact_mod_cast h7
    · exact dist_pos_eq_one_iff.mp (h5 _ (mem_posCell.mpr hR) (fun h => hn1 (pos_injective h))
        fun h => hn2 (pos_injective h))
  · rintro ⟨s, h1, h2⟩
    refine ⟨(1 / 2 : ℝ) • pos s, (Finset.card_map _).trans h1, fun x hx => ?_⟩
    obtain ⟨P, hP, rfl⟩ := exists_of_mem_posCell hx
    obtain ⟨h3, h4, h5⟩ := h2 P hP
    have hc : (2 : ℝ) • ((1 / 2 : ℝ) • pos s) - pos P = pos (s - P) := by
      rw [pos_sub]; module
    have h6 := dist_center_sq (pos P) ((1 / 2 : ℝ) • pos s)
    rw [hc, dist_pos_sq, h4] at h6
    rw [hc]
    refine ⟨?_, mem_posCell.mpr h3, fun y hy hn1 hn2 => ?_⟩
    · refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [hhalf]
      push_cast at h6
      linarith
    · obtain ⟨Q, hQ, rfl⟩ := exists_of_mem_posCell hy
      exact dist_pos_eq_one_iff.mpr (h5 Q hQ (fun h => hn1 (by rw [h])) fun h => hn2 (by rw [h]))

/-- A finite set of sites has integer coordinates. -/
theorem exists_posCell {σ : ℤ → ZMod 3} {C : Finset E3} (hC : (C : Set E3) ⊆ Bar σ) :
    ∃ K : Finset Z3, posCell K = C ∧ (K : Set Z3) ⊆ Site σ := by
  have hmem : ∀ P, P ∈ C.preimage pos pos_injective.injOn ↔ pos P ∈ C := fun P =>
    Finset.mem_preimage
  refine ⟨C.preimage pos pos_injective.injOn, ?_, fun P hP => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨P, hP, rfl⟩ := exists_of_mem_posCell hx
      exact (hmem P).mp hP
    · intro hx
      obtain ⟨P, -, rfl⟩ := hC hx
      exact mem_posCell.mpr ((hmem P).mpr hx)
  · obtain ⟨Q, hQ, h⟩ := hC ((hmem P).mp hP)
    rwa [← pos_injective h]

/-! ### The fourteen cells at the origin -/

/-- The seven cells at the origin in the slab between its layer and the layer at height `k`.
Positions 0, 2, 4 are octahedra, positions 1, 3, 5, 6 are tetrahedra. -/
def capCell (ε k : ℤ) : Fin 7 → Finset Z3 :=
  ![{0, (-3 * ε, 0, 0), (0, -3 * ε, 0), (-2 * ε, -2 * ε, k), (ε, -2 * ε, k), (-2 * ε, ε, k)},
    {0, (0, -3 * ε, 0), (3 * ε, -3 * ε, 0), (ε, -2 * ε, k)},
    {0, (3 * ε, 0, 0), (3 * ε, -3 * ε, 0), (ε, -2 * ε, k), (4 * ε, -2 * ε, k), (ε, ε, k)},
    {0, (3 * ε, 0, 0), (0, 3 * ε, 0), (ε, ε, k)},
    {0, (0, 3 * ε, 0), (-3 * ε, 3 * ε, 0), (-2 * ε, ε, k), (ε, ε, k), (-2 * ε, 4 * ε, k)},
    {0, (-3 * ε, 0, 0), (-3 * ε, 3 * ε, 0), (-2 * ε, ε, k)},
    {0, (ε, ε, k), (-2 * ε, ε, k), (ε, -2 * ε, k)}]

/-- The fourteen cells at the origin, seven above and seven below its layer. -/
def starCell (ε ε' : ℤ) : Bool × Fin 7 → Finset Z3
  | (true, i) => capCell ε 1 i
  | (false, i) => capCell ε' (-1) i

/-- The positions of the tetrahedra in the list. -/
def isTetIndex (i : Bool × Fin 7) : Bool := i.2 == 1 || i.2 == 3 || i.2 == 5 || i.2 == 6

section Finite
variable {ε ε' : ℤ}

/-- The listed sets are cells that contain the origin and consist of steps. -/
theorem starCell_spec (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ i, 0 ∈ starCell ε ε' i ∧ (∀ D ∈ starCell ε ε' i, IsStep ε ε' D) ∧
      if isTetIndex i then TetZ (starCell ε ε' i)
        else ∃ s ∈ starCell ε ε' i, OctZ s (starCell ε ε' i) := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- The listed sets are different. -/
theorem starCell_injective (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    Function.Injective (starCell ε ε') := by
  have h : ∀ i j, starCell ε ε' i = starCell ε ε' j → i = j := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel
  exact fun i j => h i j

/-- Three mutually touching contacts form a listed tetrahedron with the origin. -/
theorem tet_listed (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ a ∈ Crystal.Geo.Star ε ε', ∀ b ∈ Crystal.Geo.Star ε ε', N (a - b) = 9 →
      ∀ c ∈ Crystal.Geo.Star ε ε', N (a - c) = 9 → N (b - c) = 9 →
        ∃ i, {0, a, b, c} = starCell ε ε' i := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- Two opposite contacts and the origin determine a listed octahedron. -/
theorem oct_listed (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ a ∈ Crystal.Geo.Star ε ε', ∀ b ∈ Crystal.Geo.Star ε ε', N (a - b) = 18 →
      ∃ i, insert 0 (insert (a + b) ((Crystal.Geo.Star ε ε').filter fun D =>
        a + b - D ∈ Crystal.Geo.Star ε ε')) = starCell ε ε' i := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- Two touching contacts lie together in exactly two listed cells. -/
theorem face_listed (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ a ∈ Crystal.Geo.Star ε ε', ∀ b ∈ Crystal.Geo.Star ε ε', N (a - b) = 9 →
      (Finset.univ.filter fun i => a ∈ starCell ε ε' i ∧ b ∈ starCell ε ε' i).card = 2 := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- Two finite sets share a triangle with the origin. -/
def ShareZ (K L : Finset Z3) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, a ∈ L ∧ b ∈ L ∧ N a = 9 ∧ N b = 9 ∧ N (a - b) = 9

instance (K L : Finset Z3) : Decidable (ShareZ K L) := by unfold ShareZ; infer_instance

/-- Within a slab every listed cell except the first shares a triangle with an earlier one. -/
theorem cap_chain (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∀ s : Bool, ∀ i : Fin 7, i ≠ 0 →
      ∃ j < i, ShareZ (starCell ε ε' (s, j)) (starCell ε ε' (s, i)) := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

/-- The two slabs are joined by a common horizontal triangle. -/
theorem slab_link (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∃ j, ShareZ (starCell ε ε' (true, j)) (starCell ε ε' (false, 0)) := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> decide +kernel

theorem ShareZ.symm {K L : Finset Z3} (h : ShareZ K L) : ShareZ L K := by
  obtain ⟨a, ha, b, hb, ha', hb', h⟩ := h
  exact ⟨a, ha', b, hb', ha, hb, h⟩

/-- The fourteen cells at the origin are connected through common triangles. -/
theorem starCell_connected (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (i j : Bool × Fin 7) :
    Relation.ReflTransGen (fun a b => ShareZ (starCell ε ε' a) (starCell ε ε' b)) i j := by
  set R := fun a b => ShareZ (starCell ε ε' a) (starCell ε ε' b)
  have hsymm : Std.Symm R := ⟨fun _ _ h => ShareZ.symm h⟩
  have hsymm' : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := fun h =>
    Std.Symm.symm _ _ h
  have h1 : ∀ s : Bool, ∀ i : Fin 7, Relation.ReflTransGen R (s, 0) (s, i) := by
    intro s i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i = 0
      · rw [hi]
      · obtain ⟨j, hj, h⟩ := cap_chain hε hε' s i hi
        exact (ih j hj).tail h
  have h2 : ∀ i, Relation.ReflTransGen R (true, 0) i := by
    rintro ⟨s, i⟩
    cases s
    · obtain ⟨j, h⟩ := slab_link hε hε'
      exact ((h1 true j).tail h).trans (h1 false i)
    · exact h1 true i
  exact (hsymm' (h2 i)).trans (h2 j)

end Finite

/-! ### The cells at a site -/

/-- The fourteen cells at the site with coordinates `P`. -/
def siteCell (σ : ℤ → ZMod 3) (P : Z3) (i : Bool × Fin 7) : Finset E3 :=
  posCell (shift P (starCell (up σ P) (dn σ P) i))

theorem siteCell_injective (σ : ℤ → ZMod 3) (P : Z3) : Function.Injective (siteCell σ P) :=
  posCell_injective.comp ((shift_injective P).comp
    (starCell_injective (up_cases σ P) (dn_cases σ P)))

theorem mem_siteCell {σ : ℤ → ZMod 3} {P D : Z3} {i : Bool × Fin 7} :
    pos (P + D) ∈ siteCell σ P i ↔ D ∈ starCell (up σ P) (dn σ P) i :=
  mem_posCell.trans mem_shift

theorem self_mem_siteCell (σ : ℤ → ZMod 3) (P : Z3) (i : Bool × Fin 7) :
    pos P ∈ siteCell σ P i := by
  have h := (starCell_spec (up_cases σ P) (dn_cases σ P) i).1
  have h1 := (mem_siteCell (σ := σ) (P := P)).mpr h
  rwa [add_zero] at h1

theorem siteCell_isTet {σ : ℤ → ZMod 3} {P : Z3} {i : Bool × Fin 7} (hi : isTetIndex i = true) :
    IsTet (siteCell σ P i) := by
  have h := (starCell_spec (up_cases σ P) (dn_cases σ P) i).2.2
  rw [ite_eq_left hi] at h
  exact isTet_posCell.mpr (h.shift P)

theorem siteCell_isOct {σ : ℤ → ZMod 3} {P : Z3} {i : Bool × Fin 7} (hi : isTetIndex i ≠ true) :
    ∃ c, IsOctAt c (siteCell σ P i) := by
  have h := (starCell_spec (up_cases σ P) (dn_cases σ P) i).2.2
  rw [ite_eq_right hi] at h
  obtain ⟨s, -, h⟩ := h
  exact isOct_posCell.mpr ⟨_, h.shift P⟩

variable {σ : ℤ → ZMod 3}

theorem siteCell_mem_cells (hσ : ∀ i, σ i ≠ σ (i + 1)) {P : Z3} (hP : P ∈ Site σ)
    (i : Bool × Fin 7) : siteCell σ P i ∈ cells (Bar σ) := by
  constructor
  · intro x hx
    obtain ⟨Q, hQ, rfl⟩ := exists_of_mem_posCell hx
    obtain ⟨D, hD, rfl⟩ := exists_of_mem_shift hQ
    exact ⟨_, site_add hσ hP ((starCell_spec (up_cases σ P) (dn_cases σ P) i).2.1 D hD), rfl⟩
  · by_cases hi : isTetIndex i = true
    · exact Or.inl (siteCell_isTet hi)
    · exact Or.inr (siteCell_isOct hi)

/-- Every tetrahedron at the origin whose other vertices are contacts is listed. -/
theorem TetZ.listed {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {K : Finset Z3}
    (hK : TetZ K) (h0 : 0 ∈ K) (hs : ∀ D ∈ K, N D = 9 → D ∈ Crystal.Geo.Star ε ε') :
    ∃ i, K = starCell ε ε' i := by
  have h1 : (K.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0, hK.1]
  obtain ⟨a, b, c, hab, hac, hbc, h2⟩ := Finset.card_eq_three.mp h1
  have h3 : ∀ D ∈ ({a, b, c} : Finset Z3), D ≠ 0 ∧ D ∈ K := fun D hD => by
    rw [← h2] at hD; exact Finset.mem_erase.mp hD
  have ha := h3 a (by simp)
  have hb := h3 b (by simp)
  have hc := h3 c (by simp)
  have h4 : ∀ D ∈ K, D ≠ 0 → D ∈ Crystal.Geo.Star ε ε' := fun D hD hne => by
    refine hs D hD ?_
    have := hK.2 D hD 0 h0 hne
    rwa [sub_zero] at this
  obtain ⟨i, hi⟩ := tet_listed hε hε' a (h4 a ha.2 ha.1) b (h4 b hb.2 hb.1)
    (hK.2 a ha.2 b hb.2 hab) c (h4 c hc.2 hc.1) (hK.2 a ha.2 c hc.2 hac) (hK.2 b hb.2 c hc.2 hbc)
  exact ⟨i, by rw [← hi, ← h2, Finset.insert_erase h0]⟩

/-- Every octahedron at the origin whose edges at the origin lead to contacts is listed. -/
theorem OctZ.listed {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {s : Z3}
    {K : Finset Z3} (hK : OctZ s K) (h0 : 0 ∈ K)
    (hs : ∀ D ∈ K, N D = 9 → D ∈ Crystal.Geo.Star ε ε') : ∃ i, K = starCell ε ε' i := by
  have hs0 : s ∈ K := by
    have h := (hK.2 0 h0).1
    rwa [sub_zero] at h
  have h4 : ∀ D ∈ K, D ≠ 0 → D ≠ s → D ∈ Crystal.Geo.Star ε ε' := fun D hD hn1 hn2 => by
    refine hs D hD ?_
    have h := (hK.2 0 h0).2.2 D hD hn1 (by rwa [sub_zero])
    rwa [N_sub_comm, sub_zero] at h
  obtain ⟨a, ha⟩ : ((K.erase 0).erase s).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 := Finset.pred_card_le_card_erase (s := K) (a := 0)
    have h2 := Finset.pred_card_le_card_erase (s := K.erase 0) (a := s)
    have h3 := hK.1
    omega
  obtain ⟨ha1, ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨ha0, ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hb, hab, -⟩ := hK.2 a ha
  have hopp : ∀ D ∈ K, D ≠ 0 → D ≠ s → s - D ∈ Crystal.Geo.Star ε ε' := fun D hD hn1 hn2 =>
    h4 _ (hK.2 D hD).1 (fun h => hn2 (sub_eq_zero.mp h).symm)
      fun h => hn1 (sub_eq_self.mp h)
  obtain ⟨i, hi⟩ := oct_listed hε hε' a (h4 a ha ha0 ha1) (s - a) (hopp a ha ha0 ha1) hab
  rw [add_sub_cancel] at hi
  refine ⟨i, ?_⟩
  have hcard : (starCell ε ε' i).card ≤ K.card := by
    have h := (starCell_spec hε hε' i).2.2
    rw [hK.1]
    split_ifs at h
    · rw [h.1]; norm_num
    · obtain ⟨t, -, h⟩ := h; rw [h.1]
  refine Finset.eq_of_subset_of_card_le (fun D hD => ?_) hcard
  rw [← hi]
  by_cases h1 : D = 0
  · rw [h1]; exact Finset.mem_insert_self _ _
  by_cases h2 : D = s
  · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨h4 D hD h1 h2, hopp D hD h1 h2⟩))

/-- The cells at a site are exactly the fourteen listed ones. -/
theorem mem_cells_iff (hσ : ∀ i, σ i ≠ σ (i + 1)) {P : Z3} (hP : P ∈ Site σ) {C : Finset E3} :
    C ∈ cells (Bar σ) ∧ pos P ∈ C ↔ ∃ i, siteCell σ P i = C := by
  constructor
  · rintro ⟨⟨hsub, hC⟩, hPC⟩
    obtain ⟨K, rfl, hK⟩ := exists_posCell hsub
    rw [mem_posCell] at hPC
    have h0 : 0 ∈ shift (-P) K := by
      have h := (mem_shift (P := -P)).mpr hPC
      rwa [neg_add_cancel] at h
    have hst : ∀ D ∈ shift (-P) K, N D = 9 → D ∈ Crystal.Geo.Star (up σ P) (dn σ P) := by
      intro D hD hN
      obtain ⟨Q, hQ, rfl⟩ := exists_of_mem_shift hD
      exact (contact_iff_star hσ hP).mp ⟨by rw [add_neg_cancel_left]; exact hK hQ, hN⟩
    have hlist : ∃ i, shift (-P) K = starCell (up σ P) (dn σ P) i := by
      rcases hC with hC | hC
      · exact ((isTet_posCell.mp hC).shift (-P)).listed (up_cases σ P) (dn_cases σ P) h0 hst
      · obtain ⟨s, hs⟩ := isOct_posCell.mp hC
        exact (hs.shift (-P)).listed (up_cases σ P) (dn_cases σ P) h0 hst
    obtain ⟨i, hi⟩ := hlist
    exact ⟨i, by rw [siteCell, ← hi, shift_neg_shift]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨siteCell_mem_cells hσ hP i, self_mem_siteCell σ P i⟩

/-- A regular tetrahedron is not an octahedron. -/
theorem IsTet.not_isOctAt {C : Finset E3} (h : IsTet C) (c : E3) : ¬IsOctAt c C := fun h' => by
  have h1 := h.1
  have h2 := h'.1
  omega

/-- There are fourteen cells at every site. -/
theorem ncard_cells_at (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    {C ∈ cells (Bar σ) | x ∈ C}.ncard = 14 := by
  obtain ⟨P, hP, rfl⟩ := hx
  have h : {C ∈ cells (Bar σ) | pos P ∈ C} = siteCell σ P '' univ := by
    ext C
    simp only [mem_ofPred_eq, mem_cells_iff hσ hP, image_univ, mem_range]
  rw [h, ncard_image_of_injective _ (siteCell_injective σ P), ncard_univ, Nat.card_eq_fintype_card]
  rfl

/-- There are eight tetrahedra at every site. -/
theorem ncard_tets_at (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    {C ∈ cells (Bar σ) | x ∈ C ∧ IsTet C}.ncard = 8 := by
  obtain ⟨P, hP, rfl⟩ := hx
  have h : {C ∈ cells (Bar σ) | pos P ∈ C ∧ IsTet C}
      = siteCell σ P '' (Finset.univ.filter fun i => isTetIndex i = true : Finset _) := by
    ext C
    simp only [mem_ofPred_eq, ← and_assoc, mem_cells_iff hσ hP, mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hT⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hi
      obtain ⟨c, hc⟩ := siteCell_isOct hi
      exact hT.not_isOctAt c hc
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, siteCell_isTet hi⟩
  rw [h, ncard_image_of_injective _ (siteCell_injective σ P), ncard_coe_finset]
  decide +kernel

/-- There are six octahedra at every site. -/
theorem ncard_octs_at (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) :
    {C ∈ cells (Bar σ) | x ∈ C ∧ ∃ c, IsOctAt c C}.ncard = 6 := by
  obtain ⟨P, hP, rfl⟩ := hx
  have h : {C ∈ cells (Bar σ) | pos P ∈ C ∧ ∃ c, IsOctAt c C}
      = siteCell σ P '' (Finset.univ.filter fun i => isTetIndex i ≠ true : Finset _) := by
    ext C
    simp only [mem_ofPred_eq, ← and_assoc, mem_cells_iff hσ hP, mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, c, hc⟩
      exact ⟨i, fun hi => (siteCell_isTet hi).not_isOctAt c hc, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, siteCell_isOct hi⟩
  rw [h, ncard_image_of_injective _ (siteCell_injective σ P), ncard_coe_finset]
  decide +kernel

/-! ### Triangles of contacts -/

/-- Three sites at mutual distances one lie together in exactly two cells. -/
theorem ncard_cells_of_face (hσ : ∀ i, σ i ≠ σ (i + 1)) {f : Finset E3}
    (hf : (f : Set E3) ⊆ Bar σ) (h3 : f.card = 3) (h1 : (f : Set E3).Pairwise (dist · · = 1)) :
    {C ∈ cells (Bar σ) | f ⊆ C}.ncard = 2 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  have hx : x ∈ ({x, y, z} : Finset E3) := by simp
  have hy : y ∈ ({x, y, z} : Finset E3) := by simp
  have hz : z ∈ ({x, y, z} : Finset E3) := by simp
  have dxy : dist x y = 1 := h1 hx hy hxy
  have dxz : dist x z = 1 := h1 hx hz hxz
  have dyz : dist y z = 1 := h1 hy hz hyz
  obtain ⟨P, hP, rfl⟩ := hf hx
  obtain ⟨Q, hQ, rfl⟩ := hf hy
  obtain ⟨R, hR, rfl⟩ := hf hz
  obtain ⟨a, rfl⟩ : ∃ a, Q = P + a := ⟨Q - P, (add_sub_cancel P Q).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, R = P + b := ⟨R - P, (add_sub_cancel P R).symm⟩
  rw [dist_pos_eq_one_iff, N_sub_comm, add_sub_cancel_left] at dxy dxz
  rw [dist_pos_eq_one_iff, add_sub_add_left_eq_sub] at dyz
  have ha := (contact_iff_star hσ hP).mp ⟨hQ, dxy⟩
  have hb := (contact_iff_star hσ hP).mp ⟨hR, dxz⟩
  have h : {C ∈ cells (Bar σ) | ({pos P, pos (P + a), pos (P + b)} : Finset E3) ⊆ C}
      = siteCell σ P '' (Finset.univ.filter fun i => a ∈ starCell (up σ P) (dn σ P) i ∧
        b ∈ starCell (up σ P) (dn σ P) i : Finset _) := by
    ext C
    simp only [mem_ofPred_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_image,
      Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hC, hPC, haC, hbC⟩
      obtain ⟨i, rfl⟩ := (mem_cells_iff hσ hP).mp ⟨hC, hPC⟩
      exact ⟨i, ⟨mem_siteCell.mp haC, mem_siteCell.mp hbC⟩, rfl⟩
    · rintro ⟨i, ⟨hai, hbi⟩, rfl⟩
      exact ⟨siteCell_mem_cells hσ hP i, self_mem_siteCell σ P i, mem_siteCell.mpr hai,
        mem_siteCell.mpr hbi⟩
  rw [h, ncard_image_of_injective _ (siteCell_injective σ P), ncard_coe_finset]
  exact face_listed (up_cases σ P) (dn_cases σ P) a ha b hb dyz

/-- Three sites at mutual distances one lie in two different cells. -/
theorem face_pairs (hσ : ∀ i, σ i ≠ σ (i + 1)) {f : Finset E3} (hf : (f : Set E3) ⊆ Bar σ)
    (h3 : f.card = 3) (h1 : (f : Set E3).Pairwise (dist · · = 1)) :
    ∃ C ∈ cells (Bar σ), ∃ C' ∈ cells (Bar σ), C ≠ C' ∧ f ⊆ C ∧ f ⊆ C' := by
  obtain ⟨C, C', hne, h⟩ := ncard_eq_two.mp (ncard_cells_of_face hσ hf h3 h1)
  have hC : C ∈ {C ∈ cells (Bar σ) | f ⊆ C} := h ▸ mem_insert C {C'}
  have hC' : C' ∈ {C ∈ cells (Bar σ) | f ⊆ C} := h ▸ mem_insert_of_mem C (mem_singleton C')
  exact ⟨C, hC.1, C', hC'.1, hne, hC.2, hC'.2⟩

/-- Every triangle of a cell lies in a second cell. -/
theorem exists_other_cell (hσ : ∀ i, σ i ≠ σ (i + 1)) {C f : Finset E3} (hC : C ∈ cells (Bar σ))
    (hfC : f ⊆ C) (h3 : f.card = 3) (h1 : (f : Set E3).Pairwise (dist · · = 1)) :
    ∃ C' ∈ cells (Bar σ), C' ≠ C ∧ f ⊆ C' := by
  obtain ⟨A, hA, A', hA', hne, hf, hf'⟩ :=
    face_pairs hσ ((Finset.coe_subset.mpr hfC).trans hC.1) h3 h1
  by_cases h : A = C
  · exact ⟨A', hA', fun h' => hne (h.trans h'.symm), hf'⟩
  · exact ⟨A, hA, h, hf⟩

/-- Two cells share the site `x` and two further vertices that touch `x` and each other. -/
def ShareFace (x : E3) (C C' : Finset E3) : Prop :=
  ∃ y z, ({x, y, z} : Set E3) ⊆ (C : Set E3) ∩ C' ∧ dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1

/-- The cells at a site are connected: any two are joined by a chain of cells at this site in
which neighbours share a triangle with this site as a vertex. -/
theorem star_connected (hσ : ∀ i, σ i ≠ σ (i + 1)) {x : E3} (hx : x ∈ Bar σ) {C C' : Finset E3}
    (hC : C ∈ cells (Bar σ)) (hxC : x ∈ C) (hC' : C' ∈ cells (Bar σ)) (hxC' : x ∈ C') :
    Relation.ReflTransGen (fun A A' => (A' ∈ cells (Bar σ) ∧ x ∈ A') ∧ ShareFace x A A') C C' := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := (mem_cells_iff hσ hP).mp ⟨hC, hxC⟩
  obtain ⟨j, rfl⟩ := (mem_cells_iff hσ hP).mp ⟨hC', hxC'⟩
  refine (starCell_connected (up_cases σ P) (dn_cases σ P) i j).lift (siteCell σ P) ?_
  rintro k l ⟨a, ha, b, hb, ha', hb', hNa, hNb, hNab⟩
  refine ⟨⟨siteCell_mem_cells hσ hP l, self_mem_siteCell σ P l⟩, pos (P + a), pos (P + b), ?_, ?_,
    ?_, ?_⟩
  · rintro y (rfl | rfl | rfl)
    · exact ⟨self_mem_siteCell σ P k, self_mem_siteCell σ P l⟩
    · exact ⟨mem_siteCell.mpr ha, mem_siteCell.mpr ha'⟩
    · exact ⟨mem_siteCell.mpr hb, mem_siteCell.mpr hb'⟩
  · rw [dist_pos_eq_one_iff, N_sub_comm, add_sub_cancel_left, hNa]
  · rw [dist_pos_eq_one_iff, N_sub_comm, add_sub_cancel_left, hNb]
  · rw [dist_pos_eq_one_iff, add_sub_add_left_eq_sub, hNab]

end Crystal.Cells
