-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.ChartTransfer
public import Crystal.Regular.SiteTail
public import Crystal.Tail.Defs
public import Crystal.Geo.MassTransport

/-! Exchange of sums over the sites, the contacts and the cells of a periodic separated set. -/

@[expose] public section
noncomputable section
open Real Set Metric
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-! ### Finite counts -/

/-- A separated set has a bounded number of sites in every ball of given radius. -/
theorem near_count (ρ : ℝ) : ∃ K : ℕ, ∀ Z : Set E3, (Z.Pairwise fun x y => 0.99 ≤ dist x y) →
    ∀ x, (Z ∩ closedBall x ρ).Finite ∧ (Z ∩ closedBall x ρ).ncard ≤ K := by
  let m : ℤ := ⌈2*ρ⌉ + 1
  let Q : Set (Fin 3 → ℤ) := Set.Icc (fun _ => -m) (fun _ => m)
  have hQ : Q.Finite := Set.finite_Icc _ _
  refine ⟨Q.ncard, fun Z hZ x => ?_⟩
  have h1 : MapsTo (grid x) (Z ∩ closedBall x ρ) Q := by
    rintro y ⟨-, hy⟩
    rw [mem_closedBall] at hy
    have h2 : ∀ i, |y i - x i| ≤ ρ := fun i => by
      have h3 := EuclideanSpace.norm_eq (y - x)
      have h4 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
      rw [dist_eq_norm] at hy
      rw [← Real.norm_eq_abs]
      exact h4.trans hy
    have h5 : ∀ i, -m ≤ grid x y i ∧ grid x y i ≤ m := fun i => by
      have h6 := abs_le.1 (h2 i)
      have h7 := Int.le_ceil (2*ρ)
      have h8 := Int.floor_le (2*(y i - x i))
      have h9 := Int.lt_floor_add_one (2*(y i - x i))
      unfold grid
      constructor
      · have : (-m : ℝ) ≤ (⌊2*(y i - x i)⌋ : ℝ) := by
          simp only [m]; push_cast; linarith
        exact_mod_cast this
      · have : (⌊2*(y i - x i)⌋ : ℝ) ≤ (m : ℝ) := by
          simp only [m]; push_cast; linarith
        exact_mod_cast this
    exact ⟨fun i => (h5 i).1, fun i => (h5 i).2⟩
  have h2 : InjOn (grid x) (Z ∩ closedBall x ρ) := (grid_injOn hZ x).mono inter_subset_left
  exact ⟨Set.Finite.of_injOn h1 h2 hQ, ncard_le_ncard_of_injOn _ h1 h2 hQ⟩

/-- A tetrahedron or an octahedron. -/
def Cell (Z : Set E3) (S : Finset E3) : Prop := isTet Z S ∨ isOct Z S

variable {Z G : Set E3} {Λ : AddSubgroup E3} {D : Finset E3}

theorem Cell.card {S : Finset E3} (h : Cell Z S) : S.card = 4 ∨ S.card = 6 := h.imp (·.1) (·.1)

theorem Cell.card_le {S : Finset E3} (h : Cell Z S) : S.card ≤ 6 := by
  rcases h.card with h | h <;> omega

theorem Cell.dist_le {S : Finset E3} (h : Cell Z S) {x y : E3} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 2.2 := by
  rcases h with h | h
  · by_cases h1 : x = y
    · rw [h1, dist_self]; norm_num
    · linarith [(h.2 x hx y hy h1).2.2.2]
  · exact isOct_dist h hy hx

theorem Cell.sub {S : Finset E3} (h : Cell Z S) {x : E3} (hx : x ∈ S) : x ∈ Z := by
  rcases h with h | h
  · obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [h.1]; norm_num) x
    exact (h.2 x hx y hy hne.symm).1
  · exact h.2.1 hx

theorem ball_finite (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (ρ : ℝ) :
    (Z ∩ closedBall x ρ).Finite := by
  obtain ⟨K, hK⟩ := near_count ρ
  exact (hK Z hZ x).1

theorem cells_sub (Z : Set E3) (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    {S | Cell Z S ∧ x ∈ S} ⊆ ((ball_finite hZ x 2.2).toFinset.powerset : Set (Finset E3)) := by
  rintro S ⟨h, hx⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro y hy
  rw [Set.Finite.mem_toFinset]
  exact ⟨h.sub hy, mem_closedBall.2 (h.dist_le hy hx)⟩

theorem cells_finite (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    {S | Cell Z S ∧ x ∈ S}.Finite := (Finset.finite_toSet _).subset (cells_sub Z hZ x)

/-- The cells at a site. -/
def cellsAt (Z : Set E3) (x : E3) : Finset (Finset E3) :=
  if h : {S | Cell Z S ∧ x ∈ S}.Finite then h.toFinset else ∅
/-- The contacts of a site. -/
def contactsAt (Z : Set E3) (x : E3) : Finset E3 :=
  if h : {y | Ct Z x y}.Finite then h.toFinset else ∅

theorem mem_cellsAt (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {x : E3} {S : Finset E3} :
    S ∈ cellsAt Z x ↔ Cell Z S ∧ x ∈ S := by
  unfold cellsAt
  rw [dite_eq_left (cells_finite hZ x), Set.Finite.mem_toFinset]
  rfl

theorem mem_contactsAt (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {x y : E3} :
    y ∈ contactsAt Z x ↔ Ct Z x y := by
  unfold contactsAt
  rw [dite_eq_left (contact_count hZ x).1, Set.Finite.mem_toFinset]
  rfl

/-- The number of cells at a site is bounded. -/
theorem cells_count : ∃ K : ℕ, ∀ Z : Set E3, (Z.Pairwise fun x y => 0.99 ≤ dist x y) →
    ∀ x, (cellsAt Z x).card ≤ K := by
  obtain ⟨K, hK⟩ := near_count 2.2
  refine ⟨2^K, fun Z hZ x => ?_⟩
  have h1 : cellsAt Z x ⊆ (ball_finite hZ x 2.2).toFinset.powerset := fun S hS =>
    Finset.mem_coe.1 (cells_sub Z hZ x ((mem_cellsAt hZ).1 hS))
  refine (Finset.card_le_card h1).trans ?_
  rw [Finset.card_powerset]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  rw [← Set.ncard_eq_toFinset_card _ (ball_finite hZ x 2.2)]
  exact (hK Z hZ x).2

theorem contacts_card (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    (contactsAt Z x).card = {y | Ct Z x y}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  exact mem_contactsAt hZ

theorem finsum_contacts (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (f : E3 → ℝ) :
    ∑ᶠ y ∈ {y | Ct Z x y}, f y = ∑ y ∈ contactsAt Z x, f y :=
  finsum_mem_eq_sum_of_inter_support_eq f (by
    congr 1; ext y; exact (mem_contactsAt hZ).symm)

theorem finsum_cells (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) (f : Finset E3 → ℝ) :
    ∑ᶠ S ∈ {S | (isTet Z S ∨ isOct Z S) ∧ x ∈ S}, f S = ∑ S ∈ cellsAt Z x, f S :=
  finsum_mem_eq_sum_of_inter_support_eq f (by
    congr 1; ext S; exact (mem_cellsAt hZ).symm)

/-! ### Translations -/

/-- The translate of a finite set. -/
def sh (l : E3) (S : Finset E3) : Finset E3 := S.map (Equiv.addLeft l).toEmbedding

theorem mem_sh {l x : E3} {S : Finset E3} : l + x ∈ sh l S ↔ x ∈ S := by
  unfold sh
  rw [Finset.mem_map_equiv]
  simp

theorem card_sh (l : E3) (S : Finset E3) : (sh l S).card = S.card := Finset.card_map _

theorem sum_sh (l : E3) (S : Finset E3) (f : E3 → ℝ) : ∑ x ∈ sh l S, f x = ∑ x ∈ S, f (l + x) := by
  unfold sh; rw [Finset.sum_map]; rfl

theorem forall_sh {l : E3} {S : Finset E3} {p : E3 → Prop} :
    (∀ y ∈ sh l S, p y) ↔ ∀ y ∈ S, p (l + y) := by
  unfold sh; exact Finset.forall_mem_map

/-- Translations in `Λ` preserve the sites. -/
structure Inv (Λ : AddSubgroup E3) (Z : Set E3) : Prop where
  mem : ∀ l ∈ Λ, ∀ x, l + x ∈ Z ↔ x ∈ Z

theorem Inv.of (h : ∀ l ∈ Λ, ∀ x ∈ Z, l + x ∈ Z) : Inv Λ Z :=
  ⟨fun l hl x => ⟨fun hx => by simpa using h (-l) (neg_mem hl) _ hx, h l hl x⟩⟩

theorem Inv.ct (h : Inv Λ Z) {l : E3} (hl : l ∈ Λ) (x y : E3) :
    Ct Z (l + x) (l + y) ↔ Ct Z x y := by
  unfold Ct
  rw [h.mem l hl, h.mem l hl, dist_add_left, ne_eq, add_right_inj]

theorem Inv.cell (h : Inv Λ Z) {l : E3} (hl : l ∈ Λ) (S : Finset E3) :
    Cell Z (sh l S) ↔ Cell Z S := by
  unfold Cell isTet isOct
  rw [card_sh]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr ?_ ?_)
  · simp only [forall_sh, h.ct hl, ne_eq, add_right_inj]
  · have e : ∀ T : Finset E3, (T : Set E3) ⊆ Z ↔ ∀ y ∈ T, y ∈ Z := fun T => Iff.rfl
    rw [e, e, forall_sh]
    simp only [h.mem l hl]
  · rw [forall_sh]
    refine forall₂_congr fun x _ => ?_
    rw [← (Equiv.addLeft l).existsUnique_congr_right]
    simp only [Equiv.coe_addLeft, mem_sh, h.ct hl, ne_eq, add_right_inj]

theorem Inv.cellsAt (h : Inv Λ Z) (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {l : E3}
    (hl : l ∈ Λ) (x : E3) (f : Finset E3 → ℝ) :
    ∑ S ∈ cellsAt Z (l + x), f S = ∑ S ∈ Patch.cellsAt Z x, f (sh l S) := by
  symm
  refine Finset.sum_nbij (sh l) ?_ ?_ ?_ fun _ _ => rfl
  · intro S hS
    rw [mem_cellsAt hZ] at hS ⊢
    exact ⟨(h.cell hl S).2 hS.1, mem_sh.2 hS.2⟩
  · intro S _ T _ he
    exact Finset.map_injective _ he
  · intro S hS
    rw [Finset.mem_coe, mem_cellsAt hZ] at hS
    have e : sh l (S.map (Equiv.addLeft l).symm.toEmbedding) = S := by
      unfold sh
      ext y
      simp
    refine ⟨S.map (Equiv.addLeft l).symm.toEmbedding, ?_, e⟩
    rw [Finset.mem_coe, mem_cellsAt hZ, ← h.cell hl, ← mem_sh (l := l), e]
    exact hS

/-! ### Exchange of sums -/

theorem toGeo (h : Reps Λ Z D) : Geo.Reps Λ Z D := ⟨h.sub, h.inv, h.rep⟩

/-- Exchange of the two ends of a contact. -/
theorem contact_transport (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D)
    {u : E3 → E3 → ℝ} (hu : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y) :
    ∑ x ∈ D, ∑ y ∈ contactsAt Z x, u x y = ∑ y ∈ D, ∑ x ∈ contactsAt Z y, u x y := by
  have hI := Inv.of hR.inv
  have h1 := Geo.mass_transport (ρ := 1.1) (u := fun x y => if Ct Z x y then u x y else 0)
    (toGeo hR) (fun x => ball_finite hZ x _) (fun l hl x y => by simp only [hI.ct hl, hu l hl])
    (fun x y h => by
      have h2 : Ct Z x y := by by_contra h3; exact h (by simp [h3])
      exact ⟨h2.1, h2.2.1, h2.2.2.2.le⟩)
  have h2 : ∀ x (v : E3 → ℝ), ∑ᶠ y, (if Ct Z x y then v y else 0) = ∑ y ∈ contactsAt Z x, v y := by
    intro x v
    rw [finsum_eq_sum_of_support_subset (s := contactsAt Z x)]
    · exact Finset.sum_congr rfl fun y hy => by simp [(mem_contactsAt hZ).1 hy]
    · intro y hy
      rw [Finset.mem_coe, mem_contactsAt hZ]
      by_contra h3
      exact hy (by simp [h3])
  have h3 : ∀ x y, Ct Z x y ↔ Ct Z y x := fun x y => by
    unfold Ct; rw [dist_comm]; constructor <;> exact fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2⟩
  calc ∑ x ∈ D, ∑ y ∈ contactsAt Z x, u x y
      = ∑ x ∈ D, ∑ᶠ y, (if Ct Z x y then u x y else 0) :=
        Finset.sum_congr rfl fun x _ => (h2 x _).symm
    _ = ∑ y ∈ D, ∑ᶠ x, (if Ct Z x y then u x y else 0) := h1
    _ = _ := Finset.sum_congr rfl fun y _ => by simp only [h3 _ y, h2]

/-- Exchange of two vertices of a cell. -/
theorem cell_transport (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D)
    {u : Finset E3 → E3 → E3 → ℝ}
    (hu : ∀ l ∈ Λ, ∀ S x y, u (sh l S) (l + x) (l + y) = u S x y) :
    ∑ x ∈ D, ∑ S ∈ cellsAt Z x, ∑ y ∈ S, u S x y
      = ∑ y ∈ D, ∑ S ∈ cellsAt Z y, ∑ x ∈ S, u S x y := by
  have hI := Inv.of hR.inv
  let v : E3 → E3 → ℝ := fun x y => ∑ S ∈ cellsAt Z x, if y ∈ S then u S x y else 0
  have hv : ∀ x y, v x y = ∑ S ∈ cellsAt Z y, if x ∈ S then u S x y else 0 := by
    intro x y
    simp only [v]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    rw [Finset.mem_filter, Finset.mem_filter, mem_cellsAt hZ, mem_cellsAt hZ]
    tauto
  have h1 := Geo.mass_transport (ρ := 2.2) (u := v) (toGeo hR) (fun x => ball_finite hZ x _)
    (fun l hl x y => by
      simp only [v]
      rw [hI.cellsAt hZ hl]
      simp only [mem_sh, hu l hl])
    (fun x y h => by
      obtain ⟨S, hS, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [mem_cellsAt hZ] at hS
      have hy : y ∈ S := by by_contra h3; exact h2 (by simp [h3])
      exact ⟨hS.1.sub hS.2, hS.1.sub hy, hS.1.dist_le hS.2 hy⟩)
  have key : ∀ x (w : Finset E3 → E3 → ℝ),
      ∑ᶠ y, ∑ S ∈ cellsAt Z x, (if y ∈ S then w S y else 0)
        = ∑ S ∈ cellsAt Z x, ∑ y ∈ S, w S y := by
    intro x w
    rw [finsum_eq_sum_of_support_subset (s := (cellsAt Z x).biUnion id), Finset.sum_comm]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
      exact Finset.subset_biUnion_of_mem id hS
    · intro y hy
      obtain ⟨S, hS, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨S, hS, by by_contra h3; exact h2 (by simp only [id] at h3; simp [h3])⟩
  calc _ = ∑ x ∈ D, ∑ᶠ y, v x y := Finset.sum_congr rfl fun x _ => (key x _).symm
    _ = ∑ y ∈ D, ∑ᶠ x, v x y := h1
    _ = _ := Finset.sum_congr rfl fun y _ => by simp only [hv]; exact key y fun S x => u S x y

/-- Sums over the regular representatives as sums over all representatives. -/
theorem sum_regular (D : Finset E3) (G : Set E3) (f : E3 → ℝ) :
    ∑ x ∈ D with x ∈ G, f x = ∑ x ∈ D, if x ∈ G then f x else 0 := Finset.sum_filter _ _

end Crystal.Patch
