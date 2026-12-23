-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.FacePairs
public import Crystal.Cells.CellRigid
public import Crystal.Cells.Glue
public import Crystal.Cells.Rigidity
public import Crystal.Branch.Defs

/-! Rigidity of face-connected patches of cells, uniformly over all patches of bounded size. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3 Z3 pos N Site Bar)
open scoped InnerProductSpace

/-! ### Finitely many sites in a ball -/

/-- The points with integer coordinates in a ball around the origin are finite in number. -/
theorem finite_pos_closedBall (R : ℝ) : (range pos ∩ closedBall (0 : E3) R).Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * R)
  refine ((finite_Icc (-(M : ℤ)) M).prod
    ((finite_Icc (-(M : ℤ)) M).prod (finite_Icc (-(M : ℤ)) M)) |>.image pos).subset ?_
  rintro _ ⟨⟨P, rfl⟩, hP⟩
  rw [mem_closedBall, dist_zero_right] at hP
  have hR : 0 ≤ R := (norm_nonneg _).trans hP
  have h1 := norm_pos_sq P
  have h2 : ‖pos P‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
  have h3 : (N P : ℝ) ≤ 9 * R ^ 2 := by linarith
  have h4 : (4 * N P : ℝ) = 3 * P.1 ^ 2 + (P.1 + 2 * P.2.1) ^ 2 + 24 * P.2.2 ^ 2 := by
    exact_mod_cast four_mul_N P
  have h5 : (4 * N P : ℝ) = 3 * P.2.1 ^ 2 + (P.2.1 + 2 * P.1) ^ 2 + 24 * P.2.2 ^ 2 := by
    rw [h4]; ring
  have key : ∀ a : ℤ, (a : ℝ) ^ 2 ≤ 16 * R ^ 2 → a ∈ Icc (-(M : ℤ)) M := by
    intro a ha
    have h6 : (a : ℝ) ^ 2 ≤ (4 * R) ^ 2 := by linarith
    obtain ⟨h7, h8⟩ := abs_le_of_sq_le_sq' h6 (by linarith)
    constructor
    · have : (-(M : ℝ)) ≤ a := by linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ M := by linarith
      exact_mod_cast this
  refine ⟨P, ⟨key _ ?_, key _ ?_, key _ ?_⟩, rfl⟩
  · nlinarith [sq_nonneg ((P.1 : ℝ) + 2 * P.2.1), sq_nonneg (P.2.2 : ℝ), sq_nonneg R]
  · nlinarith [sq_nonneg ((P.2.1 : ℝ) + 2 * P.1), sq_nonneg (P.2.2 : ℝ), sq_nonneg R]
  · nlinarith [sq_nonneg ((P.1 : ℝ) + 2 * P.2.1), sq_nonneg (P.1 : ℝ), sq_nonneg R]

/-- A layer sequence has finitely many sites in a ball. -/
theorem finite_site_closedBall (σ : ℤ → ZMod 3) (x : E3) (R : ℝ) :
    (Bar σ ∩ closedBall x R).Finite := by
  refine (finite_pos_closedBall (R + ‖x‖)).subset ?_
  rintro y ⟨⟨P, -, rfl⟩, hy⟩
  refine ⟨mem_range_self P, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  rw [mem_closedBall, dist_eq_norm] at hy
  have h1 := norm_add_le (pos P - x) x
  rw [sub_add_cancel] at h1
  linarith

/-! ### Rigid velocities of a cell and of a patch -/

/-- A velocity field on a cell that keeps the lengths of all unit edges is rigid. -/
theorem cell_velocity {C : Finset E3} (hC : IsTet C ∨ ∃ c, IsOctAt c C) {u : E3 → E3}
    (hu : ∀ y ∈ C, ∀ y' ∈ C, dist y y' = 1 → ⟪y - y', u y - u y'⟫_ℝ = 0) :
    ∃ S, Skew S ∧ ∃ t, ∀ y ∈ C, u y = S y + t := by
  rcases hC with hC | ⟨c, hC⟩
  · obtain ⟨v, -, hrange, hv⟩ := hC.exists_labels
    have hmem : ∀ i, v i ∈ C := fun i => by
      rw [← Finset.mem_coe, hrange]; exact mem_range_self i
    obtain ⟨S, hS, t, ht⟩ := tet_rigid (affineIndependent_of_unit_tet hv) (u ∘ v)
      fun e he => hu _ (hmem _) _ (hmem _) (hv _ _ he)
    refine ⟨S, hS, t, fun y hy => ?_⟩
    rw [← Finset.mem_coe, hrange] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ht i
  · obtain ⟨a, ha, hrange⟩ := hC.exists_labels
    set v : Fin 3 × Bool → E3 := fun i => c + (if i.2 then a i.1 else -a i.1) with hvdef
    have hmem : ∀ i, v i ∈ C := fun i => by
      rw [← Finset.mem_coe, hrange]; exact mem_range_self i
    have h0 : ∀ i, a i ≠ 0 := by
      intro i h
      have h1 := ha i i
      rw [h, inner_zero_left, ite_eq_left rfl] at h1
      norm_num at h1
    have ho : Pairwise fun i j => ⟪a i, a j⟫_ℝ = 0 := fun i j hij => by
      change ⟪a i, a j⟫_ℝ = 0
      rw [ha, ite_eq_right hij]
    have hd : ∀ i j : Fin 3 × Bool, i.1 ≠ j.1 → dist (v i) (v j) = 1 := by
      intro i j hij
      have h1 : dist (v i) (v j) ^ 2 = 1 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
        simp only [hvdef, add_sub_add_left_eq_sub]
        have e1 := ha i.1 i.1
        have e2 := ha j.1 j.1
        have e3 := ho hij
        have e4 := ho hij.symm
        simp only at e3 e4
        rw [ite_eq_left rfl] at e1 e2
        split_ifs <;> simp only [inner_sub_left, inner_sub_right, inner_neg_left,
          inner_neg_right, e1, e2, e3, e4] <;> norm_num
      exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h1
    obtain ⟨S, hS, t, ht⟩ := oct_rigid c h0 ho (u ∘ v)
      fun e he => hu _ (hmem _) _ (hmem _) (hd _ _ he)
    refine ⟨S, hS, t, fun y hy => ?_⟩
    rw [← Finset.mem_coe, hrange] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ht i

/-- Two finite sets have a triangle with side one in common. -/
def ShareTriangle (C C' : Finset E3) : Prop :=
  ∃ x y z, ({x, y, z} : Set E3) ⊆ (C : Set E3) ∩ C' ∧ dist x y = 1 ∧ dist x z = 1 ∧ dist y z = 1

/-- Any two members of the family are joined by a chain of members in which neighbours have a
triangle in common. -/
def FaceConnected (𝒦 : Finset (Finset E3)) : Prop := ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦,
  Relation.ReflTransGen (fun A A' => A' ∈ 𝒦 ∧ ShareTriangle A A') K K'

/-- A nonempty face-connected family of regular tetrahedra and octahedra. -/
structure IsPatch (𝒦 : Finset (Finset E3)) : Prop where
  ne : 𝒦.Nonempty
  cell : ∀ K ∈ 𝒦, IsTet K ∨ ∃ c, IsOctAt c K
  conn : FaceConnected 𝒦

/-- A velocity field on a patch that keeps the lengths of all unit edges of its cells is rigid. -/
theorem IsPatch.velocity {𝒦 : Finset (Finset E3)} (h : IsPatch 𝒦) {u : E3 → E3}
    (hu : ∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 → ⟪y - y', u y - u y'⟫_ℝ = 0) :
    ∃ S, Skew S ∧ ∃ t, ∀ K ∈ 𝒦, ∀ y ∈ K, u y = S y + t := by
  obtain ⟨K₀, hK₀⟩ := h.ne
  obtain ⟨S, hS, t, ht⟩ := cell_velocity (h.cell K₀ hK₀) (hu K₀ hK₀)
  refine ⟨S, hS, t, fun K hK => ?_⟩
  have hchain := h.conn K₀ hK₀ K hK
  clear hK
  induction hchain with
  | refl => exact ht
  | @tail A A' _ hstep ih =>
    obtain ⟨hA', x, y, z, hsub, hxy, hxz, hyz⟩ := hstep
    obtain ⟨S', hS', t', ht'⟩ := cell_velocity (h.cell A' hA') (hu A' hA')
    have hx := hsub (by simp : x ∈ ({x, y, z} : Set E3))
    have hy := hsub (by simp : y ∈ ({x, y, z} : Set E3))
    have hz := hsub (by simp : z ∈ ({x, y, z} : Set E3))
    obtain ⟨rfl, rfl⟩ := rigid_velocity_unique hS hS'
      (affineIndependent_of_unit_triangle hxy hxz hyz)
      ((ih x hx.1).symm.trans (ht' x hx.2)) ((ih y hy.1).symm.trans (ht' y hy.2))
      ((ih z hz.1).symm.trans (ht' z hz.2))
    exact ht'

/-! ### One patch -/

/-- The two rigidity estimates for a family of cells with tolerance `τ` and constant `C`: for two
maps near the identity, and for velocity fields along a map near the identity. -/
structure RigidPatch (τ C : ℝ) (𝒦 : Finset (Finset E3)) : Prop where
  finite : ∀ p q : E3 → E3, (∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) y ≤ τ ∧ dist (q y) y ≤ τ) → ∀ E ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 →
      |dist (p y) (p y') - dist (q y) (q y')| ≤ E) →
    ∃ g : E3 ≃ᵢ E3, ∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) (g (q y)) ≤ C * E
  linear : ∀ m : E3 → E3, (∀ K ∈ 𝒦, ∀ y ∈ K, dist (m y) y ≤ τ) → ∀ (u : E3 → E3), ∀ ρ ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 → |⟪m y - m y', u y - u y'⟫_ℝ| ≤ ρ) →
    ∃ S, Skew S ∧ ∃ t, ∀ K ∈ 𝒦, ∀ y ∈ K, ‖u y - S (m y) - t‖ ≤ C * ρ

theorem RigidPatch.mono {τ τ' C C' : ℝ} {𝒦 : Finset (Finset E3)} (h : RigidPatch τ C 𝒦)
    (hτ : τ' ≤ τ) (hC : C ≤ C') : RigidPatch τ' C' 𝒦 where
  finite p q hpq E hE hlen := by
    obtain ⟨g, hg⟩ := h.finite p q (fun K hK y hy =>
      ⟨(hpq K hK y hy).1.trans hτ, (hpq K hK y hy).2.trans hτ⟩) E hE hlen
    exact ⟨g, fun K hK y hy => (hg K hK y hy).trans (mul_le_mul_of_nonneg_right hC hE)⟩
  linear m hm u ρ hρ hrate := by
    obtain ⟨S, hS, t, ht⟩ := h.linear m (fun K hK y hy => (hm K hK y hy).trans hτ) u ρ hρ hrate
    exact ⟨S, hS, t, fun K hK y hy => (ht K hK y hy).trans (mul_le_mul_of_nonneg_right hC hρ)⟩

/-- Every patch satisfies the rigidity estimates with some constants. -/
theorem IsPatch.rigid {𝒦 : Finset (Finset E3)} (h : IsPatch 𝒦) :
    ∃ τ > 0, ∃ C > 0, RigidPatch τ C 𝒦 := by
  classical
  let V : Finset E3 := 𝒦.biUnion id
  have hV : ∀ K ∈ 𝒦, ∀ y ∈ K, y ∈ V := fun K hK y hy => Finset.mem_biUnion.mpr ⟨K, hK, hy⟩
  have hV' : ∀ y ∈ V, ∃ K ∈ 𝒦, y ∈ K := fun y hy => Finset.mem_biUnion.mp hy
  let A : Set (V × V) := {e | ∃ K ∈ 𝒦, (e.1 : E3) ∈ K ∧ (e.2 : E3) ∈ K ∧ dist (e.1 : E3) e.2 = 1}
  have hr : InfRigid A (fun y : V => (y : E3)) := by
    intro u hu
    let u' : E3 → E3 := fun y => if hy : y ∈ V then u ⟨y, hy⟩ else 0
    have hu' : ∀ y (hy : y ∈ V), u' y = u ⟨y, hy⟩ := fun y hy => dite_eq_left hy
    obtain ⟨S, hS, t, ht⟩ := h.velocity (u := u') fun K hK y hy y' hy' hd => by
      rw [hu' y (hV K hK y hy), hu' y' (hV K hK y' hy')]
      exact hu (⟨y, hV K hK y hy⟩, ⟨y', hV K hK y' hy'⟩) ⟨K, hK, hy, hy', hd⟩
    refine ⟨S, hS, t, fun y => ?_⟩
    obtain ⟨K, hK, hy⟩ := hV' y y.2
    rw [← ht K hK y hy, hu' y y.2]
  obtain ⟨τ₁, hτ₁, C₁, hC₁, h1⟩ := rigidity hr
  obtain ⟨τ₂, hτ₂, C₂, hC₂, h2⟩ := linear_rigidity hr
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  constructor
  · intro p q hpq E hE hlen
    obtain ⟨g, hg⟩ := h1 (fun y => p y) (fun y => q y)
      (fun y => by
        obtain ⟨K, hK, hy⟩ := hV' y y.2
        exact (hpq K hK y hy).1.trans (min_le_left _ _))
      (fun y => by
        obtain ⟨K, hK, hy⟩ := hV' y y.2
        exact (hpq K hK y hy).2.trans (min_le_left _ _)) E hE
      (fun e ⟨K, hK, he1, he2, hd⟩ => hlen K hK _ he1 _ he2 hd)
    exact ⟨g, fun K hK y hy => (hg ⟨y, hV K hK y hy⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)⟩
  · intro m hm u ρ hρ hrate
    obtain ⟨S, hS, t, ht⟩ := h2 (fun y => m y)
      (fun y => by
        obtain ⟨K, hK, hy⟩ := hV' y y.2
        exact (hm K hK y hy).trans (min_le_right _ _)) (fun y => u y) ρ hρ
      (fun e ⟨K, hK, he1, he2, hd⟩ => hrate K hK _ he1 _ he2 hd)
    exact ⟨S, hS, t, fun K hK y hy => (ht ⟨y, hV K hK y hy⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ)⟩

/-! ### Translations -/

/-- A finite set moved by the vector `x`. -/
def move (x : E3) (K : Finset E3) : Finset E3 := K.map (addLeftEmbedding x)

theorem mem_move {x y : E3} {K : Finset E3} : x + y ∈ move x K ↔ y ∈ K :=
  Finset.mem_map' (addLeftEmbedding x)

theorem mem_move' {x y : E3} {K : Finset E3} : y ∈ move x K ↔ y - x ∈ K := by
  have h := mem_move (x := x) (y := y - x) (K := K)
  rwa [add_sub_cancel] at h

theorem move_neg_move (x : E3) (K : Finset E3) : move x (move (-x) K) = K := by
  ext y
  rw [mem_move', mem_move', sub_neg_eq_add, sub_add_cancel]

theorem IsTet.move {K : Finset E3} (h : IsTet K) (x : E3) : IsTet (move x K) := by
  refine ⟨(Finset.card_map _).trans h.1, fun y hy y' hy' hne => ?_⟩
  have h1 := h.2 (mem_move'.mp hy) (mem_move'.mp hy') fun h => hne (sub_left_injective h)
  simpa only [dist_sub_right] using h1

theorem IsOctAt.move {K : Finset E3} {c : E3} (h : IsOctAt c K) (x : E3) :
    IsOctAt (c + x) (move x K) := by
  refine ⟨(Finset.card_map _).trans h.1, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 _ (mem_move'.mp hy)
  have e : (2 : ℝ) • (c + x) - y - x = (2 : ℝ) • c - (y - x) := by module
  refine ⟨?_, ?_, fun y' hy' hn1 hn2 => ?_⟩
  · rw [← h1, ← dist_sub_right y (c + x) x, add_sub_cancel_right]
  · rw [mem_move', e]; exact h2
  · have h4 := h3 _ (mem_move'.mp hy') (fun h => hn1 (sub_left_injective h)) fun h =>
      hn2 (sub_left_injective (b := x) (h.trans e.symm))
    rwa [dist_sub_right] at h4

theorem IsPatch.move {𝒦 : Finset (Finset E3)} (h : IsPatch 𝒦) (x : E3) [DecidableEq (Finset E3)] :
    IsPatch (𝒦.image (move x)) := by
  refine ⟨h.ne.image _, fun L hL => ?_, fun L hL L' hL' => ?_⟩
  · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
    rcases h.cell K hK with h1 | ⟨c, h1⟩
    · exact Or.inl (h1.move x)
    · exact Or.inr ⟨_, h1.move x⟩
  · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hL'
    refine (h.conn K hK K' hK').lift (Crystal.Cells.move x) ?_
    rintro A A' ⟨hA', a, b, c, hsub, hab, hac, hbc⟩
    refine ⟨Finset.mem_image_of_mem _ hA', x + a, x + b, x + c, ?_, ?_, ?_, ?_⟩
    · have ha := hsub (by simp : a ∈ ({a, b, c} : Set E3))
      have hb := hsub (by simp : b ∈ ({a, b, c} : Set E3))
      have hc := hsub (by simp : c ∈ ({a, b, c} : Set E3))
      rintro y (rfl | rfl | rfl)
      · exact ⟨mem_move.mpr ha.1, mem_move.mpr ha.2⟩
      · exact ⟨mem_move.mpr hb.1, mem_move.mpr hb.2⟩
      · exact ⟨mem_move.mpr hc.1, mem_move.mpr hc.2⟩
    all_goals rwa [dist_add_left]

/-- The rigidity estimates do not change under translations. -/
theorem RigidPatch.of_move {τ C : ℝ} {𝒦 : Finset (Finset E3)} {x : E3} [DecidableEq (Finset E3)]
    (h : RigidPatch τ C (𝒦.image (move (-x)))) : RigidPatch τ C 𝒦 := by
  have hmem : ∀ K ∈ 𝒦, ∀ y ∈ K, y - x ∈ move (-x) K := fun K _ y hy => by
    rw [mem_move', sub_neg_eq_add, sub_add_cancel]; exact hy
  have hback : ∀ K ∈ 𝒦.image (move (-x)), ∃ K' ∈ 𝒦, ∀ y ∈ K, y + x ∈ K' := by
    intro K hK
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    exact ⟨K', hK', fun y hy => by rwa [mem_move', sub_neg_eq_add] at hy⟩
  have hshift : ∀ (f : E3 → E3) (y : E3), dist (f (y + x) - x) y = dist (f (y + x)) (y + x) :=
    fun f y => by rw [← dist_sub_right _ (y + x) x, add_sub_cancel_right]
  constructor
  · intro p q hpq E hE hlen
    obtain ⟨g, hg⟩ := h.finite (fun y => p (y + x) - x) (fun y => q (y + x) - x)
      (fun K hK y hy => by
        obtain ⟨K', hK', hKK⟩ := hback K hK
        simp only [hshift]
        exact hpq K' hK' _ (hKK y hy)) E hE
      (fun K hK y hy y' hy' hd => by
        obtain ⟨K', hK', hKK⟩ := hback K hK
        simp only [dist_sub_right]
        exact hlen K' hK' _ (hKK y hy) _ (hKK y' hy') (by rwa [dist_add_right]))
    refine ⟨((IsometryEquiv.subRight x).trans g).trans (IsometryEquiv.addRight x),
      fun K hK y hy => ?_⟩
    have h1 := hg _ (Finset.mem_image_of_mem _ hK) _ (hmem K hK y hy)
    simp only [sub_add_cancel] at h1
    change dist (p y) (g (q y - x) + x) ≤ _
    rwa [← dist_sub_right _ _ x, add_sub_cancel_right]
  · intro m hm u ρ hρ hrate
    obtain ⟨S, hS, t, ht⟩ := h.linear (fun y => m (y + x) - x)
      (fun K hK y hy => by
        obtain ⟨K', hK', hKK⟩ := hback K hK
        simp only [hshift]
        exact hm K' hK' _ (hKK y hy)) (fun y => u (y + x)) ρ hρ
      (fun K hK y hy y' hy' hd => by
        obtain ⟨K', hK', hKK⟩ := hback K hK
        simp only [sub_sub_sub_cancel_right]
        exact hrate K' hK' _ (hKK y hy) _ (hKK y' hy') (by rwa [dist_add_right]))
    refine ⟨S, hS, t - S x, fun K hK y hy => ?_⟩
    have h1 := ht _ (Finset.mem_image_of_mem _ hK) _ (hmem K hK y hy)
    simp only [sub_add_cancel, map_sub] at h1
    have e : u y - S (m y) - (t - S x) = u y - (S (m y) - S x) - t := by abel
    rwa [e]

/-! ### Uniform constants -/

/-- Finitely many statements that become weaker for small `τ` and large `C` have common
constants. -/
theorem exists_uniform {α : Type*} (s : Finset α) {P : α → ℝ → ℝ → Prop}
    (hmono : ∀ a τ τ' C C', τ' ≤ τ → C ≤ C' → P a τ C → P a τ' C')
    (h : ∀ a ∈ s, ∃ τ > 0, ∃ C > 0, P a τ C) :
    ∃ τ > 0, ∃ C > 0, ∀ a ∈ s, P a τ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨τ₁, hτ₁, C₁, hC₁, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨τ₂, hτ₂, C₂, hC₂, h2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, max C₁ C₂, lt_max_of_lt_left hC₁, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hmono _ _ _ _ _ (min_le_left _ _) (le_max_left _ _) h1
    · exact hmono _ _ _ _ _ (min_le_right _ _) (le_max_right _ _) (h2 b hb)

/-- Both rigidity estimates hold with the same tolerance and the same constant for all patches of
cells within distance `r` of a site, in all layer sequences. -/
theorem uniform_rigidPatch (r : ℝ) : ∃ τ > 0, ∃ C > 0, ∀ σ : ℤ → ZMod 3, ∀ x ∈ Bar σ,
    ∀ 𝒦 : Finset (Finset E3), 𝒦.Nonempty →
    (∀ K ∈ 𝒦, K ∈ cells (Bar σ) ∧ (K : Set E3) ⊆ closedBall x r) → FaceConnected 𝒦 →
    RigidPatch τ C 𝒦 := by
  classical
  let F : Finset E3 := (finite_pos_closedBall r).toFinset
  obtain ⟨τ, hτ, C, hC, h⟩ := exists_uniform (F.powerset.powerset)
    (P := fun 𝒦 τ C => IsPatch 𝒦 → RigidPatch τ C 𝒦)
    (fun _ _ _ _ _ h1 h2 h3 h4 => (h3 h4).mono h1 h2) (fun 𝒦 _ => by
      by_cases h𝒦 : IsPatch 𝒦
      · obtain ⟨τ, hτ, C, hC, h⟩ := h𝒦.rigid
        exact ⟨τ, hτ, C, hC, fun _ => h⟩
      · exact ⟨1, one_pos, 1, one_pos, fun h => absurd h h𝒦⟩)
  refine ⟨τ, hτ, C, hC, fun σ x hx 𝒦 hne hcell hconn => ?_⟩
  have hp : IsPatch 𝒦 := ⟨hne, fun K hK => (hcell K hK).1.2, hconn⟩
  refine RigidPatch.of_move (x := x) (h _ ?_ (hp.move (-x)))
  rw [Finset.mem_powerset]
  intro K' hK'
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
  rw [Finset.mem_powerset]
  intro y hy
  rw [mem_move', sub_neg_eq_add] at hy
  obtain ⟨P, -, rfl⟩ := hx
  obtain ⟨Q, -, hQ⟩ := (hcell K hK).1.1 hy
  have hball := (hcell K hK).2 hy
  refine (finite_pos_closedBall r).mem_toFinset.mpr ⟨⟨Q - P, ?_⟩, ?_⟩
  · rw [pos_sub, hQ, add_sub_cancel_right]
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right] at hball
    rwa [mem_closedBall, dist_zero_right]

/-- Rigidity of patches. Two maps near the identity on a face-connected set of cells within
distance `r` of a site, whose edge lengths differ by at most `E`, agree up to an isometry and a
vertex error `C * E`. The constants depend on `r` only. -/
theorem patch_rigidity (r : ℝ) : ∃ τ > 0, ∃ C > 0, ∀ σ : ℤ → ZMod 3, ∀ x ∈ Bar σ,
    ∀ 𝒦 : Finset (Finset E3), 𝒦.Nonempty →
    (∀ K ∈ 𝒦, K ∈ cells (Bar σ) ∧ (K : Set E3) ⊆ closedBall x r) → FaceConnected 𝒦 →
    ∀ p q : E3 → E3, (∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) y ≤ τ ∧ dist (q y) y ≤ τ) → ∀ E ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 →
      |dist (p y) (p y') - dist (q y) (q y')| ≤ E) →
    ∃ g : E3 ≃ᵢ E3, ∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) (g (q y)) ≤ C * E := by
  obtain ⟨τ, hτ, C, hC, h⟩ := uniform_rigidPatch r
  exact ⟨τ, hτ, C, hC, fun σ x hx 𝒦 hne hcell hconn => (h σ x hx 𝒦 hne hcell hconn).finite⟩

/-- Infinitesimal rigidity of patches. A velocity field along a map near the identity on a
face-connected set of cells within distance `r` of a site, which changes the edges at a rate at
most `ρ`, is a rigid velocity up to an error `C * ρ`. The constants depend on `r` only. -/
theorem patch_rigidity_linear (r : ℝ) : ∃ τ > 0, ∃ C > 0, ∀ σ : ℤ → ZMod 3, ∀ x ∈ Bar σ,
    ∀ 𝒦 : Finset (Finset E3), 𝒦.Nonempty →
    (∀ K ∈ 𝒦, K ∈ cells (Bar σ) ∧ (K : Set E3) ⊆ closedBall x r) → FaceConnected 𝒦 →
    ∀ m : E3 → E3, (∀ K ∈ 𝒦, ∀ y ∈ K, dist (m y) y ≤ τ) → ∀ (u : E3 → E3), ∀ ρ ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 → |⟪m y - m y', u y - u y'⟫_ℝ| ≤ ρ) →
    ∃ S, Skew S ∧ ∃ t, ∀ K ∈ 𝒦, ∀ y ∈ K, ‖u y - S (m y) - t‖ ≤ C * ρ := by
  obtain ⟨τ, hτ, C, hC, h⟩ := uniform_rigidPatch r
  exact ⟨τ, hτ, C, hC, fun σ x hx 𝒦 hne hcell hconn => (h σ x hx 𝒦 hne hcell hconn).linear⟩

/-! ### The relaxed reference -/

/-- The diagonal map that changes the spacings of the unit crystal to `z`. -/
def relax (z : ℝ × ℝ) (v : E3) : E3 :=
  !₂[z.1 * v 0, z.1 * v 1, Crystal.Branch.hcpH z / √(2 / 3) * v 2]

theorem relax_sub (z : ℝ × ℝ) (v w : E3) : relax z (v - w) = relax z v - relax z w := by
  ext i
  fin_cases i <;> simp [relax, mul_sub]

/-- The relaxation moves a vector by at most five times its length times the error of the
spacings. -/
theorem norm_relax_sub_le {z : ℝ × ℝ} {t : ℝ} (h1 : |z.1 - 1| ≤ t) (h2 : |z.2 - 1| ≤ t)
    (ht : t ≤ 1 / 10) (v : E3) : ‖relax z v - v‖ ≤ 5 * t * ‖v‖ := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h1
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  set k := Crystal.Branch.hcpH z / √(2 / 3) with hk
  have hk0 : 0 ≤ k := by rw [hk, Crystal.Branch.hcpH]; positivity
  have hk2 : k ^ 2 = 3 / 2 * z.2 ^ 2 - 1 / 2 * z.1 ^ 2 := by
    rw [hk, Crystal.Branch.hcpH, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by norm_num)]
    ring
  have h3 : |k - 1| ≤ 5 * t := by
    rw [abs_le]
    constructor <;> nlinarith
  have h4 : |z.1 - 1| ≤ 5 * t := h1.trans (by linarith)
  have key : ∀ a b : ℝ, |a - 1| ≤ 5 * t → (a * b - b) ^ 2 ≤ (5 * t) ^ 2 * b ^ 2 := by
    intro a b hab
    have h5 : (a - 1) ^ 2 ≤ (5 * t) ^ 2 := by
      rw [← sq_abs (a - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    calc (a * b - b) ^ 2 = (a - 1) ^ 2 * b ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (sq_nonneg b)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have e0 : (relax z v - v) 0 = z.1 * v 0 - v 0 := by simp [relax]
  have e1 : (relax z v - v) 1 = z.1 * v 1 - v 1 := by simp [relax]
  have e2 : (relax z v - v) 2 = k * v 2 - v 2 := by simp [relax, hk]
  rw [e0, e1, e2]
  have := key z.1 (v 0) h4
  have := key z.1 (v 1) h4
  have := key k (v 2) h3
  linarith

/-- The relaxed reference around a point `x` moves the points within distance `r` by at most
`5 r t`, where `t` bounds the errors of the two spacings. -/
theorem relaxed_reference {z : ℝ × ℝ} {t r : ℝ} (h1 : |z.1 - 1| ≤ t) (h2 : |z.2 - 1| ≤ t)
    (ht : t ≤ 1 / 10) {x y : E3} (hy : dist y x ≤ r) :
    dist (x + relax z (y - x)) y ≤ 5 * r * t := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h1
  have e : x + relax z (y - x) - y = relax z (y - x) - (y - x) := by abel
  rw [dist_eq_norm, e]
  refine (norm_relax_sub_le h1 h2 ht _).trans ?_
  rw [dist_eq_norm] at hy
  nlinarith

end Crystal.Cells
