-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.EnergyTransport
public import Crystal.Patch.EnergyEdge
public import Crystal.Cells.VoronoiCells
public import Crystal.Cells.ShareLipschitz
public import Crystal.Cells.Rigidity
public import Crystal.Limits.Cells

/-! The Voronoi cell of a regular site is divided among the cells at this site, and each of them
gives nearly the same share to all its vertices. -/

@[expose] public section
noncomputable section
open Real Set Metric MeasureTheory
open scoped Classical InnerProductSpace
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail
open Crystal.Cells (shareL share act Vor tetQ octQ InfRigid IsOctAt AChart)

/-! ### Isometries -/

theorem image_hull (n : E3 ≃ᵢ E3) (A : Set E3) : n '' convexHull ℝ A = convexHull ℝ (n '' A) := by
  have h := AffineMap.image_convexHull n.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap A
  simpa using h

theorem volume_image (n : E3 ≃ᵢ E3) (A : Set E3) : volume.real (n '' A) = volume.real A := by
  unfold Measure.real
  rw [Limits.image_volume n A]

theorem shareL_image {ι : Type*} (n : E3 ≃ᵢ E3) (p : ι → E3) (i : ι) :
    shareL (fun j => n (p j)) i = n '' shareL p i := by
  have hr : range (fun j => n (p j)) = n '' range p := (range_comp n p)
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [hr, ← image_hull] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    exact ⟨y, ⟨hy, fun j => by simpa [n.dist_eq] using h2 j⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, fun j => by simpa [n.dist_eq] using h2 j⟩
    rw [hr, ← image_hull]
    exact ⟨y, h1, rfl⟩

/-! ### Shares in a perturbed cell -/

/-- If a cell is close to a moved copy of a good cell, all its vertices have the same share of the
volume, up to a constant times the length errors of the edges. -/
theorem share_model {ι : Type*} [Fintype ι] {q : ι → E3} (hq : Cells.Share.GoodCell q)
    {A : Set (ι × ι)} (hr : InfRigid A q) (hA : ∀ e ∈ A, dist (q e.1) (q e.2) = 1) :
    ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ p : ι → E3, (∃ m : E3 ≃ᵢ E3, ∀ j, dist (p j) (m (q j)) ≤ ε₀) →
      ∀ E ≥ (0:ℝ), (∀ e ∈ A, |dist (p e.1) (p e.2) - 1| ≤ E) → ∀ i,
      |volume.real (shareL p i) - volume.real (convexHull ℝ (range p)) / Fintype.card ι| ≤ C*E := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, hrig⟩ := Cells.rigidity hr
  let V : ℝ := volume.real (closedBall (0:E3) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨24*C₁ + 32*V*C₁, by positivity, min ε₁ 1, lt_min hε₁ one_pos,
    fun p ⟨m, hm⟩ E hE hp i => ?_⟩
  let p₁ : ι → E3 := fun j => m.symm (p j)
  have h1 : ∀ j, dist (p₁ j) (q j) ≤ min ε₁ 1 := fun j => by
    have h2 := m.symm.dist_eq (p j) (m (q j))
    rw [m.symm_apply_apply] at h2
    simp only [p₁]; rw [h2]; exact hm j
  have h2 : volume.real (shareL p₁ i) = volume.real (shareL p i) := by
    simp only [p₁]; rw [shareL_image m.symm p i, volume_image]
  have h3 : volume.real (convexHull ℝ (range p₁)) = volume.real (convexHull ℝ (range p)) := by
    have : range p₁ = m.symm '' range p := range_comp m.symm p
    rw [this, ← image_hull, volume_image]
  rw [← h2, ← h3]
  have h4 : ∀ e ∈ A, |dist (p₁ e.1) (p₁ e.2) - dist (q e.1) (q e.2)| ≤ E := fun e he => by
    simp only [p₁]; rw [m.symm.dist_eq, hA e he]; exact hp e he
  obtain ⟨g, hg⟩ := hrig p₁ q (fun j => (h1 j).trans (min_le_left _ _))
    (fun j => by rw [dist_self]; exact hε₁.le) E hE h4
  have hVC : 0 ≤ 32*V*C₁*E := by positivity
  have hCE : 0 ≤ C₁*E := by positivity
  by_cases hs : C₁*E ≤ 1/32
  · let p₂ : ι → E3 := fun j => g.symm (p₁ j)
    have k1 : ∀ j, dist (p₂ j) (q j) ≤ C₁*E := fun j => by
      have h5 := g.symm.dist_eq (p₁ j) (g (q j))
      rw [g.symm_apply_apply] at h5
      simp only [p₂]; rw [h5]; exact hg j
    have k2 : volume.real (shareL p₂ i) = volume.real (shareL p₁ i) := by
      simp only [p₂]; rw [shareL_image g.symm p₁ i, volume_image]
    have k3 : volume.real (convexHull ℝ (range p₂)) = volume.real (convexHull ℝ (range p₁)) := by
      have : range p₂ = g.symm '' range p₁ := range_comp g.symm p₁
      rw [this, ← image_hull, volume_image]
    have k4 := Cells.Share.share_lipschitz hq hs k1 i
    rw [k2, k3] at k4
    refine k4.trans ?_
    nlinarith
  · push Not at hs
    have k1 : convexHull ℝ (range p₁) ⊆ closedBall 0 2 := by
      refine convexHull_min ?_ (convex_closedBall 0 2)
      rintro _ ⟨j, rfl⟩
      rw [mem_closedBall]
      have h5 := dist_triangle (p₁ j) (q j) 0
      have h6 := (h1 j).trans (min_le_right _ _)
      have h7 := hq.norm_le j
      rw [dist_zero_right (q j)] at h5
      linarith
    have hfin : volume (closedBall (0:E3) 2) ≠ ⊤ := measure_closedBall_lt_top.ne
    have k2 : volume.real (convexHull ℝ (range p₁)) ≤ V := measureReal_mono k1 hfin
    have k3 : volume.real (shareL p₁ i) ≤ V :=
      measureReal_mono (fun z hz => k1 hz.1) hfin
    have k4 : (1:ℝ) ≤ Fintype.card ι := by
      have : Nonempty ι := ⟨i⟩
      exact_mod_cast Fintype.card_pos
    have k5 : 0 ≤ volume.real (convexHull ℝ (range p₁)) := measureReal_nonneg
    have k6 : 0 ≤ volume.real (shareL p₁ i) := measureReal_nonneg
    have k7 : volume.real (convexHull ℝ (range p₁)) / Fintype.card ι ≤ V :=
      (div_le_self k5 k4).trans k2
    have k8 : 0 ≤ volume.real (convexHull ℝ (range p₁)) / Fintype.card ι := by positivity
    have k9 : V ≤ 32*V*(C₁*E) := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith

theorem dist_octQ {i j : Fin 3 × Bool} (h : i.1 ≠ j.1) : dist (octQ i) (octQ j) = 1 := by
  have h0 : ⟪octQ i, octQ j⟫_ℝ = 0 := by
    unfold octQ
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp [h]
  have h1 : dist (octQ i) (octQ j)^2 = 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, h0, Cells.norm_octQ_sq, Cells.norm_octQ_sq]; norm_num
  have h2 := dist_nonneg (x := octQ i) (y := octQ j)
  nlinarith

/-- The volume of the part of a cell that is nearest to the vertex `x`. -/
def sv (S : Finset E3) (x : E3) : ℝ := volume.real (share id S x)

theorem share_eq_shareL {ι : Type*} {p : ι → E3} {S : Finset E3} (h : (S : Set E3) = range p)
    (i : ι) : share id S (p i) = shareL p i := by
  ext z
  unfold share shareL act
  rw [image_id, h]
  simp only [mem_ofPred_eq, id]
  refine and_congr_right fun _ => ⟨fun h1 j => h1 _ ?_, fun h1 y hy => ?_⟩
  · rw [← Finset.mem_coe, h]; exact mem_range_self j
  · rw [← Finset.mem_coe, h] at hy
    obtain ⟨j, rfl⟩ := hy
    exact h1 j

theorem vol_eq_range {ι : Type*} {p : ι → E3} {S : Finset E3} (h : (S : Set E3) = range p) :
    vol S = volume.real (convexHull ℝ (range p)) := by unfold vol; rw [h]

/-- Near equality of the shares for the images of ideal cells. -/
theorem cell_share : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ (K : Finset E3) (ψ : E3 → E3) (m : E3 ≃ᵢ E3),
    (Cells.IsTet K ∨ ∃ c, IsOctAt c K) → (∀ y ∈ K, dist (ψ y) (m y) ≤ ε₀) →
    (K.image ψ).card = K.card → ∀ E ≥ (0:ℝ),
    (∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → |dist (ψ x) (ψ y) - 1| ≤ E) →
    ∀ x ∈ K, |sv (K.image ψ) (ψ x) - vol (K.image ψ) / (K.image ψ).card| ≤ C*E := by
  obtain ⟨C₁, hC₁, ε₁, hε₁, h1⟩ := share_model Cells.Share.good_tet Cells.tetQ_rigid
    (fun e he => Cells.dist_tetQ he)
  obtain ⟨C₂, hC₂, ε₂, hε₂, h2⟩ := share_model Cells.Share.good_oct Cells.octQ_rigid
    (fun e he => dist_octQ he)
  refine ⟨C₁ + C₂, by positivity, min ε₁ ε₂, lt_min hε₁ hε₂, fun K ψ m hK hψ hcard E hE hlen x hx => ?_⟩
  have i1 : C₁*E ≤ (C₁+C₂)*E := by nlinarith
  have i2 : C₂*E ≤ (C₁+C₂)*E := by nlinarith
  rcases hK with hT | ⟨c, hO⟩
  · obtain ⟨g, hg⟩ := hT.exists_model
    have hmem : ∀ i, g (tetQ i) ∈ K := fun i => by
      rw [← Finset.mem_coe, hg]; exact mem_range_self i
    have hS : ((K.image ψ : Finset E3) : Set E3) = range fun i => ψ (g (tetQ i)) := by
      rw [Finset.coe_image, hg, ← range_comp]; rfl
    obtain ⟨i, rfl⟩ : ∃ i, g (tetQ i) = x := by
      rw [← Finset.mem_coe, hg] at hx; exact hx
    have h3 := h1 (fun i => ψ (g (tetQ i))) ⟨g.toIsometryEquiv.trans m, fun j =>
      (hψ _ (hmem j)).trans (min_le_left _ _)⟩ E hE (fun e he => hlen _ (hmem _) _ (hmem _) (by
        rw [g.isometry.dist_eq]; exact Cells.dist_tetQ he)) i
    rw [vol_eq_range hS, hcard, hT.1]
    unfold sv
    rw [share_eq_shareL hS i]
    refine le_trans ?_ (h3.trans i1)
    simp
  · obtain ⟨g, -, hg⟩ := hO.exists_model
    have hmem : ∀ i, g (octQ i) ∈ K := fun i => by
      rw [← Finset.mem_coe, hg]; exact mem_range_self i
    have hS : ((K.image ψ : Finset E3) : Set E3) = range fun i => ψ (g (octQ i)) := by
      rw [Finset.coe_image, hg, ← range_comp]; rfl
    obtain ⟨i, rfl⟩ : ∃ i, g (octQ i) = x := by
      rw [← Finset.mem_coe, hg] at hx; exact hx
    have h3 := h2 (fun i => ψ (g (octQ i))) ⟨g.toIsometryEquiv.trans m, fun j =>
      (hψ _ (hmem j)).trans (min_le_right _ _)⟩ E hE (fun e he => hlen _ (hmem _) _ (hmem _) (by
        rw [g.isometry.dist_eq]; exact dist_octQ he)) i
    rw [vol_eq_range hS, hcard, hO.1]
    unfold sv
    rw [share_eq_shareL hS i]
    refine le_trans ?_ (h3.trans i2)
    simp

/-! ### Ideal cells in index form -/

variable {a : ℤ → ℤ}

theorem bar_injective (ha : IsWord a) : Function.Injective (bar a (1,1)) := fun i k h => by
  have h1 := dq_sq a i k
  unfold dq at h1
  rw [h, dist_self] at h1
  have h2 : (q3 a i k : ℝ) = 0 := by linarith
  exact (q3_eq_zero_iff ha).1 (by exact_mod_cast h2)

theorem dq_oct {i k : Ix} (h : q3 a i k = 6) : dq a i k = √2 := by
  have h1 := dq_sq a i k
  rw [h] at h1
  rw [← sqrt_sq (dq_nonneg a i k), h1]
  norm_num

/-- The image of an ideal cell in index form is a regular cell. -/
theorem ideal_cell (ha : IsWord a) {T : Finset Ix} (hT : idTet a T ∨ idOct a T) :
    Cells.IsTet (T.image (bar a (1,1))) ∨ ∃ c, IsOctAt c (T.image (bar a (1,1))) := by
  have hinj := bar_injective ha
  have hcard : (T.image (bar a (1,1))).card = T.card := Finset.card_image_of_injective _ hinj
  rcases hT with hT | hT
  · left
    refine ⟨by rw [hcard, hT.1], ?_⟩
    intro y hy z hz hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact dq_contact (hT.2 i hi k hk fun h => hne (by rw [h]))
  · right
    have h1 : ∀ i ∈ T, ∃ k ∈ T, k ≠ i ∧ q3 a i k ≠ 3 ∧ ∀ l ∈ T, l ≠ i → l ≠ k → q3 a i l = 3 := by
      intro i hi
      obtain ⟨k, ⟨hk1, hk2, hk3⟩, hk4⟩ := hT.2 i hi
      refine ⟨k, hk1, hk2, hk3, fun l hl hli hlk => ?_⟩
      by_contra h
      exact hlk (hk4 l ⟨hl, hli, h⟩)
    choose! o ho1 ho2 ho3 ho4 using h1
    have hoo : ∀ i ∈ T, o (o i) = i := fun i hi => by
      by_contra h
      have h5 := ho4 (o i) (ho1 i hi) i hi (Ne.symm (ho2 i hi)) (Ne.symm h)
      rw [q3_comm] at h5
      exact ho3 i hi h5
    have hin : ∀ i, Function.invFun (bar a (1,1)) (bar a (1,1) i) = i :=
      Function.leftInverse_invFun hinj
    refine Cells.isOct_of_pairs (by rw [hcard, hT.1])
      (P := fun y => bar a (1,1) (o (Function.invFun (bar a (1,1)) y))) ?_
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    simp only [hin]
    refine ⟨Finset.mem_image_of_mem _ (ho1 i hi), by rw [hoo i hi], ?_, ?_⟩
    · exact dq_oct (((ideal_oct ha i).2 T hT hi).2.2 i hi _ (ho1 i hi) (ho2 i hi).symm
        (ho3 i hi)).1
    · intro z hz h5 h6
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hz
      exact dq_contact (ho4 i hi l hl (fun h => h5 (by rw [h])) fun h => h6 (by rw [h]))

variable {Z : Set E3} {x : E3} {r ε : ℝ} {φ : Ix → E3}

/-- The cells at a regular site come from ideal cells. -/
theorem exists_ideal (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) {S : Finset E3} (hS : S ∈ cellsAt Z x) :
    ∃ T, (idTet a T ∨ idOct a T) ∧ 0 ∈ T ∧ T.image φ = S := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-4)^2 := by rw [q3_self]; push_cast; positivity
  have h1 := h.tet_bijOn hr hε h0
  have h2 := h.oct_bijOn hr hε h0
  rw [h.base] at h1 h2
  rw [mem_cellsAt hZ] at hS
  obtain ⟨hS | hS, hx⟩ := hS
  · obtain ⟨T, hT, he⟩ := h1.surjOn ⟨hS, hx⟩
    exact ⟨T, Or.inl hT.1, hT.2, he⟩
  · obtain ⟨T, hT, he⟩ := h2.surjOn ⟨hS, hx⟩
    exact ⟨T, Or.inr hT.1, hT.2, he⟩

/-- The indices of an ideal cell at the origin are close to the origin. -/
theorem ideal_dom (ha : IsWord a) (hr : 5 ≤ r) {T : Finset Ix} (hT : idTet a T ∨ idOct a T)
    (h0 : 0 ∈ T) : ∀ k ∈ T, (q3 a 0 k : ℝ) ≤ 3*r^2 := by
  intro k hk
  have h1 : dq a 0 k ≤ 2 := by
    rcases hT with h | h
    · linarith [idTet_dq h h0 hk]
    · exact idOct_dq ha h h0 hk
  rw [← dq_le_iff a 0 k (by linarith)]
  linarith

/-- The length error of one edge is at most the total length error of the cell. -/
theorem edge_le_eSum {S : Finset E3} {y z : E3} (hy : y ∈ S) (hz : z ∈ S) (h : Ct Z y z) :
    |dist y z - 1| ≤ eSum Z (fun l => |l - 1|) S := by
  have h' : Ct Z z y := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm]; exact h.2.2.2⟩
  let u : E3 → E3 → ℝ := fun v w => if Ct Z v w then |dist v w - 1| else 0
  have hu : ∀ v w, 0 ≤ u v w := fun v w => by
    simp only [u]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have h1 : u y z ≤ ∑ w ∈ S, u y w := Finset.single_le_sum (fun w _ => hu y w) hz
  have h2 : u z y ≤ ∑ w ∈ S, u z w := Finset.single_le_sum (fun w _ => hu z w) hy
  have h3 : ∑ v ∈ ({y, z} : Finset E3), ∑ w ∈ S, u v w ≤ ∑ v ∈ S, ∑ w ∈ S, u v w :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption)
      fun v _ _ => Finset.sum_nonneg fun w _ => hu v w
  rw [Finset.sum_pair h.2.2.1] at h3
  have h4 : u y z = |dist y z - 1| := ite_eq_left h
  have h5 : u z y = |dist y z - 1| := by simp only [u]; rw [ite_eq_left h', dist_comm]
  unfold eSum
  change _ ≤ (∑ v ∈ S, ∑ w ∈ S, u v w)/2
  linarith

/-- Every cell at a regular site gives nearly the same volume to all its vertices. -/
theorem chart_share : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ε₀ ≤ 1/100 ∧ ∀ (Z : Set E3) (x : E3) (ε : ℝ)
    (a : ℤ → ℤ) (φ : Ix → E3), (Z.Pairwise fun x y => 0.99 ≤ dist x y) → Chart Z x 8 ε a φ →
    ε ≤ ε₀ → ∀ S ∈ cellsAt Z x,
      |sv S x - vol S / S.card| ≤ C*eSum Z (fun l => |l - 1|) S := by
  obtain ⟨C, hC, ε₀, hε₀, h1⟩ := cell_share
  refine ⟨C, hC, min ε₀ (1/100), lt_min hε₀ (by norm_num), min_le_right _ _,
    fun Z x ε a φ hZ h hε S hS => ?_⟩
  have hε' : ε ≤ 1/50 := (hε.trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨T, hT, h0, rfl⟩ := exists_ideal hZ h (by norm_num) hε' hS
  have hdom := ideal_dom (r := 8) h.word (by norm_num) hT h0
  obtain ⟨g, hg⟩ := h.near
  have hinj := bar_injective h.word
  have hin : ∀ i, Function.invFun (bar a (1,1)) (bar a (1,1) i) = i :=
    Function.leftInverse_invFun hinj
  let ψ : E3 → E3 := fun y => φ (Function.invFun (bar a (1,1)) y)
  have hψ : ∀ i, ψ (bar a (1,1) i) = φ i := fun i => by simp only [ψ, hin]
  have hcomp : (T.image (bar a (1,1))).image ψ = T.image φ := by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => hψ i
  have h2 := h1 (T.image (bar a (1,1))) ψ g.symm (ideal_cell h.word hT) (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      rw [hψ]
      have h3 := g.symm.dist_eq (g (φ i)) (bar a (1,1) i)
      rw [g.symm_apply_apply] at h3
      rw [h3]
      exact (hg i (hdom i hi)).trans (hε.trans (min_le_left _ _)))
    (by rw [hcomp, h.card_image hdom, Finset.card_image_of_injective _ hinj])
    (eSum Z (fun l => |l - 1|) (T.image φ)) (by
      unfold eSum
      refine div_nonneg (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_) (by norm_num)
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl)
    (fun y hy z hz hd => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      rw [hψ, hψ]
      refine edge_le_eSum (Finset.mem_image_of_mem φ hi) (Finset.mem_image_of_mem φ hk) ?_
      rw [h.contact_iff hε' (hdom i hi) (hdom k hk)]
      have h3 := dq_sq a i k
      unfold dq at h3
      rw [hd] at h3
      have h4 : (q3 a i k : ℝ) = 3 := by linarith
      exact_mod_cast h4)
    (bar a (1,1) 0) (Finset.mem_image_of_mem _ h0)
  rw [hcomp, hψ, h.base] at h2
  exact h2

/-! ### The Voronoi cell -/

theorem bar_eq_pos (a : ℤ → ℤ) (i : Ix) :
    bar a (1,1) i = Geo.pos (3*i.1 + a i.2.2, 3*i.2.1 + a i.2.2, i.2.2) := by
  have h : hcpH (1,1) = √(2/3) := by unfold hcpH; norm_num
  unfold bar Geo.pos
  rw [h]
  ext j
  fin_cases j <;> simp <;> ring

/-- The letters of a word modulo three. -/
def word3 (a : ℤ → ℤ) (j : ℤ) : ZMod 3 := (a j : ZMod 3)

theorem three_mul_cast (m n : ℤ) : ((3*m + n : ℤ) : ZMod 3) = (n : ZMod 3) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-m, by push_cast; ring⟩

theorem bar_mem (a : ℤ → ℤ) (i : Ix) : bar a (1,1) i ∈ Geo.Bar (word3 a) := by
  rw [bar_eq_pos]
  exact ⟨_, ⟨three_mul_cast _ _, three_mul_cast _ _⟩, rfl⟩

theorem exists_bar {y : E3} (hy : y ∈ Geo.Bar (word3 a)) : ∃ i, bar a (1,1) i = y := by
  obtain ⟨⟨p, q, j⟩, ⟨h1, h2⟩, rfl⟩ := hy
  simp only [word3] at h1 h2
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  refine ⟨(m, n, j), ?_⟩
  rw [bar_eq_pos]
  congr 2
  · push_cast at hm; simp only; linarith
  · congr 1
    push_cast at hn; simp only; linarith

/-- A chart in index form is a chart of the moved sites. -/
theorem chart_achart (h : Chart Z x 8 ε a φ) (hε : ε ≤ 1/100) {g : E3 ≃ᵢ E3}
    (hg : ∀ i, (q3 a 0 i : ℝ) ≤ 3*8^2 → dist (g (φ i)) (bar a (1,1) i) ≤ ε) :
    AChart (g '' Z) (bar a (1,1) 0) 6 ε (word3 a)
      (fun y => g (φ (Function.invFun (bar a (1,1)) y)))
      (Geo.Bar (word3 a) ∩ closedBall (bar a (1,1) 0) (6+1)) := by
  have hin : ∀ i, Function.invFun (bar a (1,1)) (bar a (1,1) i) = i :=
    Function.leftInverse_invFun (bar_injective h.word)
  have h0 := hg 0 (by rw [q3_self]; norm_num)
  rw [h.base] at h0
  have hε0 : 0 ≤ ε := dist_nonneg.trans h0
  have hd : ∀ i, dist (bar a (1,1) i) (bar a (1,1) 0) ≤ 7 → (q3 a 0 i : ℝ) ≤ 3*8^2 := fun i hi => by
    rw [← dq_le_iff a 0 i (by norm_num)]
    unfold dq; rw [dist_comm]; linarith
  refine ⟨fun i he => ?_, bar_mem a 0, subset_rfl, fun y hy => ⟨hy.1, closedBall_subset_closedBall
    (by norm_num) hy.2⟩, ?_, ?_⟩
  · refine h.word i ?_
    simp only [word3] at he
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 he
  · rintro y ⟨hy, hy'⟩
    obtain ⟨i, rfl⟩ := exists_bar hy
    simp only [hin]
    have h1 := hd i (by rw [mem_closedBall] at hy'; linarith)
    exact ⟨mem_image_of_mem g (h.mem i h1), hg i h1⟩
  · rintro w ⟨⟨z, hz, rfl⟩, hw⟩
    rw [mem_closedBall] at hw
    have h1 : dist z x ≤ 8 - 1 := by
      rw [← g.dist_eq]
      have := dist_triangle_right (g z) (g x) (bar a (1,1) 0)
      linarith
    obtain ⟨i, hi, rfl⟩ := h.surj z hz h1
    refine ⟨bar a (1,1) i, ⟨bar_mem a i, ?_⟩, by simp only [hin]⟩
    rw [mem_closedBall]
    have h2 := hg i hi
    have h3 := dist_triangle_left (bar a (1,1) i) (bar a (1,1) 0) (g (φ i))
    linarith

/-- The Voronoi cell of a regular site consists of its shares in the cells at this site. -/
theorem volume_vor (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Chart Z x 8 ε a φ)
    (hε : ε ≤ 1/100) : volume.real (Vor Z x) = ∑ S ∈ cellsAt Z x, sv S x := by
  have hε' : ε ≤ 1/50 := hε.trans (by norm_num)
  obtain ⟨g, hg⟩ := h.near
  have hinj := bar_injective h.word
  have hin : ∀ i, Function.invFun (bar a (1,1)) (bar a (1,1) i) = i :=
    Function.leftInverse_invFun hinj
  have hA := chart_achart h hε hg
  have h1 := Cells.volume_vor_eq_sum hA le_rfl hε (bar_mem a 0) (by rw [dist_self]; norm_num)
  simp only [hin, h.base] at h1
  have h2 : Vor (g '' Z) (g x) = g '' Vor Z x := by
    ext z
    constructor
    · intro hz
      refine ⟨g.symm z, fun y hy => ?_, g.apply_symm_apply z⟩
      have h3 := hz (g y) (mem_image_of_mem g hy)
      rw [← g.apply_symm_apply z, g.dist_eq, g.dist_eq] at h3
      exact h3
    · rintro ⟨y, hy, rfl⟩ w ⟨v, hv, rfl⟩
      rw [g.dist_eq, g.dist_eq]
      exact hy v hv
  rw [h2, volume_image] at h1
  rw [h1]
  -- both families are indexed by the ideal cells at the origin
  have hfin : {T : Finset Ix | (idTet a T ∨ idOct a T) ∧ 0 ∈ T}.Finite := by
    refine Set.Finite.subset ((Set.finite_of_ncard_ne_zero (s := {S | idTet a S ∧ 0 ∈ S})
      (by rw [(ideal_tet h.word 0).1]; norm_num)).union (Set.finite_of_ncard_ne_zero
        (s := {S | idOct a S ∧ 0 ∈ S}) (by rw [(ideal_oct h.word 0).1]; norm_num))) ?_
    rintro T ⟨h3 | h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
  have hcard : hfin.toFinset.card = 14 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    have h3 : {T : Finset Ix | (idTet a T ∨ idOct a T) ∧ 0 ∈ T}
        = {S | idTet a S ∧ 0 ∈ S} ∪ {S | idOct a S ∧ 0 ∈ S} := by
      ext T; simp only [mem_ofPred_eq, mem_union]; tauto
    have h4 : Disjoint {S : Finset Ix | idTet a S ∧ 0 ∈ S} {S | idOct a S ∧ 0 ∈ S} := by
      rw [Set.disjoint_left]
      rintro T ⟨h4, -⟩ ⟨h5, -⟩
      have := h4.1.symm.trans h5.1
      norm_num at this
    rw [h3, Set.ncard_union_eq h4
      (Set.finite_of_ncard_ne_zero (by rw [(ideal_tet h.word 0).1]; norm_num))
      (Set.finite_of_ncard_ne_zero (by rw [(ideal_oct h.word 0).1]; norm_num)),
      (ideal_tet h.word 0).1, (ideal_oct h.word 0).1]
  have hmem : ∀ T, T ∈ hfin.toFinset ↔ (idTet a T ∨ idOct a T) ∧ 0 ∈ T := fun T =>
    hfin.mem_toFinset
  set F := (Cells.finite_cells_at hA.adj (bar_mem a 0)).toFinset with hF
  have hFmem : ∀ C, C ∈ F ↔ C ∈ Cells.cells (Geo.Bar (word3 a)) ∧ bar a (1,1) 0 ∈ C := fun C =>
    (Cells.finite_cells_at hA.adj (bar_mem a 0)).mem_toFinset
  have hFcard : F.card = 14 := by
    rw [hF, ← Set.ncard_eq_toFinset_card _ (Cells.finite_cells_at hA.adj (bar_mem a 0)),
      Cells.ncard_cells_at hA.adj (bar_mem a 0)]
  have hmaps : ∀ T ∈ hfin.toFinset, T.image (bar a (1,1)) ∈ F := fun T hT => by
    rw [hmem] at hT
    rw [hFmem]
    refine ⟨⟨?_, ideal_cell h.word hT.1⟩, Finset.mem_image_of_mem _ hT.2⟩
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact bar_mem a i
  have hinjT : InjOn (fun T : Finset Ix => T.image (bar a (1,1))) hfin.toFinset := fun T _ T' _ he =>
    Finset.image_injective hinj he
  have hsurj : SurjOn (fun T : Finset Ix => T.image (bar a (1,1))) hfin.toFinset F :=
    Finset.surjOn_of_injOn_of_card_le _ hmaps hinjT (by rw [hcard, hFcard])
  have h0' : (q3 a 0 0 : ℝ) ≤ 3*(8-4)^2 := by rw [q3_self]; norm_num
  have ht := h.tet_bijOn (by norm_num) hε' h0'
  have ho := h.oct_bijOn (by norm_num) hε' h0'
  rw [h.base] at ht ho
  calc _ = ∑ T ∈ hfin.toFinset, sv (T.image φ) x := by
        refine (Finset.sum_nbij (fun T : Finset Ix => T.image (bar a (1,1))) hmaps hinjT hsurj
          fun T hT => ?_).symm
        rw [hmem] at hT
        have h3 : share (fun y => g (φ (Function.invFun (bar a (1,1)) y))) (T.image (bar a (1,1)))
            (bar a (1,1) 0) = g '' share id (T.image φ) x := by
          have e1 : (fun y => g (φ (Function.invFun (bar a (1,1)) y))) ''
              ((T.image (bar a (1,1)) : Finset E3) : Set E3) = g '' ((T.image φ : Finset E3) : Set E3) := by
            rw [Finset.coe_image, Finset.coe_image, image_image, image_image]
            exact image_congr fun i _ => by rw [hin]
          ext z
          unfold share act
          rw [e1, image_id, ← image_hull]
          simp only [mem_ofPred_eq, Finset.forall_mem_image, hin, id, h.base]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, h4⟩
            exact ⟨y, ⟨hy, fun i hi => by have := h4 hi; rwa [g.dist_eq, g.dist_eq] at this⟩, rfl⟩
          · rintro ⟨y, ⟨hy, h4⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, fun i hi => by rw [g.dist_eq, g.dist_eq]; exact h4 hi⟩
        unfold sv
        rw [h3, volume_image]
    _ = _ := by
        refine Finset.sum_nbij (fun T : Finset Ix => T.image φ) ?_ ?_ ?_ fun _ _ => rfl
        · intro T hT
          rw [hmem] at hT
          rw [mem_cellsAt hZ]
          obtain ⟨hT | hT, h4⟩ := hT
          · have := ht.mapsTo ⟨hT, h4⟩; exact ⟨Or.inl this.1, this.2⟩
          · have := ho.mapsTo ⟨hT, h4⟩; exact ⟨Or.inr this.1, this.2⟩
        · intro T hT T' hT' he
          rw [Finset.mem_coe, hmem] at hT hT'
          exact h.image_inj (ideal_dom h.word (by norm_num) hT.1 hT.2)
            (ideal_dom h.word (by norm_num) hT'.1 hT'.2) he
        · intro S hS
          obtain ⟨T, hT, h4, he⟩ := exists_ideal hZ h (by norm_num) hε' (Finset.mem_coe.1 hS)
          exact ⟨T, by rw [Finset.mem_coe, hmem]; exact ⟨hT, h4⟩, he⟩

/-- The shares of a cell add up to its volume. -/
theorem sum_sv {S : Finset E3} (h : S.Nonempty) : ∑ x ∈ S, sv S x = vol S := by
  have h1 := Cells.sum_volume_share (φ := id) h (injOn_id _)
  unfold act at h1
  rw [image_id] at h1
  exact h1

/-- Shares are invariant under translations. -/
theorem sv_sh (l : E3) (S : Finset E3) (x : E3) : sv (sh l S) (l + x) = sv S x := by
  have h : share id (sh l S) (l + x) = (IsometryEquiv.addLeft l) '' share id S x := by
    have e1 : ((sh l S : Finset E3) : Set E3) = (IsometryEquiv.addLeft l) '' (S : Set E3) := by
      unfold sh; rw [Finset.coe_map]; rfl
    ext z
    unfold share act
    rw [image_id, image_id, e1, ← image_hull]
    simp only [mem_ofPred_eq, id, forall_sh]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h4⟩
      refine ⟨y, ⟨hy, fun w hw => ?_⟩, rfl⟩
      have := h4 w hw
      simpa using this
    · rintro ⟨y, ⟨hy, h4⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun w hw => ?_⟩
      simpa using h4 w hw
  unfold sv
  rw [h, volume_image]

theorem vol_sh (l : E3) (S : Finset E3) : vol (sh l S) = vol S := by
  have e1 : ((sh l S : Finset E3) : Set E3) = (IsometryEquiv.addLeft l) '' (S : Set E3) := by
    unfold sh; rw [Finset.coe_map]; rfl
  unfold vol
  rw [e1, ← image_hull, volume_image]

end Crystal.Patch
