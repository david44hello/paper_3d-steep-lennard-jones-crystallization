-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Quad
import Mathlib

/-!
# The local lower bound for the weight

On an accurate patch the score is at most the sum of the compressions of the eight tetrahedra at
the center. Every contact is an edge of one of them, so the weight is bounded below by a multiple
of the excess lengths of the contacts.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module MeasureTheory Filter Topology
open scoped Classical

/-! ### The score of one triangle -/

theorem pt_pos : 0 < pt := by
  obtain ⟨low, high⟩ := root_two_bounds
  have square : (Real.sqrt 2 / 5) ^ 2 = 2 / 25 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have twice := Real.two_mul_arctan (x := Real.sqrt 2 / 5) (by linarith only [low])
    (by linarith only [high])
  have root : (Real.sqrt 3)⁻¹ < 2 * (Real.sqrt 2 / 5) / (1 - (Real.sqrt 2 / 5) ^ 2) := by
    have three : (17 / 10 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have small : (Real.sqrt 3)⁻¹ < (17 / 10 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) three
    rw [square]
    refine small.trans ?_
    rw [lt_div_iff₀ (by norm_num)]
    linarith only [low]
  have bound := Real.arctan_strictMono root
  rw [Real.arctan_inv_sqrt_three, ← twice] at bound
  unfold pt
  linarith only [bound]

/-- Bounds for the six edges bound all distances between four points. -/
theorem four_dist {v p q r : Point} {t : ℝ} (ht : 0 ≤ t) (hp : dist p v ≤ t) (hq : dist q v ≤ t)
    (hr : dist r v ≤ t) (pq : dist p q ≤ t) (qr : dist q r ≤ t) (rp : dist r p ≤ t) :
    ∀ x ∈ ({v, p, q, r} : Finset Point), ∀ w ∈ ({v, p, q, r} : Finset Point), dist x w ≤ t := by
  have self (x : Point) : dist x x ≤ t := (dist_self x).trans_le ht
  have swap {x w : Point} (h : dist x w ≤ t) : dist w x ≤ t := (dist_comm w x).trans_le h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨⟨self v, swap hp, swap hq, swap hr⟩, ⟨hp, self p, pq, swap rp⟩,
    ⟨hq, swap pq, self q, qr⟩, ⟨hr, rp, swap qr, self r⟩⟩

/-- The excess of the edges from the center to the vertices labelled by `F`. -/
def stretch (y : Geo.Z3 → Point) (v : Point) (F : Finset Geo.Z3) : ℝ :=
  ∑ a ∈ F, (dist (y a) v - 2)

section
variable {M : Set Point} {v : Point} {τ : ℝ} {e e' : ℤ} {y : Geo.Z3 → Point}
  (frame : Frame M v τ e e' y)
include frame

theorem Frame.stretch_nonneg (pack : Packing M) {a : Geo.Z3} (ha : a ∈ Geo.Star e e') :
    0 ≤ dist (y a) v - 2 := by
  have mem := frame.mem a (star_mem_shell ha)
  exact sub_nonneg.mpr (not_lt.mp fun lt => mem.2 (pack _ mem.1 _ frame.center lt))

/-- The score of a triangular region. -/
theorem Frame.score_le (sat : Saturated M) (inside : SimplexCells) (hτ : τ ≤ 1 / 2)
    (small : ∀ y : Fin 6 → ℝ, (∀ k, 2 ≤ y k ∧ y k ≤ 2 + τ) →
      ∀ v p q r : Point, edges v p q r = y → circum {v, p, q, r} < 1.41)
    {c : ℝ} (hc : 0 < c)
    (linear : ∀ S : Finset Point, S.card = 4 → ↑S ⊆ M → (∀ x ∈ S, ∀ w ∈ S, dist x w ≤ 2 + τ) →
      compression S ≤ pt - c * ∑ x ∈ S, ∑ w ∈ S.erase x, (dist x w - 2))
    {R : Set Sphere} (region : (index M).region id v R)
    (triangular : (index M).triangular id v R) :
    ∃ F ∈ triangles e e', R = spanned y v F ∧
      (index M).regionScore id v R ≤ pt - c * stretch y v F := by
  obtain ⟨p, q, r, B, m, corner, rfl⟩ := frame.triangular hτ region triangular
  refine ⟨{p, q, r}, m.mem, corner.closedTri_eq m, ?_⟩
  have sp := star_mem_shell m.ha
  have sq := star_mem_shell m.hb
  have sr := star_mem_shell m.hc
  have mp := frame.mem p sp
  have mq := frame.mem q sq
  have mr := frame.mem r sr
  have pq : y p ≠ y q := fun h => ne_of_N m.ab (frame.inj sp sq h)
  have qr : y q ≠ y r := fun h => ne_of_N m.bc (frame.inj sq sr h)
  have rp : y r ≠ y p := fun h => ne_of_N m.ca (frame.inj sr sp h)
  have card : ({v, y p, y q, y r} : Finset Point).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [mp.2.symm, mq.2.symm, mr.2.symm]),
      Finset.card_eq_three.mpr ⟨_, _, _, pq, rp.symm, qr, rfl⟩]
  have hτ₀ : 0 ≤ τ := by
    have := frame.stretch_nonneg sat.1 m.ha
    linarith only [this, frame.star p m.ha]
  have sub : ↑({v, y p, y q, y r} : Finset Point) ⊆ M := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact frame.center
    · exact mp.1
    · exact mq.1
    · exact mr.1
  have high : ∀ x ∈ ({v, y p, y q, y r} : Finset Point), ∀ w ∈ ({v, y p, y q, y r} : Finset Point),
      dist x w ≤ 2 + τ :=
    four_dist (by linarith only [hτ₀]) (frame.star p m.ha) (frame.star q m.hb)
      (frame.star r m.hc) (frame.near p m.ha q m.hb m.ab) (frame.near q m.hb r m.hc m.bc)
      (frame.near r m.hc p m.ha m.ca)
  have low : ∀ x ∈ ({v, y p, y q, y r} : Finset Point), ∀ w ∈ ({v, y p, y q, y r} : Finset Point),
      x ≠ w → 2 ≤ dist x w := fun x hx w hw ne =>
    not_lt.mp fun lt => ne (sat.1 x (sub hx) w (sub hw) lt)
  have quasi : Quasi M {v, y p, y q, y r} := ⟨sub, fun x hx w hw => (high x hx w hw).trans (by
    unfold t₀
    linarith only [hτ])⟩
  have box := edges_mem card low high
  have main := region_le corner.zero corner.one corner.two sat inside card quasi
    (small _ box _ _ _ _ rfl) fun S hS hv cone => frame.sole corner hS hv cone
  have bound := linear _ card sub high
  rw [pair_sum card, total_apply] at bound
  have edge (k : Fin 6) : 0 ≤ (edges v (y p) (y q) (y r) - two) k := sub_nonneg.mpr (box k).1
  have three : stretch y v {p, q, r} = (edges v (y p) (y q) (y r) - two) 0 +
      (edges v (y p) (y q) (y r) - two) 1 + (edges v (y p) (y q) (y r) - two) 2 := by
    unfold stretch
    rw [Finset.sum_insert (by simp [ne_of_N m.ab, (ne_of_N m.ca).symm]),
      Finset.sum_pair (ne_of_N m.bc)]
    simp only [edges, two, Pi.sub_apply, Matrix.cons_val, dist_comm v]
    ring
  refine main.trans (bound.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hc.le) _))
  rw [three]
  linarith only [edge 0, edge 1, edge 2, edge 3, edge 4, edge 5]

/-! ### The sum over the regions -/

/-- The total excess of the triangles contains the excess of every contact. -/
theorem Frame.stretch_sum (pack : Packing M) :
    stretch y v (Geo.Star e e') ≤ ∑ F ∈ triangles e e', stretch y v F := by
  have nonneg {a : Geo.Z3} (ha : a ∈ Geo.Star e e') := frame.stretch_nonneg pack ha
  have sub {F : Finset Geo.Z3} (hF : F ∈ triangles e e') : F ⊆ Geo.Star e e' :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).1
  have extend : ∑ F ∈ triangles e e', stretch y v F =
      ∑ F ∈ triangles e e', ∑ a ∈ Geo.Star e e', if a ∈ F then dist (y a) v - 2 else 0 := by
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub hF)]
    rfl
  rw [extend, Finset.sum_comm]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨F, hF, mem⟩ := triangles_cover e frame.up e' frame.dn a ha
  have := Finset.single_le_sum (s := triangles e e')
    (f := fun F => if a ∈ F then dist (y a) v - 2 else 0)
    (fun F _ => by split_ifs; exacts [nonneg ha, le_rfl]) hF
  simpa only [mem, ↓reduceIte] using this

/-- The score is at most eight points minus a multiple of the excess of the contacts. -/
theorem Frame.total_le (sat : Saturated M) (sum : RegionSum) (bound : QuadBound)
    (hτ : τ ≤ 1 / 2) {c : ℝ} (hc : 0 < c) (tiny : c * (3 * τ) ≤ pt)
    (local_le : ∀ R, (index M).region id v R → (index M).triangular id v R →
      ∃ F ∈ triangles e e', R = spanned y v F ∧
        (index M).regionScore id v R ≤ pt - c * stretch y v F) :
    packingScore M v ≤ 8 * pt - c * stretch y v (Geo.Star e e') := by
  set s := (index M).regionScore id v with hs
  have nonneg : ∀ F ∈ triangles e e', 0 ≤ pt - c * stretch y v F := by
    intro F hF
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1
    have : stretch y v F ≤ F.card • τ := Finset.sum_le_card_nsmul _ _ _ fun a ha => by
      linarith only [frame.star a (sub ha)]
    rw [card, nsmul_eq_mul] at this
    push_cast at this
    have := mul_le_mul_of_nonneg_left this hc.le
    linarith only [this, tiny]
  have total : ∑ F ∈ triangles e e', (pt - c * stretch y v F) ≤
      8 * pt - c * stretch y v (Geo.Star e e') := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_triangles e frame.up e' frame.dn,
      ← Finset.mul_sum, nsmul_eq_mul]
    push_cast
    have := mul_le_mul_of_nonneg_left (frame.stretch_sum sat.1) hc.le
    linarith only [this]
  refine le_trans ?_ total
  rw [sum M sat v frame.center]
  by_cases fin : ({R | (index M).region id v R} ∩ Function.support s).Finite
  swap
  · rw [finsum_mem_eq_zero_of_infinite fin]
    exact Finset.sum_nonneg nonneg
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ fin,
    ← Finset.sum_filter_add_sum_filter_not _ fun R => (index M).triangular id v R]
  have others : ∑ R ∈ fin.toFinset with ¬ (index M).triangular id v R, s R ≤ 0 := by
    refine Finset.sum_nonpos fun R hR => ?_
    obtain ⟨hR, not⟩ := Finset.mem_filter.mp hR
    have region := (fin.mem_toFinset.mp hR).1
    exact bound M sat v frame.center R region (frame.quadrilateral hτ region not)
  have labels : ∀ R ∈ fin.toFinset.filter fun R => (index M).triangular id v R,
      ∃ F ∈ triangles e e', R = spanned y v F ∧ s R ≤ pt - c * stretch y v F := by
    intro R hR
    obtain ⟨hR, tri⟩ := Finset.mem_filter.mp hR
    exact local_le R (fin.mem_toFinset.mp hR).1 tri
  choose! G hG eq le using labels
  have main : ∑ R ∈ fin.toFinset with (index M).triangular id v R, s R ≤
      ∑ F ∈ triangles e e', (pt - c * stretch y v F) := by
    refine (Finset.sum_le_sum le).trans ?_
    rw [← Finset.sum_image (g := G) (f := fun F => pt - c * stretch y v F)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun F hF _ => nonneg F hF
      intro F hF
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hF
      exact hG R hR
    · intro R hR R' hR' same
      rw [eq R hR, eq R' hR', same]
  linarith only [main, others]

end

/-! ### The bound for the weight -/

/-- The contacts of `i` are the vertices labelled by the star. -/
theorem spokes_le {Λ : Set Point} {i : Point} {τ : ℝ} {e e' : ℤ} {y : Geo.Z3 → Point}
    (pack : Packing (double Λ)) (frame : Frame (double Λ) ((2 : ℝ) • i) τ e e' y) :
    2 * ∑ᶠ j ∈ spokes Λ i, (dist j i - 1) ≤ stretch y ((2 : ℝ) • i) (Geo.Star e e') := by
  have fin : (spokes Λ i).Finite :=
    (ball_finite pack i (11 / 10)).subset fun w hw => ⟨hw.1, hw.2.2⟩
  have halves := smul_right_injective Point (two_ne_zero' ℝ)
  have double_dist (x x' : Point) : dist ((2 : ℝ) • x) ((2 : ℝ) • x') = 2 * dist x x' := by
    rw [dist_smul₀, Real.norm_ofNat]
  have inj : Set.InjOn y (Geo.Star e e') := fun a ha b hb =>
    frame.inj (star_mem_shell ha) (star_mem_shell hb)
  unfold stretch
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum,
    ← Finset.sum_image (g := y) (f := fun x => dist x ((2 : ℝ) • i) - 2) inj]
  have move : ∑ j ∈ fin.toFinset, 2 * (dist j i - 1) =
      ∑ x ∈ fin.toFinset.image fun j => (2 : ℝ) • j, (dist x ((2 : ℝ) • i) - 2) := by
    rw [Finset.sum_image halves.injOn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [double_dist]
    ring
  rw [move]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hj, ne, near⟩ := fin.mem_toFinset.mp hj
    obtain ⟨a, ha, eq⟩ := frame.label ⟨j, hj, rfl⟩ (fun h => ne (halves h)) (by
      rw [double_dist]
      unfold t₀
      linarith only [near])
    exact Finset.mem_image.mpr ⟨a, ha, eq⟩
  · intro x hx _
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact frame.stretch_nonneg pack ha

/-- Equation (5.3). -/
theorem radial_bound (ang : SolidAngle) (bal : TransferBalance) (sum : RegionSum)
    (quad : QuadBound) (inside : SimplexCells) :
    ∃ r ε c : ℝ, 0 < r ∧ 0 < ε ∧ 0 < c ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      c * ∑ᶠ j ∈ spokes Λ i, (dist j i - 1) ≤ weight Λ i := by
  obtain ⟨τ₁, c, hτ₁, hc, linear⟩ := compression_bound ang bal
  obtain ⟨τ₂, hτ₂, small⟩ := box_of_near circum_near
  have hp := pt_pos
  have hd := δoct_pos
  set τ := min (min τ₁ τ₂) (min (1 / 2) (pt / (3 * c))) with hτ
  have pos : 0 < τ := lt_min (lt_min hτ₁ hτ₂) (lt_min (by norm_num) (by positivity))
  have m₁ : τ ≤ τ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : τ ≤ τ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m₃ : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m₄ : τ ≤ pt / (3 * c) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hε, exists_frame⟩ := frame_exists pos
  refine ⟨2, ε, c / (16 * δoct), two_pos, hε, by positivity, fun Λ sat i hi acc => ?_⟩
  obtain ⟨e, e', y, frame⟩ := exists_frame Λ sat i hi acc
  have tiny : c * (3 * τ) ≤ pt := by
    rw [le_div_iff₀ (by positivity)] at m₄
    linarith only [m₄]
  have score := frame.total_le sat sum quad m₃ hc tiny fun R hR tri =>
    frame.score_le sat inside m₃
      (fun y box => small y fun k => ⟨(box k).1, (box k).2.trans (by linarith only [m₂])⟩) hc
      (fun S card sub high => linear _ sat S card sub fun x hx w hw =>
        (high x hx w hw).trans (by linarith only [m₁])) hR tri
  have contacts := mul_le_mul_of_nonneg_left (spokes_le sat.1 frame) hc.le
  rw [weight_eq, le_div_iff₀ (by positivity)]
  have cancel : c / (16 * δoct) * (∑ᶠ j ∈ spokes Λ i, (dist j i - 1)) * (32 * δoct) =
      c * (2 * ∑ᶠ j ∈ spokes Λ i, (dist j i - 1)) := by
    field_simp
    ring
  rw [cancel]
  linarith only [score, contacts]

end Crystal.Volume
