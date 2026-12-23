-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.VolumeSums
import Mathlib

/-!
# The volume balance for one layer

The balance of Lemma 5.2 is summed over all sites outside a given set. Inner transfers cancel,
and the transfers across the boundary are bounded by the weights in a collar.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Sums
open MeasureTheory Tiling Hales Volume
open scoped Classical Pointwise

theorem le_finsum_mem {S : Set Point} (fin : S.Finite) {g : Point → ℝ} (nn : ∀ y ∈ S, 0 ≤ g y)
    {y : Point} (hy : y ∈ S) : g y ≤ ∑ᶠ z ∈ S, g z := by
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  exact Finset.single_le_sum (fun z hz => nn z (fin.mem_toFinset.mp hz)) (fin.mem_toFinset.mpr hy)

theorem finsum_mem_nn {S : Set Point} {g : Point → ℝ} (nn : ∀ y ∈ S, 0 ≤ g y) :
    0 ≤ ∑ᶠ z ∈ S, g z := finsum_nonneg fun y => finsum_nonneg fun hy => nn y hy

/-! ### Periods -/

theorem image_sites (U : Periodic) {v : Point} (hv : v ∈ L U) : (· + v) '' U.sites = U.sites := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (sites_inv U v hv y).mpr hy
  · intro hx
    refine ⟨x - v, (sites_inv U v hv _).mp ?_, sub_add_cancel x v⟩
    rwa [sub_add_cancel]

theorem weight_inv (U : Periodic) : Inv U (weight U.sites) := by
  intro v hv x
  have h := (translate U.sites v x x).1
  rwa [image_sites U hv] at h

theorem flux_inv (U : Periodic) {v : Point} (hv : v ∈ L U) (x y : Point) :
    flux U.sites (x + v) (y + v) = flux U.sites x y := by
  have h := (translate U.sites v x y).2.1
  rwa [image_sites U hv] at h

theorem ordinary_inv (U : Periodic) {v : Point} (hv : v ∈ L U) (x : Point) :
    ordinary U.sites (x + v) = (· + v) '' ordinary U.sites x := by
  have h := (translate U.sites v x x).2.2
  rwa [image_sites U hv] at h

theorem ordinary_total {U : Periodic} (sat : Saturated (double U.sites)) :
    tot U U.sites (fun x => volume.real (ordinary U.sites x)) = U.cellVolume := by
  obtain ⟨part, meas, small⟩ := ordinary_partition sat
  rw [← tile part meas (fun v hv i => ordinary_inv U hv i) fun i hi =>
    measure_ne_top_of_subset (small i hi) measure_closedBall_lt_top.ne]
  exact Finset.sum_congr rfl fun x hx => ite_eq_left (Copies.rep hx)

/-! ### The balance outside a set -/

/-- The sum of the balance over the sites outside `G`. The transfers into `G` are bounded by the
weights in the collar `B`. -/
theorem balance {U : Periodic} (sat : Saturated (double U.sites)) (bal : TransferBalance)
    {G B : Set Point} (sG : G ⊆ U.sites) (iG : InvSet U G) (sB : B ⊆ U.sites) (iB : InvSet U B)
    (nn : ∀ x ∈ U.sites, 0 ≤ weight U.sites x) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (cross : ∀ h ∈ G, ∀ x ∈ U.sites \ G, flux U.sites h x ≠ 0 →
      ∑ᶠ y ∈ U.sites, |flux U.sites h y| ≤
          C * ∑ᶠ z ∈ {z | z ∈ U.sites ∧ dist z h ≤ ρ}, weight U.sites z ∧
        ∀ z ∈ U.sites, dist z h ≤ ρ → z ∈ B) :
    1 / Real.sqrt 2 * tot U (U.sites \ G) (fun _ => 1) + tot U (U.sites \ G) (weight U.sites) -
        C * ((2 * ρ + 1) ^ 3 * tot U B (weight U.sites)) ≤
      tot U (U.sites \ G) (fun x => volume.real (ordinary U.sites x)) := by
  have sep := of_double sat
  have iH := (sites_inv U).diff iG
  have range {x y : Point} (h : flux U.sites x y ≠ 0) : dist x y ≤ 3 :=
    not_lt.mp fun far => h (flux_range sat far)
  let a : Point → Point → ℝ := fun x y =>
    if x ∈ U.sites \ G ∧ y ∈ U.sites \ G then flux U.sites x y else 0
  let b : Point → Point → ℝ := fun x y =>
    if x ∈ U.sites \ G ∧ y ∈ G then flux U.sites x y else 0
  have ne_a {x y : Point} (h : a x y ≠ 0) :
      (x ∈ U.sites \ G ∧ y ∈ U.sites \ G) ∧ flux U.sites x y ≠ 0 := by
    by_cases c : x ∈ U.sites \ G ∧ y ∈ U.sites \ G
    · exact ⟨c, by simpa only [a, ite_eq_left c] using h⟩
    · exact absurd (ite_eq_right c) h
  have ne_b {x y : Point} (h : b x y ≠ 0) :
      (x ∈ U.sites \ G ∧ y ∈ G) ∧ flux U.sites x y ≠ 0 := by
    by_cases c : x ∈ U.sites \ G ∧ y ∈ G
    · exact ⟨c, by simpa only [b, ite_eq_left c] using h⟩
    · exact absurd (ite_eq_right c) h
  have sa : ∀ x y, a x y ≠ 0 → x ∈ U.sites ∧ y ∈ U.sites ∧ dist x y ≤ 3 := fun x y h =>
    ⟨(ne_a h).1.1.1, (ne_a h).1.2.1, range (ne_a h).2⟩
  have sb : ∀ x y, b x y ≠ 0 → x ∈ U.sites ∧ y ∈ U.sites ∧ dist x y ≤ 3 := fun x y h =>
    ⟨(ne_b h).1.1.1, sG (ne_b h).1.2, range (ne_b h).2⟩
  have ia : ∀ v ∈ L U, ∀ x y, a (x + v) (y + v) = a x y := fun v hv x y => by
    simp only [a, iH v hv x, iH v hv y, flux_inv U hv]
  have ib : ∀ v ∈ L U, ∀ x y, b (x + v) (y + v) = b x y := fun v hv x y => by
    simp only [b, iH v hv x, iG v hv y, flux_inv U hv]
  have inner : ∑ x ∈ U.reps, ∑ᶠ y, a x y = 0 := by
    refine cancel sep ia sa fun x y => ?_
    simp only [a]
    by_cases c : x ∈ U.sites \ G ∧ y ∈ U.sites \ G
    · rw [ite_eq_left c, ite_eq_left c.symm]
      exact flux_antisymm _ _ _
    · rw [ite_eq_right c, ite_eq_right fun c' => c c'.symm, neg_zero]
  have fin3 (x : Point) : {y | y ∈ U.sites ∧ dist x y ≤ 3}.Finite := by
    simpa only [dist_comm x] using ball_finite sep 3 x
  have split (x : Point) (hx : x ∈ U.sites \ G) :
      ∑ᶠ y ∈ U.sites, flux U.sites x y = ∑ᶠ y, a x y + ∑ᶠ y, b x y := by
    rw [← finsum_add_distrib ((fin3 x).subset fun y h => (sa x y h).2)
      ((fin3 x).subset fun y h => (sb x y h).2), finsum_mem_def]
    refine finsum_congr fun y => ?_
    simp only [a, b, hx, true_and, Set.indicator]
    by_cases hy : y ∈ G
    · simp [hy, sG hy]
    · by_cases hy' : y ∈ U.sites <;> simp [hy, hy']
  have outer : ∑ x ∈ U.reps, ∑ᶠ y, b x y ≤ C * ((2 * ρ + 1) ^ 3 * tot U B (weight U.sites)) := by
    rw [transport sep ib sb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (spread sep iG iB sG sB (weight_inv U)
      (fun x hx => nn x (sB hx)) hρ) hC)
    rw [tot, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases some : ∃ x, b x y ≠ 0
    · obtain ⟨x, hx⟩ := some
      obtain ⟨⟨hx, hy⟩, ne⟩ := ne_b hx
      obtain ⟨bound, collar⟩ := cross y hy x hx fun h => ne (by
        rw [flux_antisymm, h, neg_zero])
      rw [ite_eq_left hy]
      have e : {z | z ∈ B ∧ dist z y ≤ ρ} = {z | z ∈ U.sites ∧ dist z y ≤ ρ} := by
        ext z
        exact ⟨fun h => ⟨sB h.1, h.2⟩, fun h => ⟨collar z h.1 h.2, h.2⟩⟩
      rw [e]
      refine le_trans ?_ bound
      rw [finsum_mem_def]
      refine finsum_le_finsum ((ball_finite sep 3 y).subset fun z h => ?_)
        ((fin3 y).subset fun z h => ?_) fun z => ?_
      · exact ⟨(sb z y h).1, (sb z y h).2.2⟩
      · have hz : z ∈ U.sites := by
          by_contra not
          exact h (Set.indicator_of_notMem not _)
        refine ⟨hz, range fun h0 => h ?_⟩
        rw [Set.indicator_of_mem hz, h0, abs_zero]
      · by_cases c : z ∈ U.sites \ G ∧ y ∈ G
        · simp only [b, ite_eq_left c, Set.indicator_of_mem c.1.1]
          rw [flux_antisymm]
          exact neg_le_abs _
        · simp only [b, ite_eq_right c]
          exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) z
    · push Not at some
      rw [finsum_congr some, finsum_zero]
      split_ifs
      · exact mul_nonneg hC (finsum_mem_nn fun z hz => nn z (sB hz.1))
      · rw [mul_zero]
  have sum : tot U (U.sites \ G) (fun x => volume.real (ordinary U.sites x)) =
      1 / Real.sqrt 2 * tot U (U.sites \ G) (fun _ => 1) +
        tot U (U.sites \ G) (weight U.sites) -
        (∑ x ∈ U.reps, ∑ᶠ y, a x y + ∑ x ∈ U.reps, ∑ᶠ y, b x y) := by
    rw [← tot_mul, ← tot_add, tot, tot, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U.sites \ G
    · rw [ite_eq_left hx, ite_eq_left hx, flux_balance sat bal hx.1, split x hx]
      ring
    · have za (y : Point) : a x y = 0 := ite_eq_right fun c => hx c.1
      have zb (y : Point) : b x y = 0 := ite_eq_right fun c => hx c.1
      rw [ite_eq_right hx, ite_eq_right hx, finsum_congr za, finsum_congr zb, finsum_zero]
      ring
  rw [sum, inner]
  linarith only [outer]

/-! ### Neighborhoods of the deficient sites -/

/-- The points of `S` within distance `r` of `D`. -/
def around (S D : Set Point) (r : ℝ) : Set Point := {x | x ∈ S ∧ ∃ d ∈ D, dist x d ≤ r}

theorem around_mono {S D : Set Point} {r r' : ℝ} (h : r ≤ r') : around S D r ⊆ around S D r' :=
  fun _ hx => ⟨hx.1, hx.2.imp fun _ hd => ⟨hd.1, hd.2.trans h⟩⟩

theorem around_move {S D : Set Point} {r t : ℝ} {x y : Point} (hx : x ∈ around S D r)
    (hy : y ∈ S) (h : dist y x ≤ t) : y ∈ around S D (r + t) := by
  obtain ⟨-, d, hd, near⟩ := hx
  exact ⟨hy, d, hd, by linarith only [dist_triangle y x d, h, near]⟩

theorem around_inv {U : Periodic} {S D : Set Point} (hS : InvSet U S) (hD : InvSet U D) (r : ℝ) :
    InvSet U (around S D r) := by
  intro v hv x
  refine and_congr (hS v hv x) ⟨?_, ?_⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d - v, (hD v hv _).mp (by rwa [sub_add_cancel]), ?_⟩
    rwa [← dist_add_right _ _ v, sub_add_cancel]
  · rintro ⟨d, hd, h⟩
    exact ⟨d + v, (hD v hv d).mpr hd, by rwa [dist_add_right]⟩

theorem one_inv (U : Periodic) : Inv U fun _ => 1 := fun _ _ _ => rfl

/-- The number of sites near `D`. -/
theorem around_count {U : Periodic} (sep : Separated U.sites) {S D : Set Point}
    (hS : InvSet U S) (hD : InvSet U D) (sS : S ⊆ U.sites) (sD : D ⊆ U.sites) {r : ℝ}
    (hr : 0 ≤ r) :
    tot U (around S D r) (fun _ => 1) ≤ (2 * r + 1) ^ 3 * tot U D (fun _ => 1) := by
  refine le_trans (tot_mono fun x _ => ?_) (spread sep (around_inv hS hD r) hD
    (fun x hx => sS hx.1) sD (one_inv U) (fun _ _ => zero_le_one) hr)
  split_ifs with hx
  · obtain ⟨-, d, hd, near⟩ := hx
    exact le_finsum_mem (g := fun _ => (1:ℝ)) ((ball_finite sep r x).subset fun y hy =>
      ⟨sD hy.1, hy.2⟩) (fun _ _ => zero_le_one) (y := d) ⟨hd, by rwa [dist_comm]⟩
  · exact le_rfl

/-- The number of deficient sites is bounded by their weights and the number of added sites. -/
theorem deficient_count {U : Periodic} (sep : Separated U.sites) {D F : Set Point}
    (hD : InvSet U D) (hF : InvSet U F) (sD : D ⊆ U.sites) (sF : F ⊆ U.sites) {w : Point → ℝ}
    (nn : ∀ x ∈ D, 0 ≤ w x) {c : ℝ} (hc : 0 < c)
    (gap : ∀ x ∈ D, (∀ y ∈ F, 2 < dist y x) → c ≤ w x) :
    tot U D (fun _ => 1) ≤ 1 / c * tot U D w + 125 * tot U F (fun _ => 1) := by
  have h := spread sep hD hF sD sF (one_inv U) (fun _ _ => zero_le_one) (zero_le_two (α := ℝ))
  rw [show ((2:ℝ) * 2 + 1) ^ 3 = 125 by norm_num] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← tot_mul, ← tot_add]
  refine tot_mono fun x _ => ?_
  split_ifs with hx
  · have p : 0 ≤ 1 / c * w x := mul_nonneg (by positivity) (nn x hx)
    by_cases far : ∀ y ∈ F, 2 < dist y x
    · have : 1 ≤ 1 / c * w x := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hc, one_mul]
        exact gap x hx far
      exact this.trans (le_add_of_nonneg_right (finsum_mem_nn fun _ _ => zero_le_one))
    · push Not at far
      obtain ⟨y, hy, d⟩ := far
      have := le_finsum_mem (g := fun _ => (1:ℝ)) (S := {y | y ∈ F ∧ dist y x ≤ 2})
        ((ball_finite sep 2 x).subset fun y hy => ⟨sF hy.1, hy.2⟩)
        (fun _ _ => zero_le_one) (y := y) ⟨hy, d⟩
      linarith only [this, p]
  · exact le_rfl

/-! ### Single cells -/

/-- Removing points far from a site does not enlarge its cell. -/
theorem ordinary_remove {S T : Set Point} (sub : S ⊆ T) {x : Point}
    (small : ordinary T x ⊆ Metric.closedBall x 1) (near : ∀ y ∈ T, dist y x ≤ 3 → y ∈ S) :
    ordinary S x = ordinary T x := by
  refine Set.Subset.antisymm (fun z hz => ?_) fun z hz y hy => hz y (sub hy)
  have key {w : Point} (hw : w ∈ ordinary S x) (d : dist w x ≤ 3 / 2) : w ∈ ordinary T x := by
    intro y hy
    by_contra lt
    push Not at lt
    refine absurd (hw y (near y hy ?_)) (not_le.mpr lt)
    linarith only [dist_triangle_left y x w, d, lt]
  by_cases d : dist z x ≤ 3 / 2
  · exact key hz d
  push Not at d
  have pos : 0 < dist z x := by linarith only [d]
  set t : ℝ := 3 / 2 / dist z x with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one pos]
    exact d.le
  have e1 : dist (AffineMap.lineMap x z t) x = 3 / 2 := by
    rw [dist_lineMap_left, Real.norm_of_nonneg t0, dist_comm x z, ht, div_mul_cancel₀ _ pos.ne']
  have e2 : dist (AffineMap.lineMap x z t) z = dist z x - 3 / 2 := by
    rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr t1), dist_comm x z, sub_mul,
      one_mul, ht, div_mul_cancel₀ _ pos.ne']
  have mem : AffineMap.lineMap x z t ∈ ordinary S x := by
    intro y hy
    have h1 := hz y hy
    have h2 := dist_triangle z (AffineMap.lineMap x z t) y
    rw [dist_comm z (AffineMap.lineMap x z t)] at h2
    linarith only [h1, h2, e1, e2]
  have := Metric.mem_closedBall.mp (small (key mem e1.le))
  linarith only [this, e1]

/-- Dilation multiplies the volume of a cell by the third power. -/
theorem ordinary_dilate {t : ℝ} (ht : 0 < t) (S : Set Point) (x : Point) :
    volume.real (ordinary (Dilate.cloud t S) (t • x)) = t ^ 3 * volume.real (ordinary S x) := by
  have e : ordinary (Dilate.cloud t S) (t • x) = t • ordinary S x := by
    ext z
    constructor
    · intro hz
      refine ⟨t⁻¹ • z, fun y hy => ?_, smul_inv_smul₀ ht.ne' z⟩
      have h := hz (t • y) ⟨y, hy, rfl⟩
      rw [← smul_inv_smul₀ ht.ne' z, dist_smul₀, dist_smul₀, Real.norm_of_nonneg ht.le] at h
      exact le_of_mul_le_mul_left h ht
    · rintro ⟨w, hw, rfl⟩ _ ⟨y, hy, rfl⟩
      change dist (t • w) (t • x) ≤ dist (t • w) (t • y)
      rw [dist_smul₀, dist_smul₀]
      exact mul_le_mul_of_nonneg_left (hw y hy) (norm_nonneg _)
  rw [e, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos ht 3), measureReal_def]

end Crystal.Defect.Sums
