-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.BridgeChart
import Mathlib.Tactic

/-!
# The quantities of a cut

A cut with a collar of full stars is a configuration with a regular part. Its strains, wall
contacts, gaps and boundary terms are the corresponding sums over the contact graph.
-/

@[expose] public section
noncomputable section
open Real Metric Set MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-- A valid cut with a collar of full stars, for tolerances with a large chart radius. -/
structure Matched (C : Charts) (X : Periodic) (K : Cut) : Prop where
  tol : C.valid
  valid : K.valid C X
  collared : Crystal.Defect.Collared K C
  four : C.L = 4
  large : 10 ≤ C.collar

namespace Matched

variable {C : Charts} {X : Periodic} {K : Cut}

theorem sites_of_regular (m : Matched C X K) {x : Point} (hx : x ∈ K.G) : x ∈ K.Z.sites :=
  m.valid.2.2.2.2.2.2.1 hx

theorem sep (m : Matched C X K) {x y : Point} (hx : x ∈ K.Z.sites) (hy : y ∈ K.Z.sites)
    (h : x ≠ y) : 0.99 ≤ dist x y := by
  refine le_trans ?_ (m.valid.2.2.2.2.2.1 x hx y hy h)
  obtain ⟨h1, h2, h3, h4, -⟩ := m.tol
  rw [le_div_iff₀ (by linarith)]
  norm_num
  linarith

theorem chart (m : Matched C X K) {x : Point} (hx : x ∈ K.G) : chartAt C K.Z.sites x (K.cubic x) :=
  (m.valid.2.2.2.2.2.2.2.2.2.2.1 x hx).2

/-- A cut is a configuration with a regular part, for each smaller radius and larger tolerance. -/
theorem cfg (m : Matched C X K) {r ε : ℝ} (hr : 1 ≤ r) (hc : r ≤ C.collar) (hε : C.ε ≤ ε) :
    Cfg (Tiling.L K.Z).toAddSubgroup K.Z.sites K.G K.Z.reps r ε where
  sep := fun x hx y hy h => m.sep hx hy h
  rep :=
    { sub := fun x hx => Copies.rep hx
      inv := by
        intro l hl y hy
        obtain ⟨d, hd, h⟩ := Copies.split hy
        have h1 := Tiling.located ⟨d, hd⟩ ⟨l + (y - d), (Tiling.L K.Z).add_mem hl h⟩
        have h2 : d + (l + (y - d)) = l + y := by abel
        change d + (l + (y - d)) ∈ K.Z.sites at h1
        rwa [h2] at h1
      rep := by
        intro y hy
        obtain ⟨d, hd, h⟩ := Copies.split hy
        refine ⟨d, ⟨hd, h⟩, ?_⟩
        rintro e ⟨he, h'⟩
        refine Copies.eq he hd ?_
        have h1 := (Tiling.L K.Z).sub_mem h h'
        have h2 : (y - d) - (y - e) = e - d := by abel
        rwa [h2] at h1 }
  sub := m.valid.2.2.2.2.2.2.1
  inv := by
    intro l hl x hx
    obtain ⟨j, rfl⟩ := (Tiling.shifts K.Z l).1 hl
    rw [add_comm]
    exact ((m.valid.2.2.2.2.2.2.2.1 x j).1).2 hx
  cha := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := m.tol
    obtain ⟨a, φ, h, -⟩ := chart_of_chartAt (m.chart hx) (m.sites_of_regular hx) hr hc hε
      (by linarith)
    exact ⟨a, φ, h⟩

/-- The chart of radius `10` at a regular site. -/
theorem exists_chart (m : Matched C X K) {x : Point} (hx : x ∈ K.G) :
    ∃ a φ, Chart K.Z.sites x 10 (1/100) a φ ∧
      (K.cubic x = true ↔ ¬ (3:ℤ) ∣ a (0+1) - a (0-1)) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := m.tol
  exact chart_of_chartAt (m.chart hx) (m.sites_of_regular hx) (by norm_num) m.large h8
    (by linarith)

/-- The cubic sites are those without a hexagonal environment. -/
theorem isH_iff (m : Matched C X K) {x : Point} (hx : x ∈ K.G) :
    isH K.Z.sites x ↔ ¬ K.cubic x = true := by
  obtain ⟨a, φ, h, t⟩ := m.exists_chart hx
  have h1 := h.isH_iff (by norm_num) (by norm_num) (i := 0) (by rw [q3_self]; push_cast; positivity)
  rw [h.base] at h1
  rw [h1, t, not_not]
  exact Iff.rfl

/-! ### Neighbours and contacts -/

theorem mem_nbr (m : Matched C X K) {x : Point} (hx : x ∈ K.Z.sites) (y : Point) :
    y ∈ K.nbr x ↔ y ∈ K.Z.sites ∧ x ≠ y ∧ (1 + C.η) * dist x y ≤ 1 + C.δ :=
  m.valid.2.2.2.2.2.2.2.2.1 x hx y

/-- Neighbours are contacts. -/
theorem contact_of_nbr (m : Matched C X K) {x y : Point} (hx : x ∈ K.Z.sites) (hy : y ∈ K.nbr x) :
    Ct K.Z.sites x y := by
  obtain ⟨h1, h2, h3⟩ := (m.mem_nbr hx y).1 hy
  obtain ⟨-, d2, d3, -⟩ := m.tol
  refine ⟨hx, h1, h2, ?_⟩
  have h4 : 0 ≤ C.η * dist x y := mul_nonneg d3.le dist_nonneg
  norm_num
  linarith

/-- Near a regular site the contacts are the neighbours. -/
theorem contact_iff (m : Matched C X K) {w x : Point} (hw : w ∈ K.G) (hx : x ∈ K.Z.sites)
    (hd : dist w x ≤ 6) (y : Point) : Ct K.Z.sites x y ↔ y ∈ K.nbr x := by
  obtain ⟨a, φ, h, -⟩ := m.exists_chart hw
  have h1 := ncard_near h le_rfl (by norm_num) hx hd
  have h2 : (K.nbr x).card = 12 := m.collared w hw x hx (by rw [m.four]; linarith)
  have h3 : ((K.nbr x : Finset Point) : Set Point) = {y | Ct K.Z.sites x y} := by
    refine Set.eq_of_subset_of_ncard_le (fun y hy => m.contact_of_nbr hx hy) ?_
      (Set.finite_of_ncard_ne_zero (by rw [h1]; norm_num))
    rw [h1, ncard_coe_finset, h2]
  have h4 := Set.ext_iff.1 h3 y
  exact h4.symm

theorem contact_iff_self (m : Matched C X K) {x : Point} (hx : x ∈ K.G) (y : Point) :
    Ct K.Z.sites x y ↔ y ∈ K.nbr x :=
  m.contact_iff hx (m.sites_of_regular hx) (by rw [dist_self]; norm_num) y

/-- A contact with an end point near a regular site is a neighbour. -/
theorem contact_iff_close (m : Matched C X K) {w x y : Point} (hw : w ∈ K.G) (hx : x ∈ K.Z.sites)
    (hd : min (dist x w) (dist y w) ≤ 4) : Ct K.Z.sites x y ↔ y ∈ K.nbr x := by
  refine ⟨fun h => ?_, m.contact_of_nbr hx⟩
  refine (m.contact_iff hw hx ?_ y).1 h
  have h1 : dist x y < 1.1 := h.2.2.2
  rw [dist_comm]
  rcases min_le_iff.1 hd with h2 | h2
  · linarith
  · linarith [dist_triangle x y w]

/-! ### Walls and reference lengths -/

/-- The contacts between regular sites of different type. -/
theorem unlike_iff (m : Matched C X K) {x : Point} (hx : x ∈ K.G) (y : Point) :
    (y ∈ K.G ∧ Ct K.Z.sites x y ∧ ¬ (isH K.Z.sites x ↔ isH K.Z.sites y)) ↔
      y ∈ K.nbr x ∧ K.unlike x y := by
  rw [m.contact_iff_self hx]
  unfold Cut.unlike
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, hx, h1, fun e => h3 ?_⟩
    rw [m.isH_iff hx, m.isH_iff h1, e]
  · rintro ⟨h2, -, h1, h3⟩
    refine ⟨h1, h2, fun e => h3 ?_⟩
    rw [m.isH_iff hx, m.isH_iff h1, not_iff_not] at e
    exact Bool.eq_iff_iff.2 e

theorem border_iff (m : Matched C X K) (w : Point) :
    K.border w ↔ w ∈ Bad K.Z.sites K.G := by
  unfold Cut.border Bad
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hw : w ∈ K.G
    · obtain ⟨y, hy, hu⟩ := h2.resolve_left (not_not.2 hw)
      have h3 := (m.unlike_iff hw y).2 ⟨hy, hu⟩
      exact Or.inr ⟨hw, y, h3.1, h3.2⟩
    · exact Or.inl ⟨h1, hw⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, y, hy, h3⟩)
    · exact ⟨h1, Or.inl h2⟩
    · have h4 := (m.unlike_iff h1 y).1 ⟨hy, h3⟩
      exact ⟨m.sites_of_regular h1, Or.inr ⟨y, h4.1, h4.2⟩⟩

theorem near_iff (m : Matched C X K) (x y : Point) :
    (∃ w ∈ Bad K.Z.sites K.G, dist x w ≤ 4 ∨ dist y w ≤ 4) ↔ K.near C x ∨ K.near C y := by
  unfold Cut.near
  simp only [m.border_iff, m.four]
  constructor
  · rintro ⟨w, hw, h | h⟩
    · exact Or.inl ⟨w, hw, h⟩
    · exact Or.inr ⟨w, hw, h⟩
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨w, hw, Or.inl h⟩
    · exact ⟨w, hw, Or.inr h⟩

/-- The basal contacts of a hexagonal regular site. -/
theorem basal_iff (m : Matched C X K) {x y : Point} (hx : x ∈ K.G) (hH : isH K.Z.sites x)
    (hy : Ct K.Z.sites x y) : isBasal K.Z.sites x y ↔ K.basal x y := by
  obtain ⟨a, φ, h, -⟩ := m.exists_chart hx
  rw [isBasal_iff_antipodal h (by norm_num) le_rfl hH hy]
  unfold Cut.basal
  simp only [m.contact_iff_self hx, gt_iff_lt]

/-- The reference lengths of the contacts with a regular end point. -/
theorem reference_eq (m : Matched C X K) (A : Model) {x y : Point} (hxy : Ct K.Z.sites x y) :
    refLen K.Z.sites K.G 4 A.zF (A.z₁, A.z₂) x y = K.reference C A x y := by
  unfold refLen Cut.reference
  by_cases hn : K.near C x ∨ K.near C y
  · rw [ite_eq_left ((m.near_iff x y).2 hn), ite_eq_left hn]
  · have hn' := mt (m.near_iff x y).1 hn
    rw [ite_eq_right hn', ite_eq_right hn]
    have hx : x ∈ K.G := by
      by_contra hx
      exact hn' ⟨x, Or.inl ⟨hxy.1, hx⟩, Or.inl (by rw [dist_self]; norm_num)⟩
    by_cases hH : isH K.Z.sites x
    · rw [ite_eq_left hH, ite_eq_right ((m.isH_iff hx).1 hH)]
      by_cases hb : K.basal x y
      · rw [ite_eq_left ((m.basal_iff hx hH hxy).2 hb), ite_eq_left hb]
      · rw [ite_eq_right (mt (m.basal_iff hx hH hxy).1 hb), ite_eq_right hb]
    · rw [ite_eq_right hH, ite_eq_left (by_contra fun h => hH ((m.isH_iff hx).2 h))]

/-! ### Sums -/

/-- A finite sum over a set that is cut out of a finite set by a condition. -/
theorem finsum_eq_ite {s : Set Point} {T : Finset Point} {p : Point → Prop} [DecidablePred p]
    {f g : Point → ℝ} (h : ∀ y, y ∈ s ↔ y ∈ T ∧ p y) (hf : ∀ y ∈ s, f y = g y) :
    ∑ᶠ y ∈ s, f y = ∑ y ∈ T, if p y then g y else 0 := by
  have h1 : s = ((T.filter p : Finset Point) : Set Point) := by
    ext y
    rw [h, Finset.mem_coe, Finset.mem_filter]
  rw [finsum_mem_congr rfl hf, h1, finsum_mem_coe_finset, Finset.sum_filter]

/-- The squared strains. -/
theorem strain_eq (m : Matched C X K) (A : Model) :
    Qct K.Z.sites K.G 4 A.zF (A.z₁, A.z₂) K.Z.reps = K.Q C A := by
  unfold Qct Cut.Q
  rw [one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Copies.rep hx
  refine finsum_eq_ite (fun y => ?_) fun y hy => ?_
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h2 with h2 | h2
      · exact (m.contact_iff_self h2 y).1 h1
      · refine (m.contact_iff_close h2 hx' ((min_le_right _ _).trans ?_)).1 h1
        rw [dist_self]
        norm_num
    · rintro ⟨h1, h2⟩
      exact ⟨m.contact_of_nbr hx' h1, h2⟩
  · rw [m.reference_eq A hy.1]

/-- The number of wall contacts. -/
theorem wall_eq (m : Matched C X K) : Mcount K.Z.sites K.G K.Z.reps = K.M := by
  unfold Mcount Cut.M
  rw [one_div, inv_mul_eq_div, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  split_ifs with h
  · have h1 : {y | y ∈ K.G ∧ Ct K.Z.sites x y ∧ ¬ (isH K.Z.sites x ↔ isH K.Z.sites y)} =
        (((K.nbr x).filter (K.unlike x) : Finset Point) : Set Point) := by
      ext y
      rw [Finset.mem_coe, Finset.mem_filter]
      exact m.unlike_iff h y
    rw [h1, ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  · symm
    exact Finset.sum_eq_zero fun y _ => ite_eq_right fun hu => h hu.1

/-- The boundary term. -/
theorem boundary_eq (m : Matched C X K) : Bdry K.Z.sites K.G 4 K.Z.reps = K.boundary C := by
  unfold Bdry Cut.boundary
  rw [one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Copies.rep hx
  refine finsum_eq_ite (fun y => ?_) fun y _ => rfl
  unfold Cut.closeTo
  rw [m.four]
  constructor
  · rintro ⟨h1, ⟨w, hw, h2⟩, h3⟩
    exact ⟨(m.contact_iff_close hw hx' h2).1 h1, ⟨w, hw, h2⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨m.contact_of_nbr hx' h1, h2, h3⟩

theorem boundary_nonneg (K : Cut) (C : Charts) : 0 ≤ K.boundary C := by
  unfold Cut.boundary
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) (by norm_num)
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- The strains of the contacts between exceptional sites in mixed cells are part of the boundary
term. -/
theorem mixed_le (m : Matched C X K) : Qext K.Z.sites K.G K.Z.reps ≤ K.boundary C := by
  unfold Qext Cut.boundary
  rw [one_div, inv_mul_eq_div, Finset.sum_filter]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (by norm_num)
  have hx' := Copies.rep hx
  by_cases hxG : x ∈ K.G
  · rw [ite_eq_right (not_not.2 hxG)]
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  rw [ite_eq_left hxG]
  have hw : ∀ S, isTet K.Z.sites S ∨ isOct K.Z.sites S → x ∈ S → ∀ w ∈ S, dist x w ≤ 4 := by
    intro S hS hxS w hwS
    rcases hS with hS | hS
    · by_cases e : x = w
      · rw [e, dist_self]; norm_num
      · have := (hS.2 x hxS w hwS e).2.2.2
        linarith
    · linarith [isOct_dist hS hwS hxS]
  rw [finsum_eq_ite (T := K.nbr x) (g := fun y => (dist x y - 1)^2)
    (p := fun y => y ∉ K.G ∧ ∃ S, (isTet K.Z.sites S ∨ isOct K.Z.sites S) ∧ x ∈ S ∧ y ∈ S ∧
      ∃ w ∈ S, w ∈ K.G) (fun y => ?_) fun y _ => rfl]
  · refine Finset.sum_le_sum fun y hy => ?_
    split_ifs with h1 h2 h2
    · obtain ⟨h3, h4, h5, h6⟩ := m.contact_of_nbr hx' hy
      have h7 := m.sep h3 h4 h5
      rw [← sq_abs]
      have h8 : |dist x y - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (dist x y - 1)]
    · obtain ⟨-, S, hS, hxS, -, w, hwS, hwG⟩ := h1
      refine absurd ⟨⟨w, hwG, ?_⟩, ⟨x, ⟨hx', hxG⟩, ?_⟩⟩ h2
      · rw [m.four]
        exact (min_le_left _ _).trans (hw S hS hxS w hwS)
      · rw [m.four, dist_self]
        exact (min_le_left _ _).trans (by norm_num)
    · exact abs_nonneg _
    · exact le_rfl
  · constructor
    · rintro ⟨h1, h2, S, hS, hxS, hyS, w, hwS, hwG⟩
      refine ⟨(m.contact_iff_close hwG hx' ?_).1 h1, h2, S, hS, hxS, hyS, w, hwS, hwG⟩
      exact (min_le_left _ _).trans (hw S hS hxS w hwS)
    · rintro ⟨h1, h2⟩
      exact ⟨m.contact_of_nbr hx' h1, h2⟩

/-- The sum of the relaxed enthalpies that belong to the types of the regular sites. -/
theorem gType_sum (m : Matched C X K) (A : Model) (hF : H2 .F A.W A.P (A.zF, A.zF) = A.gF)
    (hH : H2 .H A.W A.P (A.z₁, A.z₂) = A.gH) :
    ∑ x ∈ K.Z.reps with x ∈ K.G, gType A.W A.P K.Z.sites A.zF (A.z₁, A.z₂) x =
      K.regular.card * A.best + K.gaps A := by
  unfold Cut.gaps
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, add_sub_cancel]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxG : x ∈ K.G := (Finset.mem_filter.1 hx).2
  unfold gType
  by_cases h : isH K.Z.sites x
  · rw [ite_eq_left h, ite_eq_right ((m.isH_iff hxG).1 h), hH]
  · rw [ite_eq_right h, ite_eq_left (by_contra fun h' => h ((m.isH_iff hxG).2 h')), hF]

/-- The energies and the volumes of the regular sites. -/
theorem energy_sum (K : Cut) (A : Model) :
    ∑ x ∈ K.Z.reps with x ∈ K.G, (1/2*∑' y : {y // y ∈ K.Z.sites ∧ y ≠ x}, A.W (dist x y)
      + A.P*volume.real (Cells.Vor K.Z.sites x)) = K.regularEnergy A + A.P*K.regularVolume := by
  unfold Cut.regularEnergy Cut.regularVolume
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold pointedEnergy
  ring

end Matched

end Crystal.Patch
