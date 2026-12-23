-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Balance
public import Crystal.Geo.MassTransport
public import Crystal.Limits.Cells
public import Crystal.Proofs.Copies
import Mathlib

/-!
# Sums over a period

Occupancy of balls, exchange of sums over pairs, the sum of the cell volumes, and the change
from one period cell to a larger one.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Sums
open MeasureTheory Tiling
open scoped Classical Pointwise ENNReal

/-- Distinct points have distance at least one. -/
def Separated (S : Set Point) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y

/-- A function with the periods of `U`. -/
def Inv (U : Periodic) (g : Point → ℝ) : Prop := ∀ v ∈ L U, ∀ x, g (x + v) = g x

/-- A set with the periods of `U`. -/
def InvSet (U : Periodic) (A : Set Point) : Prop := ∀ v ∈ L U, ∀ x, x + v ∈ A ↔ x ∈ A

/-- The sum of `g` over the points of `A`, per period of `U`. -/
def tot (U : Periodic) (A : Set Point) (g : Point → ℝ) : ℝ :=
  ∑ x ∈ U.reps, if x ∈ A then g x else 0

/-! ### Occupancy -/

theorem card_ball {S : Set Point} (sep : Separated S) {r : ℝ} (hr : 0 ≤ r) (a : Point)
    (T : Finset Point) (hT : ∀ y ∈ T, y ∈ S ∧ dist y a ≤ r) : (T.card : ℝ) ≤ (2 * r + 1) ^ 3 := by
  have disj : (T : Set Point).PairwiseDisjoint fun y => Metric.ball y (1 / 2 : ℝ) := by
    intro x hx y hy ne
    refine Metric.ball_disjoint_ball ?_
    have := sep x (hT x hx).1 y (hT y hy).1 ne
    linarith only [this]
  have sub : (⋃ y ∈ T, Metric.ball y (1 / 2 : ℝ)) ⊆ Metric.ball a (r + 1 / 2) := by
    refine Set.iUnion₂_subset fun y hy => Metric.ball_subset_ball' ?_
    linarith only [(hT y hy).2]
  have le := measure_mono (μ := (volume : Measure Point)) sub
  rw [measure_biUnion_finset disj fun _ _ => measurableSet_ball] at le
  simp only [Measure.addHaar_ball (volume : Measure Point) _ (by norm_num : (0:ℝ) ≤ 1 / 2),
    Measure.addHaar_ball (volume : Measure Point) _ (by linarith only [hr] : 0 ≤ r + 1 / 2),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at le
  have pos : volume (Metric.ball (0 : Point) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Point) one_pos).ne'
  have fin : volume (Metric.ball (0 : Point) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left pos fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at le
  have e : (2 * r + 1) ^ 3 = 8 * (r + 1 / 2) ^ 3 := by ring
  rw [e]
  linarith only [le]

theorem ball_finite {S : Set Point} (sep : Separated S) (r : ℝ) (a : Point) :
    {y | y ∈ S ∧ dist y a ≤ r}.Finite := by
  rcases lt_or_ge r 0 with hr | hr
  · convert Set.finite_empty
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun _ => hr.trans_le dist_nonneg
  by_contra inf
  obtain ⟨T, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf (⌈(2 * r + 1) ^ 3⌉₊ + 1)
  have h := card_ball sep hr a T fun y hy => sub hy
  have h' := Nat.le_ceil ((2 * r + 1) ^ 3)
  rw [card] at h
  push_cast at h
  linarith only [h, h']

theorem ball_ncard {S : Set Point} (sep : Separated S) {r : ℝ} (hr : 0 ≤ r) (a : Point) :
    ({y | y ∈ S ∧ dist y a ≤ r}.ncard : ℝ) ≤ (2 * r + 1) ^ 3 := by
  have fin := ball_finite sep r a
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact card_ball sep hr a _ fun y hy => fin.mem_toFinset.mp hy

theorem of_double {S : Set Point} (h : Hales.Saturated (Hales.double S)) : Separated S := by
  intro x hx y hy ne
  by_contra lt
  refine ne (smul_right_injective Point (two_ne_zero' ℝ)
    (h.1 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ?_))
  change dist ((2:ℝ) • x) ((2:ℝ) • y) < 2
  rw [dist_smul₀, Real.norm_ofNat]
  linarith only [lt]

/-! ### Invariant sets -/

theorem sites_inv (U : Periodic) : InvSet U U.sites := by
  intro v hv x
  refine ⟨fun h => ?_, fun h => add_shift h ⟨v, hv⟩⟩
  have := add_shift h ⟨-v, (L U).neg_mem hv⟩
  rwa [add_neg_cancel_right] at this

theorem InvSet.mono {P U : Periodic} (sub : L U ≤ L P) {A : Set Point} (h : InvSet P A) :
    InvSet U A := fun v hv => h v (sub hv)

theorem InvSet.diff {U : Periodic} {A B : Set Point} (hA : InvSet U A) (hB : InvSet U B) :
    InvSet U (A \ B) := fun v hv x => and_congr (hA v hv x) (not_congr (hB v hv x))

theorem InvSet.union {U : Periodic} {A B : Set Point} (hA : InvSet U A) (hB : InvSet U B) :
    InvSet U (A ∪ B) := fun v hv x => or_congr (hA v hv x) (hB v hv x)

theorem reps (U : Periodic) : Geo.Reps (L U).toAddSubgroup U.sites U.reps where
  sub := fun _ hx => Copies.rep hx
  inv := fun l hl y hy => by
    rw [add_comm]
    exact add_shift hy ⟨l, hl⟩
  rep := fun y hy => by
    obtain ⟨d, hd, h⟩ := Copies.split hy
    refine ⟨d, ⟨hd, h⟩, fun e he => ?_⟩
    refine Copies.eq he.1 hd ?_
    have := (L U).sub_mem h he.2
    rwa [sub_sub_sub_cancel_left] at this

/-! ### Sums over a period -/

theorem tot_mono {U : Periodic} {A B : Set Point} {f g : Point → ℝ}
    (h : ∀ x ∈ U.reps, (if x ∈ A then f x else 0) ≤ if x ∈ B then g x else 0) :
    tot U A f ≤ tot U B g := Finset.sum_le_sum h

theorem tot_nonneg {U : Periodic} {A : Set Point} {g : Point → ℝ} (h : ∀ x ∈ A, 0 ≤ g x) :
    0 ≤ tot U A g := by
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs with hx
  · exact h x hx
  · exact le_rfl

theorem tot_one (U : Periodic) (A : Set Point) :
    tot U A (fun _ => 1) = (U.reps.filter (· ∈ A)).card := by
  rw [tot, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem tot_union {U : Periodic} {A B : Set Point} (disj : Disjoint A B) (g : Point → ℝ) :
    tot U (A ∪ B) g = tot U A g + tot U B g := by
  rw [tot, tot, tot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : x ∈ A → x ∉ B := fun hA => Set.disjoint_left.mp disj hA
  by_cases hA : x ∈ A
  · simp [hA, h hA]
  · by_cases hB : x ∈ B <;> simp [hA, hB]

theorem tot_add (U : Periodic) (A : Set Point) (f g : Point → ℝ) :
    tot U A (fun x => f x + g x) = tot U A f + tot U A g := by
  rw [tot, tot, tot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem tot_mul (U : Periodic) (A : Set Point) (c : ℝ) (g : Point → ℝ) :
    tot U A (fun x => c * g x) = c * tot U A g := by
  rw [tot, tot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Exchange of the sums over pairs of sites. -/
theorem transport {U : Periodic} (sep : Separated U.sites) {u : Point → Point → ℝ} {ρ : ℝ}
    (inv : ∀ v ∈ L U, ∀ x y, u (x + v) (y + v) = u x y)
    (supp : ∀ x y, u x y ≠ 0 → x ∈ U.sites ∧ y ∈ U.sites ∧ dist x y ≤ ρ) :
    ∑ x ∈ U.reps, ∑ᶠ y, u x y = ∑ y ∈ U.reps, ∑ᶠ x, u x y := by
  refine Geo.mass_transport (reps U) (fun x => ?_) (fun l hl x y => ?_) supp
  · exact ball_finite sep ρ x
  · rw [add_comm l, add_comm l]
    exact inv l hl x y

/-- Antisymmetric transfers cancel. -/
theorem cancel {U : Periodic} (sep : Separated U.sites) {u : Point → Point → ℝ} {ρ : ℝ}
    (inv : ∀ v ∈ L U, ∀ x y, u (x + v) (y + v) = u x y)
    (supp : ∀ x y, u x y ≠ 0 → x ∈ U.sites ∧ y ∈ U.sites ∧ dist x y ≤ ρ)
    (anti : ∀ x y, u x y = -u y x) : ∑ x ∈ U.reps, ∑ᶠ y, u x y = 0 := by
  have h := transport sep inv supp
  have e : ∑ y ∈ U.reps, ∑ᶠ x, u x y = -∑ y ∈ U.reps, ∑ᶠ x, u y x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← finsum_neg_distrib]
    exact finsum_congr fun x => anti x y
  rw [e] at h
  linarith only [h]

/-- Sums over balls are bounded by the occupancy times the sum over a period. -/
theorem spread {U : Periodic} (sep : Separated U.sites) {A B : Set Point} (hA : InvSet U A)
    (hB : InvSet U B) (sA : A ⊆ U.sites) (sB : B ⊆ U.sites) {g : Point → ℝ} (hg : Inv U g)
    (nn : ∀ x ∈ B, 0 ≤ g x) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tot U A (fun x => ∑ᶠ y ∈ {y | y ∈ B ∧ dist y x ≤ ρ}, g y) ≤ (2 * ρ + 1) ^ 3 * tot U B g := by
  let u : Point → Point → ℝ := fun x y => if x ∈ A ∧ y ∈ B ∧ dist y x ≤ ρ then g y else 0
  have left : tot U A (fun x => ∑ᶠ y ∈ {y | y ∈ B ∧ dist y x ≤ ρ}, g y) =
      ∑ x ∈ U.reps, ∑ᶠ y, u x y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx]
      beta_reduce
      rw [finsum_mem_def]
      refine finsum_congr fun y => ?_
      simp only [u, Set.indicator, Set.mem_ofPred_eq, hx, true_and]
      congr
    · rw [ite_eq_right hx]
      simp only [u, hx, false_and, ite_false, finsum_zero]
  have inv : ∀ v ∈ L U, ∀ x y, u (x + v) (y + v) = u x y := by
    intro v hv x y
    simp only [u, hA v hv x, hB v hv y, dist_add_right, hg v hv y]
  have supp : ∀ x y, u x y ≠ 0 → x ∈ U.sites ∧ y ∈ U.sites ∧ dist x y ≤ ρ := by
    intro x y h
    have h' : x ∈ A ∧ y ∈ B ∧ dist y x ≤ ρ := by
      by_contra not
      exact h (ite_eq_right not)
    exact ⟨sA h'.1, sB h'.2.1, by rw [dist_comm]; exact h'.2.2⟩
  rw [left, transport sep inv supp, tot, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ B
  · rw [ite_eq_left hy]
    have fin : {x | x ∈ A ∧ dist x y ≤ ρ}.Finite :=
      (ball_finite sep ρ y).subset fun x hx => ⟨sA hx.1, hx.2⟩
    have e : ∑ᶠ x, u x y = ∑ᶠ x ∈ {x | x ∈ A ∧ dist x y ≤ ρ}, g y := by
      rw [finsum_mem_def]
      refine finsum_congr fun x => ?_
      simp only [u, Set.indicator, Set.mem_ofPred_eq, hy, true_and, dist_comm y x]
    rw [e, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nn y hy)
    exact card_ball sep hρ y _ fun x hx =>
      ⟨sA (fin.mem_toFinset.mp hx).1, (fin.mem_toFinset.mp hx).2⟩
  · rw [ite_eq_right hy, mul_zero]
    simp only [u, hy, false_and, and_false, ite_false, finsum_zero, le_refl]

/-! ### Volumes -/

theorem sites_countable (U : Periodic) : Countable U.sites := by
  have : Countable (L U) := count U
  exact (enumerate U).countable_iff.mp inferInstance

/-- Cells which partition space have the volume of a period in total. -/
theorem tile {U : Periodic} {O : Point → Set Point}
    (part : ∀ᵐ x : Point, ∃! i, i ∈ U.sites ∧ x ∈ O i)
    (meas : ∀ i ∈ U.sites, MeasurableSet (O i))
    (inv : ∀ v ∈ L U, ∀ i, O (i + v) = (· + v) '' O i)
    (fin : ∀ i ∈ U.sites, volume (O i) ≠ ⊤) :
    ∑ x ∈ U.reps, volume.real (O x) = U.cellVolume := by
  have := count U
  have := sites_countable U
  have dom : MeasurableSet (domain U) := ZSpan.fundamentalDomain_measurableSet _
  have each (x : Point) : volume (O x) = ∑' v : L U, volume (O (x + v.val) ∩ domain U) := by
    have h := (ZSpan.isAddFundamentalDomain' (basis U) volume).measure_eq_tsum (O x)
    refine h.trans (tsum_congr fun v => ?_)
    rw [inv v.val v.property x]
    congr 2
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, add_comm _ _⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, add_comm _ _⟩
  have total : ∑ x ∈ U.reps, volume (O x) = volume (domain U) := by
    rw [Finset.sum_congr rfl fun x _ => each x,
      ← sumSites U fun z => volume (O z ∩ domain U), ← measure_iUnion₀]
    · refine measure_congr ?_
      filter_upwards [part] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp h
        exact hz.2
      · obtain ⟨i, ⟨hi, hx⟩, -⟩ := hx
        exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx, h⟩
    · intro a b ne
      refine measure_mono_null ?_ (ae_iff.mp part)
      intro x hx uniq
      exact ne (Subtype.ext (uniq.unique ⟨a.property, hx.1.1⟩ ⟨b.property, hx.2.1⟩))
    · exact fun z => ((meas z.val z.property).inter dom).nullMeasurableSet
  rw [← Limits.domain_volume, measureReal_def, ← total,
    ENNReal.toReal_sum fun x hx => fin x (Copies.rep hx)]
  rfl

/-- The same sum counted in a larger cell. -/
theorem change {P U : Periodic} (sub : L U ≤ L P) (hs : P.sites ⊆ U.sites) {g : Point → ℝ}
    (hg : Inv P g) : (∑ x ∈ P.reps, g x) * U.cellVolume = tot U P.sites g * P.cellVolume := by
  have stay := (sites_inv P).mono sub
  have down {x : Point} (hx : x ∈ P.sites) : ∃ y ∈ U.reps, y ∈ P.sites ∧ x - y ∈ L U := by
    obtain ⟨y, hy, h⟩ := Copies.split (hs hx)
    refine ⟨y, hy, ?_, h⟩
    rwa [← stay _ h y, add_sub_cancel]
  let V : Periodic :=
    { origin := U.origin
      frame := U.frame
      reps := U.reps.filter (· ∈ P.sites)
      inhabitedCell := by
        obtain ⟨x, hx⟩ := P.inhabitedCell
        obtain ⟨y, hy, hy', -⟩ := down (Copies.rep hx)
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hy'⟩⟩
      inCell := fun x hx => U.inCell x (Finset.mem_filter.mp hx).1 }
  have same : P.sites = V.sites := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hy', h⟩ := down hx
      obtain ⟨j, hj⟩ := (shifts U _).mp h
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hy'⟩, j, by
        change x = y + U.shift j
        rw [← hj, add_sub_cancel]⟩
    · rintro ⟨y, hy, j, rfl⟩
      exact (stay _ ((shifts U _).mpr ⟨j, rfl⟩) y).mpr (Finset.mem_filter.mp hy).2
  have h := real_balance same g (fun x _ v => hg v.val v.property x)
    fun x _ v => hg v.val (sub v.property) x
  rw [tot, ← Finset.sum_filter]
  exact h

end Crystal.Defect.Sums
