-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Limits.Crystals
public import Crystal.Proofs.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Interaction sums over separated points -/

@[expose] public section
noncomputable section
namespace Crystal.Limits
open Filter Topology
open scoped Classical

/-- A bound for the interaction beyond the distance `ρ` in units of the fourth power. -/
def coeff (b s ρ : ℝ) : ℝ := ρ ^ (-(b * s - 4)) + b * ρ ^ (-(s - 4))

variable {b s : ℝ}

theorem exponent (hb : 1 < b) (hs : 4 < s) : 4 < b * s :=
  hs.trans (lt_mul_of_one_lt_left (by linarith) hb)

theorem coeff_nonneg (hb : 1 < b) {ρ : ℝ} (hr : 0 ≤ ρ) : 0 ≤ coeff b s ρ :=
  add_nonneg (Real.rpow_nonneg hr _) (mul_nonneg (by linarith) (Real.rpow_nonneg hr _))

theorem coeff_vanish (hb : 1 < b) (hs : 4 < s) : Tendsto (coeff b s) atTop (𝓝 0) := by
  have h₁ := tendsto_rpow_neg_atTop (sub_pos.mpr (exponent hb hs))
  have h₂ := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul b
  have h := h₁.add h₂
  rw [mul_zero, add_zero] at h
  exact h

theorem lj_bound (hb : 1 < b) (hs : 4 < s) {ρ r : ℝ} (hr : 0 < ρ) (h : ρ ≤ r) :
    |lj b s r| ≤ coeff b s ρ * power 4 r := by
  have pos : 0 < r := hr.trans_le h
  have one {k : ℝ} (hk : 4 < k) : r ^ (-k) ≤ ρ ^ (-(k - 4)) * r ^ (-(4 : ℝ)) := by
    rw [show -k = -(k - 4) + -(4 : ℝ) by ring, Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr h (by linarith)) (Real.rpow_nonneg pos.le _)
  have h₁ := one (exponent hb hs)
  have h₂ := mul_le_mul_of_nonneg_left (one hs) (show 0 ≤ b by linarith)
  have n₁ := Real.rpow_nonneg pos.le (-(b * s))
  have n₂ := mul_nonneg (show 0 ≤ b by linarith) (Real.rpow_nonneg pos.le (-s))
  unfold lj coeff power
  rw [abs_le]
  constructor <;> nlinarith

/-- A summable weight on the integer points. -/
def cellWeight (j : Fin 3 → ℤ) : ℝ := (1 + ‖Positive.integer j‖) ^ (-(4 : ℝ))

theorem cellWeight_summable : Summable cellWeight := by
  let f : (Fin 3 → ℤ) → Positive.grid.sites := fun u => ⟨Positive.integer u, Positive.onGrid u⟩
  have hi : Function.Injective f := fun _ _ h =>
    Positive.integerInj (congrArg (fun a : Positive.grid.sites => a.val) h)
  have sum := (Padded.powers Positive.grid 0 4 (by norm_num)).comp_injective hi
  refine Summable.of_norm_bounded_eventually sum ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with j hj
  have one := Positive.integerNorm (show j ≠ 0 from hj)
  change ‖(1 + ‖Positive.integer j‖) ^ (-(4 : ℝ))‖ ≤ (dist 0 (Positive.integer j)) ^ (-(4 : ℝ))
  rw [dist_zero_left, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

/-- The cube of side `δ / 2` around `y` that contains `x`. -/
def label (δ : ℝ) (y x : Point) (i : Fin 3) : ℤ := ⌊2 / δ * (x i - y i)⌋

theorem label_injective {δ : ℝ} (hd : 0 < δ) {x z y : Point} (h : label δ y x = label δ y z) :
    dist x z < δ := by
  have coord (i : Fin 3) : dist (x i) (z i) ^ 2 ≤ (δ / 2) ^ 2 := by
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
    rw [show 2 / δ * (x i - y i) - 2 / δ * (z i - y i) = 2 / δ * (x i - z i) by ring, abs_mul,
      abs_of_pos (by positivity), ← lt_div_iff₀' (by positivity)] at this
    rw [Real.dist_eq]
    refine pow_le_pow_left₀ (abs_nonneg _) (this.le.trans_eq ?_) 2
    field_simp
  rw [EuclideanSpace.dist_eq]
  apply (Real.sqrt_lt' hd).mpr
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => coord i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  nlinarith

theorem label_norm {δ : ℝ} (hd : 0 < δ) {x y : Point} (h : δ ≤ dist x y) :
    δ / 5 * (1 + ‖Positive.integer (label δ y x)‖) ≤ dist x y := by
  let u : Point := (2 / δ) • (x - y)
  have coord (i : Fin 3) : ‖(Positive.integer (label δ y x) - u) i‖ ^ 2 ≤ 1 := by
    change ‖(⌊2 / δ * (x i - y i)⌋ : ℝ) - 2 / δ * (x i - y i)‖ ^ 2 ≤ 1
    have h₁ := Int.floor_le (2 / δ * (x i - y i))
    have h₂ := Int.lt_floor_add_one (2 / δ * (x i - y i))
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  have diff : ‖Positive.integer (label δ y x) - u‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => coord i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this ⊢
    linarith
  have size : ‖u‖ = 2 / δ * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
  have tri := norm_sub_norm_le (Positive.integer (label δ y x)) u
  have scale : δ / 5 * (3 + 2 / δ * dist x y) = 3 / 5 * δ + 2 / 5 * dist x y := by field_simp
  calc _ ≤ δ / 5 * (3 + 2 / δ * dist x y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by rw [scale]; linarith

/-- Fourth-power sums over separated points are bounded uniformly. -/
theorem separated_sum {δ : ℝ} (hd : 0 < δ) {M : Finset Point} {y : Point}
    (away : ∀ x ∈ M, δ ≤ dist x y) (apart : ∀ x ∈ M, ∀ z ∈ M, x ≠ z → δ ≤ dist x z) :
    ∑ x ∈ M, power 4 (dist x y) ≤ power 4 (δ / 5) * ∑' j, cellWeight j := by
  have inj : Set.InjOn (label δ y) (M : Set Point) := by
    intro x hx z hz h
    by_contra ne
    exact (apart x hx z hz ne).not_gt (label_injective hd h)
  have each (x : Point) (hx : x ∈ M) :
      power 4 (dist x y) ≤ power 4 (δ / 5) * cellWeight (label δ y x) := by
    unfold power cellWeight
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (label_norm hd (away x hx)) (by norm_num)
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image (f := cellWeight) inj]
  exact mul_le_mul_of_nonneg_left
    (cellWeight_summable.sum_le_tsum _ fun j _ => Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _)

/-- The constant in the bound for separated sums. -/
def packing (δ : ℝ) : ℝ := power 4 (δ / 5) * ∑' j, cellWeight j

theorem packing_nonneg {δ : ℝ} (hd : 0 < δ) : 0 ≤ packing δ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _)

theorem separated_energy (hb : 1 < b) (hs : 4 < s) {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ)
    {M : Finset Point} {y : Point} (away : ∀ x ∈ M, δ ≤ dist x y) (far : ∀ x ∈ M, ρ ≤ dist x y)
    (apart : ∀ x ∈ M, ∀ z ∈ M, x ≠ z → δ ≤ dist x z) :
    -(coeff b s ρ * packing δ) ≤ ∑ x ∈ M, lj b s (dist x y) := by
  have h := Finset.sum_le_sum fun x hx => lj_bound hb hs hr (far x hx)
  rw [← Finset.mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (separated_sum hd away apart)
    (coeff_nonneg hb hr.le))
  have := (Finset.abs_sum_le_sum_abs (fun x => lj b s (dist x y)) M).trans h'
  exact (abs_le.mp this).1

/-- A finite part of a crystal that contains the points closer than one has at least twice the
energy per particle, since distant pairs attract. -/
theorem crystal_partial (hb : 1 < b) (hs : 4 < s) (X : Periodic) {P : Finset Point}
    (sub : ∀ p ∈ P, p ∈ X.sites ∧ p ≠ 0)
    (all : ∀ p ∈ X.sites, p ≠ 0 → ‖p‖ < 1 → p ∈ P) :
    2 * siteEnergy (lj b s) X.sites ≤ ∑ p ∈ P, lj b s ‖p‖ := by
  let Y := {y // y ∈ X.sites ∧ y ≠ 0}
  let f : Y → ℝ := fun y => lj b s (dist 0 y.val)
  let e : P → Y := fun p => ⟨p.val, sub p.val p.property⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : Y => z.val) h)
  let Q := P.attach.image e
  have bound : (∑' y : Y, f y) ≤ ∑ y ∈ Q, f y := by
    apply le_of_tendsto (Padded.summable X 0 hb (by linarith)).hasSum
    filter_upwards [eventually_ge_atTop Q] with V hV
    apply Finset.sum_le_sum_of_subset_of_nonpos hV
    intro y _ hy
    apply (PairBounds.negative hb (by linarith : 0 < s) _).le
    by_contra! lt
    rw [dist_zero_left] at lt
    have mem := all y.val y.property.1 y.property.2 lt
    exact hy (Finset.mem_image.mpr ⟨⟨y.val, mem⟩, Finset.mem_attach _ _, rfl⟩)
  have eq : ∑ y ∈ Q, f y = ∑ p ∈ P, lj b s ‖p‖ := by
    rw [Finset.sum_image inj.injOn, ← Finset.sum_attach P]
    refine Finset.sum_congr rfl fun p _ => ?_
    change lj b s (dist 0 p.val) = _
    rw [dist_zero_left]
  rw [← eq]
  refine le_trans (le_of_eq ?_) bound
  unfold siteEnergy pointedEnergy
  exact mul_div_cancel₀ _ (by norm_num)

/-- Sites near a matched site keep a fixed distance from it. -/
theorem matched_apart {X : Periodic} (hom : homogeneous X.sites) {δ R ε : ℝ} (hd : 0 < δ)
    (apart : ∀ p ∈ X.sites, p ≠ 0 → δ ≤ ‖p‖) (hR : δ ≤ R) (hε : ε ≤ δ / 2)
    {S : Finset Point} {x : Point} (hx : x ∈ S) (m : matchesAt S x X.sites R ε) :
    ∀ y ∈ S, y ≠ x → δ / 2 ≤ dist x y := by
  obtain ⟨h, g, h0, g0, inj, close, -⟩ := localForm hom hx (by linarith) m
  intro y hy hne
  obtain ⟨q, rfl⟩ := h.surjective y
  have zero : q ≠ 0 := fun eq => hne (by rw [eq, h0])
  rw [← h0, h.dist_eq, dist_zero_left]
  by_cases far : ‖q‖ ≤ R
  · obtain ⟨site, moved⟩ := close q hy far
    have ne : g q ≠ 0 := fun eq => zero (inj ⟨hy, far⟩
      ⟨by rw [h0]; exact hx, by rw [norm_zero]; linarith⟩ (eq.trans g0.symm))
    have low := apart _ site ne
    have tri := norm_sub_norm_le (g q) q
    rw [← dist_eq_norm, dist_comm] at tri
    linarith
  · linarith

/-- The pair energies inside the observation ball of a matched site almost reach the site
energy of the crystal. -/
theorem matched_energy (hb : 1 < b) (hs : 4 < s) {X : Periodic} (hom : homogeneous X.sites)
    {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, ε ≤ ε₀ →
      ∀ (S : Finset Point) (x : Point), x ∈ S → matchesAt S x X.sites R ε →
        2 * siteEnergy (lj b s) X.sites - η ≤
          ∑ y ∈ S.filter (fun y => y ≠ x ∧ dist x y ≤ R), lj b s (dist x y) := by
  obtain ⟨δ, hd, apart⟩ := sites_gap X
  refine ⟨2 + δ, by positivity, fun R hR => ?_⟩
  let N := (sites_finite X (R + 1)).toFinset
  let ω := η / (N.card + 1)
  have hω : 0 < ω := by positivity
  have cont : UniformContinuousOn (lj b s) (Set.Icc (δ / 2) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((CompactPairs.continuousLJ b s).mono
      fun r hr => lt_of_lt_of_le (by positivity) hr.1)
  obtain ⟨ε₁, he₁, unif⟩ := Metric.uniformContinuousOn_iff.mp cont ω hω
  refine ⟨min (min (δ / 2) 1) ε₁, by positivity, fun ε hε S x hx m => ?_⟩
  obtain ⟨hε', hε₁⟩ := le_min_iff.mp hε
  obtain ⟨hεd, hε1⟩ := le_min_iff.mp hε'
  have separate := matched_apart hom hd apart (by linarith) hεd hx m
  obtain ⟨h, g, h0, g0, inj, close, onto⟩ := localForm hom hx (by linarith) m
  let F := S.filter fun y => y ≠ x ∧ dist x y ≤ R
  let G := fun y => g (h.symm y)
  have back (y : Point) : h (h.symm y) = y := h.apply_symm_apply y
  have rad (y : Point) : dist x y = ‖h.symm y‖ := by
    rw [← h0, ← h.symm.dist_eq, h.symm_apply_apply, dist_zero_left]
  have origin : (0 : Point) ∈ {q | h q ∈ S ∧ ‖q‖ ≤ R} :=
    ⟨by rw [h0]; exact hx, by rw [norm_zero]; linarith⟩
  have data (y : Point) (hy : y ∈ F) : h.symm y ∈ {q | h q ∈ S ∧ ‖q‖ ≤ R} ∧
      G y ∈ X.sites ∧ G y ≠ 0 ∧ ‖G y‖ ≤ R + 1 ∧ lj b s ‖G y‖ - ω ≤ lj b s (dist x y) := by
    obtain ⟨hyS, hne, hyR⟩ := Finset.mem_filter.mp hy
    have dom : h.symm y ∈ {q | h q ∈ S ∧ ‖q‖ ≤ R} := ⟨by rwa [back], by rwa [← rad]⟩
    obtain ⟨site, moved⟩ := close _ dom.1 dom.2
    have ne : G y ≠ 0 := fun eq => hne (by
      have := inj dom origin (eq.trans g0.symm)
      rw [← back y, this, h0])
    have near : |‖h.symm y‖ - ‖G y‖| < ε :=
      (abs_norm_sub_norm_le _ _).trans_lt (by rwa [← dist_eq_norm])
    have near' := abs_lt.mp near
    have top : ‖G y‖ ≤ R + 1 := by linarith [dom.2]
    refine ⟨dom, site, ne, top, ?_⟩
    have cmp := unif ‖h.symm y‖ ⟨by rw [← rad]; exact separate y hyS hne, by linarith [dom.2]⟩
      ‖G y‖ ⟨by linarith [apart _ site ne], top⟩ (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, abs_lt] at cmp
    rw [rad]
    linarith [cmp.1]
  have injG : Set.InjOn G (F : Set Point) := fun y hy z hz eq =>
    h.symm.injective (inj (data y hy).1 (data z hz).1 eq)
  have whole := crystal_partial hb hs X (P := F.image G)
    (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(data y hy).2.1, (data y hy).2.2.1⟩)
    (fun p hp hne lt => by
      obtain ⟨q, hq, hr, rfl⟩ := onto p hp (by linarith)
      refine Finset.mem_image.mpr ⟨h q, Finset.mem_filter.mpr ⟨hq, fun eq => hne ?_, ?_⟩, ?_⟩
      · rw [show q = 0 from h.injective (eq.trans h0.symm), g0]
      · rwa [rad, h.symm_apply_apply]
      · change g (h.symm (h q)) = g q
        rw [h.symm_apply_apply])
  rw [Finset.sum_image injG] at whole
  have count : (F.card : ℝ) * ω ≤ η := by
    have card : F.card ≤ N.card := by
      rw [← Finset.card_image_of_injOn injG]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      exact (sites_finite X (R + 1)).mem_toFinset.mpr ⟨(data y hy).2.1, (data y hy).2.2.2.1⟩
    have card' : (F.card : ℝ) ≤ N.card + 1 := by
      have : (F.card : ℝ) ≤ N.card := Nat.cast_le.mpr card
      linarith
    calc (F.card : ℝ) * ω ≤ (N.card + 1) * ω := mul_le_mul_of_nonneg_right card' hω.le
      _ = η := mul_div_cancel₀ _ (by positivity)
  have sum := Finset.sum_le_sum fun y hy => (data y hy).2.2.2.2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  change _ ≤ ∑ y ∈ F, _
  linarith

end Crystal.Limits
