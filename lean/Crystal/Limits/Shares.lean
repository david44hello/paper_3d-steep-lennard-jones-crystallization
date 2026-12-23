-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Limits.Cells
public import Crystal.Limits.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Volume and energy shares at coexistence -/

@[expose] public section
noncomputable section
namespace Crystal.Limits
open Filter Topology MeasureTheory
open scoped Classical

variable {b s : ℝ}

/-! ### Volume -/

/-- Cut-off nearest-point cells give the volume comparison for two homogeneous crystals. -/
theorem volume_shares {D : Branches} {X Y : Periodic}
    (hX : homogeneous X.sites) (hY : homogeneous Y.sites)
    (sX : X.sites = D.F D.pStar) (sY : Y.sites = D.H D.pStar) :
    Classification.shares D X.volume Y.volume (fun _ L => L ^ 3) := by
  intro η hη
  obtain ⟨R₁, h₁, f₁⟩ := matched_cell hX hη
  obtain ⟨R₂, h₂, f₂⟩ := matched_cell hY hη
  let R := max R₁ R₂
  obtain ⟨ε₁, e₁, g₁⟩ := f₁ R (le_max_left _ _)
  obtain ⟨ε₂, e₂, g₂⟩ := f₂ R (le_max_right _ _)
  have hR : 0 < R := lt_max_of_lt_left h₁
  refine ⟨R, min ε₁ ε₂, 0, hR, lt_min e₁ e₂, fun S L hL hS => ?_⟩
  refine ⟨fun x => volume.real (Metric.closedBall x R ∩ nearest S x),
    cells_fit hR.le hL.le hS, fun x hx => ⟨by rw [neg_zero]; exact measureReal_nonneg, ?_, ?_⟩⟩
  · rw [← sX]
    exact g₁ _ (min_le_left _ _) S x hx
  · rw [← sY]
    exact g₂ _ (min_le_right _ _) S x hx

/-! ### Stability -/

/-- The bound for the energy per particle of periodic configurations carries over to finite
sets in a cube. -/
theorem stable (hb : 1 < b) (hs : 4 < s) {e : ℝ}
    (floor : ∀ X : Periodic, e ≤ X.energy (lj b s)) {S : Finset Point} {L : ℝ} (hL : 0 < L)
    (hS : (S : Set Point) ⊆ cube L) : S.card * e ≤ finiteEnergy (lj b s) S := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [finiteEnergy, pairSum]
  have hn : 0 < S.card := Finset.card_pos.mpr ne
  have box : inBox S.card L S := ⟨rfl, hS⟩
  let X := Padded.tiled hn hL one_pos box
  have total : X.total (lj b s) ≤ finiteEnergy (lj b s) S :=
    Padded.energyBound (X := X) hb (by linarith) (Padded.gap hn hL one_pos box)
  have low := floor X
  rw [Periodic.energy, le_div_iff₀ X.n_pos, mul_comm] at low
  exact low.trans total

/-! ### Energy -/

/-- The pair energy, zero on the diagonal. -/
def pair (W : Potential) (x y : Point) : ℝ := if y = x then 0 else W (dist x y)

theorem double_energy (W : Potential) (S : Finset Point) :
    2 * finiteEnergy W S = ∑ x ∈ S, ∑ y ∈ S, pair W x y := by
  rw [← FreeBounds.twice]
  unfold FreeBounds.total FreeBounds.kernel
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.add_sum_erase S (pair W x) hx, pair, ite_eq_left rfl, zero_add]
  exact Finset.sum_congr rfl fun y hy => (ite_eq_right (Finset.ne_of_mem_erase hy)).symm

/-- Splitting the double sum: matched sites keep the pairs inside the observation ball. -/
theorem energy_split (W : Potential) {S M : Finset Point} (hM : M ⊆ S) {R : ℝ} (hR : 0 < R) :
    2 * finiteEnergy W S =
      ∑ x ∈ M, ∑ y ∈ S.filter (fun y => y ≠ x ∧ dist x y ≤ R), W (dist x y) +
      ∑ x ∈ M, ∑ y ∈ M.filter (fun y => R < dist y x), W (dist y x) +
      ∑ y ∈ S \ M, ∑ x ∈ M.filter (fun x => R < dist x y), W (dist x y) +
      ∑ y ∈ S \ M, ∑ x ∈ M, W (dist x y) + 2 * finiteEnergy W (S \ M) := by
  let far (x y : Point) : ℝ := if R < dist x y then W (dist x y) else 0
  have cut (x y : Point) : pair W x y =
      (if y ≠ x ∧ dist x y ≤ R then W (dist x y) else 0) + far x y := by
    unfold pair far
    by_cases h : y = x
    · subst h
      simp [hR.le]
    · by_cases h' : dist x y ≤ R
      · simp [h, h', h'.not_gt]
      · simp [h, h', not_le.mp h']
  have union (f : Point → ℝ) : ∑ x ∈ S, f x = ∑ x ∈ M, f x + ∑ x ∈ S \ M, f x := by
    rw [add_comm, Finset.sum_sdiff hM]
  have matched : ∑ x ∈ M, ∑ y ∈ S, pair W x y =
      ∑ x ∈ M, ∑ y ∈ S.filter (fun y => y ≠ x ∧ dist x y ≤ R), W (dist x y) +
      ∑ x ∈ M, ∑ y ∈ M, far x y + ∑ x ∈ M, ∑ y ∈ S \ M, far x y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cut]
    rw [Finset.sum_add_distrib, union (far x), Finset.sum_filter, add_assoc]
  have other : ∑ x ∈ S \ M, ∑ y ∈ S, pair W x y =
      ∑ y ∈ S \ M, ∑ x ∈ M, W (dist x y) + 2 * finiteEnergy W (S \ M) := by
    rw [double_energy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [union]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have ne : y ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hy)
    rw [pair, ite_eq_right ne, dist_comm]
  rw [double_energy, union, matched, other, Finset.sum_comm (s := M) (t := S \ M)]
  simp only [Finset.sum_filter, far, dist_comm]
  ring

/-- Total energy from below: every matched site keeps its near pairs up to a small loss, and
every other site costs a bounded amount. -/
theorem energy_lower (hb : 1 < b) (hs : 4 < s) {e : ℝ}
    (floor : ∀ X : Periodic, e ≤ X.energy (lj b s)) {S M : Finset Point} (hM : M ⊆ S)
    {L R δ : ℝ} (hL : 0 < L) (hS : (S : Set Point) ⊆ cube L) (hd : 0 < δ) (hR : δ ≤ R)
    (apart : ∀ x ∈ M, ∀ y ∈ S, y ≠ x → δ ≤ dist x y) :
    ∑ x ∈ M, ∑ y ∈ S.filter (fun y => y ≠ x ∧ dist x y ≤ R), lj b s (dist x y) -
        M.card * (coeff b s R * packing δ) -
        (S \ M).card * (2 * (coeff b s δ * packing δ) - 2 * e) ≤
      2 * finiteEnergy (lj b s) S := by
  have hRp : 0 < R := hd.trans_le hR
  have sep {M' : Finset Point} (sub : M' ⊆ M) : ∀ x ∈ M', ∀ z ∈ M', x ≠ z → δ ≤ dist x z :=
    fun x hx z hz ne => apart x (sub hx) z (hM (sub hz)) ne.symm
  have h₁ : ∑ x ∈ M, -(coeff b s R * packing δ) ≤
      ∑ x ∈ M, ∑ y ∈ M.filter (fun y => R < dist y x), lj b s (dist y x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    exact separated_energy hb hs hd hRp
      (fun y hy => hR.trans (Finset.mem_filter.mp hy).2.le)
      (fun y hy => (Finset.mem_filter.mp hy).2.le) (sep (Finset.filter_subset _ _))
  have out {x y : Point} (hx : x ∈ M) (hy : y ∈ S \ M) : δ ≤ dist x y := by
    obtain ⟨hyS, hyM⟩ := Finset.mem_sdiff.mp hy
    exact apart x hx y hyS fun h => hyM (h ▸ hx)
  have h₂ : ∑ y ∈ S \ M, -(coeff b s δ * packing δ) ≤
      ∑ y ∈ S \ M, ∑ x ∈ M.filter (fun x => R < dist x y), lj b s (dist x y) := by
    refine Finset.sum_le_sum fun y hy => ?_
    exact separated_energy hb hs hd hd
      (fun x hx => out (Finset.mem_filter.mp hx).1 hy)
      (fun x hx => out (Finset.mem_filter.mp hx).1 hy) (sep (Finset.filter_subset _ _))
  have h₃ : ∑ y ∈ S \ M, -(coeff b s δ * packing δ) ≤
      ∑ y ∈ S \ M, ∑ x ∈ M, lj b s (dist x y) := by
    refine Finset.sum_le_sum fun y hy => ?_
    exact separated_energy hb hs hd hd (fun x hx => out hx hy) (fun x hx => out hx hy)
      (sep subset_rfl)
  have h₄ := stable hb hs floor hL (S := S \ M)
    ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hS)
  rw [Finset.sum_const, nsmul_eq_mul] at h₁ h₂ h₃
  rw [energy_split (lj b s) hM hRp]
  linarith

/-- The energy comparison for two homogeneous crystals. A site that matches neither crystal
carries a fixed negative amount; this pays for its attraction to the matched sites. -/
theorem energy_shares (hb : 1 < b) (hs : 4 < s) {e : ℝ}
    (floor : ∀ X : Periodic, e ≤ X.energy (lj b s)) {D : Branches} {X Y : Periodic}
    (hX : homogeneous X.sites) (hY : homogeneous Y.sites)
    (sX : X.sites = D.F D.pStar) (sY : Y.sites = D.H D.pStar) :
    Classification.shares D (siteEnergy (lj b s) X.sites) (siteEnergy (lj b s) Y.sites)
      (fun S _ => finiteEnergy (lj b s) S) := by
  intro η hη
  obtain ⟨δ₁, d₁, a₁⟩ := sites_gap X
  obtain ⟨δ₂, d₂, a₂⟩ := sites_gap Y
  let δ := min δ₁ δ₂
  have hd : 0 < δ := lt_min d₁ d₂
  have hd' : 0 < δ / 2 := half_pos hd
  obtain ⟨R₁, h₁, f₁⟩ := matched_energy hb hs hX hη
  obtain ⟨R₂, h₂, f₂⟩ := matched_energy hb hs hY hη
  have small : Tendsto (fun R => coeff b s R * packing (δ / 2)) atTop (𝓝 0) := by
    simpa using (coeff_vanish hb hs).mul_const (packing (δ / 2))
  obtain ⟨R, hRη, hR₁, hR₂, hRδ⟩ := ((small.eventually_le_const hη).and
    ((eventually_ge_atTop R₁).and ((eventually_ge_atTop R₂).and
      (eventually_ge_atTop (max δ₁ δ₂))))).exists
  obtain ⟨hRδ₁, hRδ₂⟩ := max_le_iff.mp hRδ
  obtain ⟨ε₁, e₁, g₁⟩ := f₁ R hR₁
  obtain ⟨ε₂, e₂, g₂⟩ := f₂ R hR₂
  have hR : 0 < R := h₁.trans_le hR₁
  let ε := min (min ε₁ ε₂) (δ / 2)
  have hε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε ≤ δ₁ / 2 := (min_le_right _ _).trans (by linarith [min_le_left δ₁ δ₂])
  have hε₄ : ε ≤ δ₂ / 2 := (min_le_right _ _).trans (by linarith [min_le_right δ₁ δ₂])
  let EF := siteEnergy (lj b s) X.sites
  let EH := siteEnergy (lj b s) Y.sites
  let cost := coeff b s (δ / 2) * packing (δ / 2) - e
  refine ⟨R, ε, max cost (|EF| + |EH| + η), hR, lt_min (lt_min e₁ e₂) hd',
    fun S L hL hS => ?_⟩
  let near (x : Point) := ∑ y ∈ S.filter (fun y => y ≠ x ∧ dist x y ≤ R), lj b s (dist x y)
  let M := S.filter fun x => matchesAt S x X.sites R ε ∨ matchesAt S x Y.sites R ε
  have hM : M ⊆ S := Finset.filter_subset _ _
  have apart : ∀ x ∈ M, ∀ y ∈ S, y ≠ x → δ / 2 ≤ dist x y := by
    intro x hx y hy ne
    obtain ⟨hxS, m | m⟩ := Finset.mem_filter.mp hx
    · have := matched_apart hX d₁ a₁ hRδ₁ hε₃ hxS m y hy ne
      linarith [min_le_left δ₁ δ₂]
    · have := matched_apart hY d₂ a₂ hRδ₂ hε₄ hxS m y hy ne
      linarith [min_le_right δ₁ δ₂]
  have hRδ' : δ / 2 ≤ R := by linarith [min_le_left δ₁ δ₂]
  have total := energy_lower hb hs floor hM hL hS hd' hRδ' apart
  have valueF (x : Point) (hx : x ∈ S) (m : matchesAt S x X.sites R ε) :
      EF - η ≤ (near x - η) / 2 := by
    have : 2 * EF - η ≤ near x := g₁ ε hε₁ S x hx m
    linarith
  have valueH (x : Point) (hx : x ∈ S) (m : matchesAt S x Y.sites R ε) :
      EH - η ≤ (near x - η) / 2 := by
    have : 2 * EH - η ≤ near x := g₂ ε hε₂ S x hx m
    linarith
  refine ⟨fun x => if x ∈ M then (near x - η) / 2 else -cost, ?_, fun x hx => ?_⟩
  · rw [← Finset.sum_sdiff hM,
      Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp hx).2,
      Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have loss : (M.card : ℝ) * (coeff b s R * packing (δ / 2)) ≤ M.card * η :=
      mul_le_mul_of_nonneg_left hRη (Nat.cast_nonneg _)
    change _ * -(coeff b s (δ / 2) * packing (δ / 2) - e) + (∑ x ∈ M, near x - _) / 2 ≤ _
    change ∑ x ∈ M, near x - _ - _ ≤ _ at total
    linarith
  · rw [← sX, ← sY]
    beta_reduce
    by_cases mem : x ∈ M
    · rw [ite_eq_left mem]
      refine ⟨?_, valueF x hx, valueH x hx⟩
      have top := le_max_right cost (|EF| + |EH| + η)
      rcases (Finset.mem_filter.mp mem).2 with m | m
      · linarith [valueF x hx m, neg_abs_le EF, abs_nonneg EH]
      · linarith [valueH x hx m, neg_abs_le EH, abs_nonneg EF]
    · rw [ite_eq_right mem]
      exact ⟨neg_le_neg (le_max_left _ _),
        fun m => False.elim (mem (Finset.mem_filter.mpr ⟨hx, Or.inl m⟩)),
        fun m => False.elim (mem (Finset.mem_filter.mpr ⟨hx, Or.inr m⟩))⟩

/-! ### The comparisons -/

theorem shares_mono {D : Branches} {F H F' H' : ℝ} {capacity : Finset Point → ℝ → ℝ}
    (hF : F' ≤ F) (hH : H' ≤ H) (h : Classification.shares D F H capacity) :
    Classification.shares D F' H' capacity := by
  intro η hη
  obtain ⟨R, ε, B, hR, hε, all⟩ := h η hη
  refine ⟨R, ε, B, hR, hε, fun S L hL hS => ?_⟩
  obtain ⟨u, hu, each⟩ := all S L hL hS
  refine ⟨u, hu, fun x hx => ?_⟩
  obtain ⟨low, f, g⟩ := each x hx
  exact ⟨low, fun m => (sub_le_sub_right hF η).trans (f m),
    fun m => (sub_le_sub_right hH η).trans (g m)⟩

/-- Both comparisons need only positive spacings, a nonnegative pressure and a lower bound for
the energy per particle of all periodic configurations. -/
theorem comparisons_of_floor (hb : 1 < b) (hs : 4 < s) {D : Branches} {e : ℝ}
    (floor : ∀ X : Periodic, e ≤ X.energy (lj b s)) (hp : 0 ≤ D.pStar)
    (hf : 0 < D.f D.pStar) (ha : 0 < D.a D.pStar) (hd : 0 < D.d D.pStar) :
    Classification.comparisons (lj b s) D := by
  let X := Cubic.lattice hf
  let Y := Hexagonal.cell ha hd
  have sX : X.sites = D.F D.pStar := Cubic.sites hf
  have sY : Y.sites = D.H D.pStar := Hexagonal.sites ha hd
  have hX : homogeneous X.sites := sX ▸ fcc_homogeneous _
  have hY : homogeneous Y.sites := sY ▸ hcp_homogeneous ha hd
  have vX : X.volume = D.vF D.pStar := Cubic.volume hf
  have vY : Y.volume = D.vH D.pStar := Hexagonal.volume ha hd
  have eX : X.energy (lj b s) = siteEnergy (lj b s) X.sites := by
    rw [sX]
    exact Cubic.invariant _ (sX ▸ congruent_self _)
  have eY : Y.energy (lj b s) = siteEnergy (lj b s) Y.sites := by
    rw [sY]
    exact Hexagonal.energy ha hd _
  have below : BddBelow (Set.range (enthalpy (lj b s) D.pStar)) := by
    refine ⟨e, ?_⟩
    rintro _ ⟨Z, rfl⟩
    have vol : 0 ≤ Z.volume := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    exact (floor Z).trans (le_add_of_nonneg_right (mul_nonneg hp vol))
  have value (Z : Periodic) : bulk (lj b s) D.pStar - D.pStar * Z.volume ≤ Z.energy (lj b s) :=
    sub_le_iff_le_add.mpr (ciInf_le below Z)
  constructor
  · rw [← vX, ← vY]
    exact volume_shares hX hY sX sY
  · refine shares_mono ?_ ?_ (energy_shares hb hs floor hX hY sX sY)
    · rw [← eX, Classification.fccE, ← vX]
      exact value X
    · rw [← eY, Classification.hcpE, ← vY]
      exact value Y

/-- The phase diagram bounds the energy per particle from below. -/
theorem phase_floor {b : ℝ} {D : ℝ → Branches} {T : ℝ → PathData} (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, ∃ e : ℝ, ∀ X : Periodic, e ≤ X.energy (lj b s) := by
  obtain ⟨C, c, d, B, p₀, _, sc, all⟩ := data
  filter_upwards [all] with s hs
  obtain ⟨a, est⟩ := hs.2 0 le_rfl
  refine ⟨((T s).model 0).best / (T s).scale b s 0, fun X => ?_⟩
  have unit : 0 < (T s).scale b s 0 := Real.rpow_pos_of_pos a.unit_pos _
  rw [div_le_iff₀' unit]
  have h := (a.comparison sc est X).1
  rwa [enthalpy, zero_mul, add_zero] at h

/-- The volume and energy comparisons at coexistence follow from the phase diagram. -/
theorem comparisons_of_phase {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, Classification.comparisons (lj b s) (D s) := by
  have star := coexistence_proof b hb D T data
  have low := phase_floor data
  obtain ⟨C, c, d, B, p₀, _, _, all⟩ := data
  filter_upwards [star, low, all, eventually_gt_atTop 4] with s hp floor hs four
  obtain ⟨e, he⟩ := floor
  obtain ⟨hf, ha, hd⟩ := (hs.2 _ hp.1.le).1.positive
  exact comparisons_of_floor hb four he hp.1.le hf ha hd

end Crystal.Limits
