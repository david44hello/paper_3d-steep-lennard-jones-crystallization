-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.Statements
public import Crystal.Cut.Facts
public import Crystal.Volume.FluxBound
public import Crystal.Cut.VolumeBalance
public import Crystal.Cut.VolumeChart
import Mathlib

/-!
# Layers around the deficient sites

Far from sites with fewer than twelve contacts all local estimates hold. The mass of a layer is
compared with the number of deficient and added sites, and with the volume of a period.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Sums
open MeasureTheory Tiling Hales Volume
open scoped Classical

/-- The points with fewer than twelve contacts. -/
def deficient (S : Set Point) (δ : ℝ) : Set Point :=
  {x | x ∈ S ∧ {y | y ∈ S ∧ y ≠ x ∧ dist x y ≤ 1 + δ}.ncard < 12}

theorem deficient_inv {P : Periodic} {δ : ℝ} : InvSet P (deficient P.sites δ) := by
  intro v hv x
  have e : {y | y ∈ P.sites ∧ y ≠ x + v ∧ dist (x + v) y ≤ 1 + δ} =
      (· + v) '' {y | y ∈ P.sites ∧ y ≠ x ∧ dist x y ≤ 1 + δ} := by
    ext y
    constructor
    · rintro ⟨hy, ne, d⟩
      refine ⟨y - v, ⟨(sites_inv P v hv _).mp (by rwa [sub_add_cancel]), fun h => ne ?_, ?_⟩,
        sub_add_cancel y v⟩
      · rw [← h, sub_add_cancel]
      · rwa [← dist_add_right _ _ v, sub_add_cancel]
    · rintro ⟨z, ⟨hz, ne, d⟩, rfl⟩
      exact ⟨(sites_inv P v hv z).mpr hz, fun h => ne (add_left_injective v h), by
        rwa [dist_add_right]⟩
  refine and_congr (sites_inv P v hv x) ?_
  rw [e, Set.ncard_image_of_injective _ (add_left_injective v)]

/-- The estimates at a site far from the deficient sites. -/
structure Good (S Λ : Set Point) (ρ C c rad tol : ℝ) (x : Point) : Prop where
  clean : ∀ y ∈ Λ, dist y x ≤ ρ + 3 → y ∈ S
  radial : c * ∑ᶠ j ∈ spokes Λ x, (dist j x - 1) ≤ weight Λ x
  flux : ∑ᶠ h ∈ Λ, |flux Λ x h| ≤ C * ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z x ≤ ρ}, weight Λ z
  chart : ∃ σ g A f, Geo.IsChart S x rad tol σ g A f

/-- Several charts at once. -/
theorem charts (contact : ContactFacts) {k : ℕ} [NeZero k] (r e : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) (he : ∀ i, 0 < e i) : ∃ L₁ δ₀ : ℝ, 0 < L₁ ∧ 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S : Set Point, Separated S → ∀ x ∈ S,
        x ∉ around S (deficient S δ) L₁ → ∀ i, ∃ σ g A f, Geo.IsChart S x (r i) (e i) σ g A f := by
  choose L₀ δ' big pos chart using fun i =>
    fixed_charts contact.twelve contact.kissing (hr i) (he i)
  have Lpos (i : Fin k) : 0 < L₀ i := by linarith only [hr i, big i]
  obtain ⟨m, -, least⟩ := Finset.exists_min_image Finset.univ δ' Finset.univ_nonempty
  refine ⟨∑ i, L₀ i, δ' m, Finset.sum_pos (fun i _ => Lpos i) Finset.univ_nonempty, pos m,
    fun δ hδ hδ' S sep x hx far i => ?_⟩
  refine chart i δ hδ (hδ'.trans (least i (Finset.mem_univ i))) S sep x hx fun y hy d => ?_
  by_contra few
  refine far ⟨hx, y, ⟨hy, not_le.mp few⟩, ?_⟩
  rw [dist_comm]
  exact d.trans (Finset.single_le_sum (fun j _ => (Lpos j).le) (Finset.mem_univ i))

/-- All estimates hold outside a fixed neighborhood of the deficient sites. -/
theorem good_sites (score : ScoreFacts) (contact : ContactFacts) {rad tol : ℝ} (hrad : 0 < rad)
    (htol : 0 < tol) : ∃ L₁ δ₀ ρ C c : ℝ, 0 < L₁ ∧ 0 < δ₀ ∧ 0 ≤ ρ ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S Λ : Set Point, S ⊆ Λ → Saturated (double Λ) → ∀ x ∈ S,
        x ∉ around S (deficient S δ) L₁ → Good S Λ ρ C c rad tol x := by
  obtain ⟨r₁, e₁, c, hr₁, he₁, hc, radial⟩ := radial_bound score.angle score.balance
    score.regions score.quad score.inside
  obtain ⟨ρ, e₂, C, hρ, he₂, bound⟩ := flux_bound score.bound score.star score.angle score.balance
    score.regions score.quad score.inside score.quarter
  obtain ⟨e₃, he₃, fill⟩ := filler_near one_pos
  have hR : 0 < r₁ + ρ + 3 := by linarith only [hr₁, hρ]
  obtain ⟨L₁, δ₀, hL, hδ₀, chart⟩ := charts contact ![r₁, ρ, r₁ + ρ + 3 + 2, rad]
    ![e₁, e₂, e₃, tol]
    (by
      intro i
      fin_cases i
      exacts [hr₁, hρ, by change 0 < r₁ + ρ + 3 + 2; linarith only [hR], hrad])
    (by intro i; fin_cases i; exacts [he₁, he₂, he₃, htol])
  refine ⟨L₁, δ₀, ρ, |C|, c, hL, hδ₀, hρ.le, abs_nonneg C, hc,
    fun δ hδ hδ' S Λ sub sat x hx far => ?_⟩
  have sep := of_double sat
  have all := chart δ hδ hδ' S (fun a ha b hb => sep a (sub ha) b (sub hb)) x hx far
  have clean : ∀ w ∈ Λ, dist w x ≤ r₁ + ρ + 3 → w ∈ S :=
    fill Λ S (r₁ + ρ + 3) hR sub sep x hx (all 2)
  refine ⟨fun y hy d => clean y hy (by linarith only [d, hr₁]), ?_, ?_, all 3⟩
  · refine radial Λ sat x (sub hx) (Charted.enlarge sub (fun y hy d => clean y hy ?_) (all 0))
    change dist y x ≤ r₁ at d
    linarith only [d, hρ]
  · refine (bound Λ sat x (sub hx)
      (Charted.enlarge sub (fun y hy d => clean y hy ?_) (all 1))).trans ?_
    · change dist y x ≤ ρ at d
      linarith only [d, hr₁]
    · exact mul_le_mul_of_nonneg_right (le_abs_self C)
        (finsum_mem_nn fun z hz => weight_nonneg score.bound score.star sat hz.1)

/-! ### The mass of a layer -/

/-- The weights within distance `r` of the deficient sites and of the added sites, with the ideal
volume of each added site. -/
def mass (P U : Periodic) (δ r : ℝ) : ℝ :=
  tot U (around P.sites (deficient P.sites δ) r) (weight U.sites) +
    (tot U (U.sites \ P.sites) (weight U.sites) +
      1 / Real.sqrt 2 * tot U (U.sites \ P.sites) fun _ => 1)

/-- The number of deficient and of added sites. -/
def defects (P U : Periodic) (δ : ℝ) : ℝ :=
  tot U (deficient P.sites δ) (fun _ => 1) + tot U (U.sites \ P.sites) fun _ => 1

theorem ideal_bounds : 1 / 2 ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor
  · exact one_div_le_one_div_of_le (by linarith only [h1]) h2
  · rw [div_le_one (by linarith only [h1])]
    exact h1

section
variable {P U : Periodic} (sub : P.sites ⊆ U.sites) (per : L U ≤ L P)
  (sat : Saturated (double U.sites)) (nn : ∀ x ∈ U.sites, 0 ≤ weight U.sites x) {δ : ℝ}
include sub per sat nn

theorem mass_start {c r : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 252) (hr : 0 ≤ r)
    (gap : ∀ x ∈ U.sites, {j | j ∈ U.sites ∧ j ≠ x ∧ dist j x ≤ 1 + δ}.ncard < 12 →
      c ≤ weight U.sites x) (hδ : δ ≤ 1) : c * defects P U δ ≤ mass P U δ r := by
  have sD : deficient P.sites δ ⊆ U.sites := fun x hx => sub hx.1
  have h := deficient_count (of_double sat) (deficient_inv.mono per)
    ((sites_inv U).diff ((sites_inv P).mono per)) sD Set.sdiff_subset
    (fun x hx => nn x (sD hx)) hc fun x hx far => gap x (sD hx) (by
      have e : {j | j ∈ U.sites ∧ j ≠ x ∧ dist j x ≤ 1 + δ} =
          {y | y ∈ P.sites ∧ y ≠ x ∧ dist x y ≤ 1 + δ} := by
        ext y
        refine ⟨fun hy => ⟨?_, hy.2.1, by rw [dist_comm]; exact hy.2.2⟩,
          fun hy => ⟨sub hy.1, hy.2.1, by rw [dist_comm]; exact hy.2.2⟩⟩
        by_contra not
        have := far y ⟨hy.1, not⟩
        linarith only [this, hy.2.2, hδ]
      rw [e]
      exact hx.2)
  have h1 : tot U (deficient P.sites δ) (weight U.sites) ≤
      tot U (around P.sites (deficient P.sites δ) r) (weight U.sites) := by
    refine tot_mono fun x _ => ?_
    split_ifs with hx hx' hx'
    · exact le_rfl
    · exact absurd ⟨hx.1, x, hx, by rw [dist_self]; exact hr⟩ hx'
    · exact nn x (sub hx'.1)
    · exact le_rfl
  have h2 : 0 ≤ tot U (U.sites \ P.sites) (weight U.sites) := tot_nonneg fun x hx => nn x hx.1
  have h3 : 0 ≤ tot U (U.sites \ P.sites) fun _ => 1 := tot_nonneg fun _ _ => zero_le_one
  have h4 := mul_le_mul_of_nonneg_left h hc.le
  have h5 := mul_le_mul_of_nonneg_right hc' h3
  have h6 := mul_le_mul_of_nonneg_right ideal_bounds.1 h3
  rw [mul_add, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h4
  unfold defects mass
  linarith only [h1, h2, h3, h4, h5, h6]

omit nn in
theorem mass_finish {W r : ℝ} (hW : 0 ≤ W) (hr : 0 ≤ r)
    (top : ∀ x ∈ U.sites, weight U.sites x ≤ W) :
    mass P U δ r ≤ (W * (2 * r + 1) ^ 3 + W + 1) * defects P U δ := by
  have sD : deficient P.sites δ ⊆ U.sites := fun x hx => sub hx.1
  have bound {A : Set Point} (sA : A ⊆ U.sites) :
      tot U A (weight U.sites) ≤ W * tot U A fun _ => 1 := by
    rw [← tot_mul]
    refine tot_mono fun x _ => ?_
    split_ifs with hx
    · rw [mul_one]
      exact top x (sA hx)
    · exact le_rfl
  have h1 := bound (A := around P.sites (deficient P.sites δ) r) fun x hx => sub hx.1
  have h2 := bound (A := U.sites \ P.sites) Set.sdiff_subset
  have h3 := mul_le_mul_of_nonneg_left (around_count (of_double sat) ((sites_inv P).mono per)
    (deficient_inv.mono per) sub sD hr) hW
  have h4 : 0 ≤ tot U (U.sites \ P.sites) fun _ => 1 := tot_nonneg fun _ _ => zero_le_one
  have h5 : 0 ≤ tot U (deficient P.sites δ) fun _ => 1 := tot_nonneg fun _ _ => zero_le_one
  have h6 := mul_le_mul_of_nonneg_right ideal_bounds.2 h4
  have h7 : 0 ≤ W * (2 * r + 1) ^ 3 * tot U (U.sites \ P.sites) fun _ => 1 := by positivity
  have h8 := mul_nonneg hW h5
  unfold defects mass
  linarith only [h1, h2, h3, h5, h6, h7, h8]

omit per sat in
theorem mass_nonneg (r : ℝ) : 0 ≤ mass P U δ r := by
  have h1 : 0 ≤ tot U (around P.sites (deficient P.sites δ) r) (weight U.sites) :=
    tot_nonneg fun x hx => nn x (sub hx.1)
  have h2 : 0 ≤ tot U (U.sites \ P.sites) (weight U.sites) := tot_nonneg fun x hx => nn x hx.1
  have h3 : 0 ≤ tot U (U.sites \ P.sites) fun _ => 1 := tot_nonneg fun _ _ => zero_le_one
  unfold mass
  positivity

omit sub per sat nn in
/-- The weights in the collar are the growth of the mass. -/
theorem mass_growth {r r' : ℝ} (h : r ≤ r') :
    tot U (around P.sites (deficient P.sites δ) r' \ around P.sites (deficient P.sites δ) r)
      (weight U.sites) = mass P U δ r' - mass P U δ r := by
  have e := tot_union (U := U) (Set.disjoint_sdiff_right
    (s := around P.sites (deficient P.sites δ) r)
    (t := around P.sites (deficient P.sites δ) r')) (weight U.sites)
  rw [Set.union_sdiff_cancel (around_mono h)] at e
  unfold mass
  linarith only [e]

/-- The volume of a period, with the sites within distance `r + T` of the deficient sites
separated from the others. -/
theorem layer_volume (bal : TransferBalance) {L₁ ρ C c rad tol r T : ℝ} (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C)
    (good : ∀ x ∈ P.sites, x ∉ around P.sites (deficient P.sites δ) L₁ →
      Good P.sites U.sites ρ C c rad tol x) (hr : L₁ ≤ r) (hT : ρ + 3 ≤ T) :
    1 / Real.sqrt 2 * tot U (around P.sites (deficient P.sites δ) (r + T)) (fun _ => 1) +
        mass P U δ r - C * ((2 * ρ + 1) ^ 3 * (mass P U δ (r + 2 * T) - mass P U δ r)) +
        tot U (P.sites \ around P.sites (deficient P.sites δ) (r + T))
          (fun x => volume.real (ordinary P.sites x)) ≤ U.cellVolume := by
  set D := deficient P.sites δ with hD
  set I := around P.sites D (r + T) with hI
  set F := U.sites \ P.sites with hF
  have iD : InvSet U D := deficient_inv.mono per
  have iP : InvSet U P.sites := (sites_inv P).mono per
  have sI : I ⊆ P.sites := fun x hx => hx.1
  have goodG : ∀ h ∈ P.sites \ I, Good P.sites U.sites ρ C c rad tol h := fun h hh =>
    good h hh.1 fun near => hh.2 (around_mono (by linarith only [hr, hT, hρ]) near)
  have rest : U.sites \ (P.sites \ I) = I ∪ F := by
    ext x
    constructor
    · rintro ⟨hx, not⟩
      by_cases hP : x ∈ P.sites
      · left
        by_contra far
        exact not ⟨hP, far⟩
      · exact .inr ⟨hx, hP⟩
    · rintro (hx | hx)
      · exact ⟨sub (sI hx), fun h => h.2 hx⟩
      · exact ⟨hx.1, fun h => hx.2 h.1⟩
  have disj : Disjoint I F := Set.disjoint_left.mpr fun x hx hx' => hx'.2 (sI hx)
  have b := balance sat bal (G := P.sites \ I) (B := around P.sites D (r + 2 * T) \
      around P.sites D r) (fun x hx => sub hx.1) (iP.diff (around_inv iP iD _))
    (fun x hx => sub hx.1.1) ((around_inv iP iD _).diff (around_inv iP iD _)) nn hρ hC (by
      intro h hh x hx ne
      have g := goodG h hh
      have d : dist x h ≤ 3 := by
        rw [dist_comm]
        exact not_lt.mp fun far => ne (flux_range sat far)
      have xP := g.clean x hx.1 (by linarith only [d, hρ])
      have xI : x ∈ I := by
        by_contra far
        exact hx.2 ⟨xP, far⟩
      refine ⟨g.flux, fun z hz dz => ?_⟩
      have zP := g.clean z hz (by linarith only [dz])
      refine ⟨?_, fun near => hh.2 ?_⟩
      · refine around_mono (by linarith only [hT]) (around_move xI zP (t := ρ + 3) ?_)
        have := dist_triangle z h x
        rw [dist_comm h x] at this
        linarith only [this, dz, d]
      · refine around_mono (by linarith only [hT]) (around_move near hh.1 (t := ρ) ?_)
        rwa [dist_comm])
  rw [mass_growth (by linarith only [hT, hρ]), rest, tot_union disj,
    tot_union disj, tot_union disj] at b
  have grow : tot U (around P.sites D r) (weight U.sites) ≤ tot U I (weight U.sites) := by
    refine tot_mono fun x _ => ?_
    split_ifs with hx hx' hx'
    · exact le_rfl
    · exact absurd (around_mono (by linarith only [hT, hρ]) hx) hx'
    · exact nn x (sub hx'.1)
    · exact le_rfl
  have cells : tot U (P.sites \ I) (fun x => volume.real (ordinary P.sites x)) =
      tot U (P.sites \ I) (fun x => volume.real (ordinary U.sites x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · beta_reduce
      rw [ordinary_remove sub ((ordinary_partition sat).2.2 x (sub hx.1)) fun y hy d =>
        (goodG x hx).clean y hy (by linarith only [d, hρ])]
    · rfl
  have total := ordinary_total sat
  have whole : U.sites = (P.sites \ I) ∪ (I ∪ F) := by
    rw [← rest, Set.union_sdiff_cancel fun x hx => sub hx.1]
  have parts := tot_union (U := U) (A := P.sites \ I) (B := I ∪ F)
    (Set.disjoint_left.mpr fun x hx hx' => by
      rcases hx' with h | h
      · exact hx.2 h
      · exact h.2 hx.1) fun x => volume.real (ordinary U.sites x)
  rw [← whole, total, tot_union disj] at parts
  rw [cells, parts]
  unfold mass at b ⊢
  linarith only [b, grow]

end

end Crystal.Defect.Sums
