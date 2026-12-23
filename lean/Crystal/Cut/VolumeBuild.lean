-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.VolumeLayer
public import Crystal.Proofs.Pattern
public import Crystal.Defs.Estimates
import Mathlib

/-!
# The cut given by one layer

The cut of a layer satisfies all clauses of the definition, and its counts, volumes and boundary
term are sums over a period of the saturated packing.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Sums
open MeasureTheory Tiling Hales Volume
open scoped Classical

/-! ### Change of scale -/

section
variable {t : ℝ} (ht : 0 < t) (Z : Periodic)

theorem dilate_shift (j : Fin 3 → ℤ) : (Dilate.cell ht Z).shift j = t • Z.shift j := rfl

theorem dilate_mem {x : Point} : t • x ∈ (Dilate.cell ht Z).sites ↔ x ∈ Z.sites := by
  rw [Dilate.sites]
  exact ⟨fun ⟨y, hy, e⟩ => smul_right_injective Point ht.ne' e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem dilate_period {v : Point} (hv : v ∈ L (Dilate.cell ht Z)) : t⁻¹ • v ∈ L Z := by
  obtain ⟨j, rfl⟩ := (shifts _ _).mp hv
  rw [dilate_shift, inv_smul_smul₀ ht.ne']
  exact (shifts _ _).mpr ⟨j, rfl⟩

theorem period_dilate {v : Point} (hv : v ∈ L Z) : t • v ∈ L (Dilate.cell ht Z) := by
  obtain ⟨j, rfl⟩ := (shifts _ _).mp hv
  exact (shifts _ _).mpr ⟨j, rfl⟩

/-- Sums over the original cell are sums over the cell of the saturated packing, up to the ratio
of the volumes. -/
theorem convert_sum {U : Periodic} (sub : (Dilate.cell ht Z).sites ⊆ U.sites)
    (per : L U ≤ L (Dilate.cell ht Z)) {g : Point → ℝ} (hg : Inv Z g) :
    tot U (Dilate.cell ht Z).sites (fun x => g (t⁻¹ • x)) =
      U.cellVolume / (t ^ 3 * Z.cellVolume) * ∑ x ∈ Z.reps, g x := by
  have h := change per sub (g := fun x => g (t⁻¹ • x)) fun v hv x => by
    beta_reduce
    rw [smul_add]
    exact hg _ (dilate_period ht Z hv) _
  have e : ∑ x ∈ (Dilate.cell ht Z).reps, g (t⁻¹ • x) = ∑ x ∈ Z.reps, g x := by
    change ∑ x ∈ Z.reps.image (fun x => t • x), g (t⁻¹ • x) = _
    rw [Finset.sum_image (smul_right_injective Point ht.ne').injOn]
    simp only [inv_smul_smul₀ ht.ne']
  rw [e, Slab.cellVolume] at h
  have pos : 0 < t ^ 3 * Z.cellVolume := mul_pos (pow_pos ht 3) (cell_pos Z)
  rw [div_mul_eq_mul_div, eq_div_iff pos.ne', ← h]
  ring

end

/-! ### The cut -/

/-- The cut whose exceptional sites are those which lie in `I` after dilation. -/
def cutOf (C : Charts) (Y Z : Periodic) (I : Set Point) : Cut where
  Y := Y
  Z := Z
  G := {x | x ∈ Z.sites ∧ (1 + C.η) • x ∉ I}
  cubic := Charted.type C Z.sites
  nbr := fun x =>
    if h : {y | y ∈ Z.sites ∧ x ≠ y ∧ (1 + C.η) * dist x y ≤ 1 + C.δ}.Finite then h.toFinset else ∅

/-- The contribution of one site to the boundary term. -/
def side (K : Cut) (C : Charts) (x : Point) : ℝ :=
  ∑ y ∈ K.nbr x, if Cut.closeTo C K.G x y ∧ Cut.closeTo C (K.Z.sites \ K.G) x y then
    |dist x y - 1| else 0

section
variable {C : Charts} {Y Z : Periodic} {I : Set Point} (ht : 0 < 1 + C.η)
  (sep : Separated (Dilate.cell ht Z).sites)
include ht sep

theorem nbr_mem (x y : Point) : y ∈ (cutOf C Y Z I).nbr x ↔
    y ∈ Z.sites ∧ x ≠ y ∧ (1 + C.η) * dist x y ≤ 1 + C.δ := by
  have fin : {y | y ∈ Z.sites ∧ x ≠ y ∧ (1 + C.η) * dist x y ≤ 1 + C.δ}.Finite := by
    refine ((ball_finite sep (1 + C.δ) ((1 + C.η) • x)).preimage
      (smul_right_injective Point ht.ne').injOn).subset fun y hy => ?_
    refine ⟨(dilate_mem ht Z).mpr hy.1, ?_⟩
    rw [dist_smul₀, Real.norm_of_nonneg ht.le, dist_comm]
    exact hy.2.2
  change y ∈ (if h : {y | y ∈ Z.sites ∧ x ≠ y ∧ (1 + C.η) * dist x y ≤ 1 + C.δ}.Finite then
    h.toFinset else ∅) ↔ _
  rw [dite_eq_left fin, fin.mem_toFinset]
  rfl

theorem nbr_card (x : Point) : ((cutOf C Y Z I).nbr x).card =
    {y | y ∈ (Dilate.cell ht Z).sites ∧ y ≠ (1 + C.η) • x ∧
      dist ((1 + C.η) • x) y ≤ 1 + C.δ}.ncard := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
    (smul_right_injective Point ht.ne')]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (nbr_mem ht sep x z).mp hz
    refine ⟨(dilate_mem ht Z).mpr h1, fun e => h2 (smul_right_injective Point ht.ne' e).symm, ?_⟩
    change dist ((1 + C.η) • x) ((1 + C.η) • z) ≤ _
    rw [dist_smul₀, Real.norm_of_nonneg ht.le]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    rw [Dilate.sites] at h1
    obtain ⟨z, hz, rfl⟩ := h1
    refine ⟨z, (nbr_mem ht sep x z).mpr ⟨hz, fun e => h2 (by rw [e]), ?_⟩, rfl⟩
    change dist ((1 + C.η) • x) ((1 + C.η) • z) ≤ _ at h3
    rwa [dist_smul₀, Real.norm_of_nonneg ht.le] at h3

omit sep in
theorem good_inv (hI : InvSet (Dilate.cell ht Z) I) : InvSet Z (cutOf C Y Z I).G := by
  intro v hv x
  refine and_congr (sites_inv Z v hv x) (not_congr ?_)
  rw [smul_add]
  exact hI _ (period_dilate ht Z hv) _

omit ht sep in
theorem close_inv {S : Set Point} (hS : InvSet Z S) {v : Point} (hv : v ∈ L Z) (x y : Point) :
    Cut.closeTo C S (x + v) (y + v) ↔ Cut.closeTo C S x y := by
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨z - v, (hS v hv _).mp (by rwa [sub_add_cancel]), ?_⟩
    rwa [← dist_add_right x _ v, ← dist_add_right y _ v, sub_add_cancel]
  · rintro ⟨z, hz, h⟩
    exact ⟨z + v, (hS v hv z).mpr hz, by rwa [dist_add_right, dist_add_right]⟩

theorem side_inv (hI : InvSet (Dilate.cell ht Z) I) : Inv Z (side (cutOf C Y Z I) C) := by
  intro v hv x
  have e : (cutOf C Y Z I).nbr (x + v) = ((cutOf C Y Z I).nbr x).image (· + v) := by
    ext y
    rw [nbr_mem ht sep, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨y - v, (nbr_mem ht sep _ _).mpr ⟨(sites_inv Z v hv _).mp (by rwa [sub_add_cancel]),
        fun h => h2 (by rw [h, sub_add_cancel]), ?_⟩, sub_add_cancel y v⟩
      rwa [← dist_add_right x _ v, sub_add_cancel]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (nbr_mem ht sep _ _).mp hz
      exact ⟨(sites_inv Z v hv z).mpr h1, fun h => h2 (add_left_injective v h), by
        rwa [dist_add_right]⟩
  have iG := good_inv (Y := Y) ht hI
  have iB : InvSet Z ((cutOf C Y Z I).Z.sites \ (cutOf C Y Z I).G) := (sites_inv Z).diff iG
  unfold side
  rw [e, Finset.sum_image (add_left_injective v).injOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [close_inv iG hv, close_inv iB hv, dist_add_right]

/-- All clauses of the definition of a cut. -/
theorem valid_cut {X : Periodic} (valid : C.valid) (pr : Pruned X Y Z C.η 10) {L₁ r : ℝ}
    (hr : 0 ≤ r) (hr' : L₁ ≤ r)
    (eI : I = around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) r)
    (deg : ∀ x ∈ (Dilate.cell ht Z).sites,
      {y | y ∈ (Dilate.cell ht Z).sites ∧ y ≠ x ∧ dist x y ≤ 1 + C.δ}.ncard ≤ 12)
    (chart : ∀ x ∈ (Dilate.cell ht Z).sites,
      x ∉ around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) L₁ →
        ∃ σ g A f, Geo.IsChart (Dilate.cell ht Z).sites x (C.collar + 1) (C.ε / 2) σ g A f)
    (small : C.η * (C.collar + 1) ≤ C.ε / 2)
    (count : (cutOf C Y Z I).bad ≤ C.count * (cutOf C Y Z I).deficient.card) :
    (cutOf C Y Z I).valid C X := by
  have hη := valid.2.2.1
  have collar : 0 ≤ C.collar := by
    linarith only [valid.2.2.2.2.1, valid.2.2.2.2.2.1]
  have hI : InvSet (Dilate.cell ht Z) I := by
    rw [eI]
    exact around_inv (sites_inv _) deficient_inv r
  have sh (j : Fin 3 → ℤ) : Z.shift j ∈ L Z := (shifts _ _).mpr ⟨j, rfl⟩
  refine ⟨pr.sites, pr.period, pr.frame, pr.origin, pr.reps, pr.separated, fun x hx => hx.1,
    fun x j => ⟨good_inv ht hI _ (sh j) x, ?_⟩, fun x _ y => nbr_mem ht sep x y,
    fun x hx => ?_, fun x hx => ?_, count⟩
  · exact decide_eq_decide.mpr (Charted.shift_iff C (sites_inv Z _ (sh j)) x true)
  · rw [nbr_card ht sep]
    exact deg _ ((dilate_mem ht Z).mpr hx)
  · have hP := (dilate_mem ht Z).mpr hx.1
    have far : (1 + C.η) • x ∉ deficient (Dilate.cell ht Z).sites C.δ := fun h => hx.2 (by
      rw [eI]
      exact ⟨hP, _, h, by rw [dist_self]; exact hr⟩)
    refine ⟨?_, Charted.type_spec (chart_form_exact C ?_)⟩
    · rw [nbr_card ht sep]
      refine le_antisymm (deg _ hP) ?_
      by_contra few
      exact far ⟨hP, not_le.mp few⟩
    · have h := chart _ hP fun near => hx.2 (by
        rw [eI]
        exact around_mono hr' near)
      rw [Dilate.sites] at h
      exact Charted.contract collar (by linarith only [valid.2.2.2.2.2.2.2.1]) hη small hx.1 h

/-! ### Counts, volumes and the boundary term -/

variable {U : Periodic} (sub : (Dilate.cell ht Z).sites ⊆ U.sites)
  (per : L U ≤ L (Dilate.cell ht Z))
include sub per

omit sep in
/-- Counting sites of the original cell. -/
theorem count_sites {A : Set Point} (hA : InvSet (Dilate.cell ht Z) A)
    (sA : A ⊆ (Dilate.cell ht Z).sites) :
    tot U A (fun _ => 1) = U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) *
      (Z.reps.filter fun x => (1 + C.η) • x ∈ A).card := by
  have h := convert_sum ht Z sub per (g := fun x => if (1 + C.η) • x ∈ A then 1 else 0)
    fun v hv x => by simp only [smul_add, hA _ (period_dilate ht Z hv)]
  rw [Finset.sum_boole] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [smul_inv_smul₀ ht.ne']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sA h1) h2
  · rfl
  · rfl

omit sep in
theorem count_bad (hI : InvSet (Dilate.cell ht Z) I) (sI : I ⊆ (Dilate.cell ht Z).sites) :
    tot U I (fun _ => 1) =
      U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) * (cutOf C Y Z I).bad := by
  rw [count_sites ht sub per hI sI]
  congr 3
  refine Finset.filter_congr fun x hx => ?_
  have : x ∈ Z.sites := Copies.rep hx
  exact ⟨fun h h' => h'.2 h, fun h => by
    by_contra not
    exact h ⟨this, not⟩⟩

theorem count_deficient :
    tot U (deficient (Dilate.cell ht Z).sites C.δ) (fun _ => 1) =
      U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) * (cutOf C Y Z I).deficient.card := by
  rw [count_sites ht sub per deficient_inv fun x hx => hx.1]
  congr 3
  refine Finset.filter_congr fun x hx => ?_
  have hx' := (dilate_mem ht Z).mpr (Copies.rep hx)
  rw [nbr_card ht sep]
  exact ⟨fun h => h.2, fun h => ⟨hx', h⟩⟩

omit sep in
/-- The volume of the regular cells. -/
theorem count_volume (hI : InvSet (Dilate.cell ht Z) I) :
    tot U ((Dilate.cell ht Z).sites \ I)
        (fun x => volume.real (ordinary (Dilate.cell ht Z).sites x)) =
      U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) *
        ((1 + C.η) ^ 3 * (cutOf C Y Z I).regularVolume) := by
  have iG := good_inv (Y := Y) ht hI
  have h := convert_sum ht Z sub per (g := fun x => if x ∈ (cutOf C Y Z I).G then
      (1 + C.η) ^ 3 * volume.real (ordinary Z.sites x) else 0) fun v hv x => by
    have e : volume.real (ordinary Z.sites (x + v)) = volume.real (ordinary Z.sites x) := by
      rw [ordinary_inv Z hv, measureReal_def, measureReal_def, Set.image_add_right,
        measure_preimage_add_right]
    simp only [iG v hv x, e]
  rw [← Finset.sum_filter, ← Finset.mul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
  have back : (1 + C.η) • (1 + C.η)⁻¹ • x = x := smul_inv_smul₀ ht.ne' x
  have mem : (1 + C.η)⁻¹ • x ∈ (cutOf C Y Z I).G ↔ x ∈ (Dilate.cell ht Z).sites \ I := by
    refine and_congr ?_ (not_congr ?_)
    · rw [← dilate_mem ht Z, back]
    · rw [back]
  have vol : volume.real (ordinary (Dilate.cell ht Z).sites x) =
      (1 + C.η) ^ 3 * volume.real (ordinary Z.sites ((1 + C.η)⁻¹ • x)) := by
    rw [Dilate.sites, ← ordinary_dilate ht, back]
  beta_reduce
  rw [mem, vol]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.1 h2
  · rfl
  · rfl

/-- The boundary term is bounded by the weights in the collar. -/
theorem count_boundary (sat : Saturated (double U.sites)) (valid : C.valid)
    {ρ F c rad tol L₁ r T : ℝ} (hc : 0 < c) (hr : L₁ ≤ r) (hT : 2 * C.L + 4 ≤ T)
    (eI : I = around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) (r + T))
    (deg : ∀ x ∈ (Dilate.cell ht Z).sites,
      {y | y ∈ (Dilate.cell ht Z).sites ∧ y ≠ x ∧ dist x y ≤ 1 + C.δ}.ncard ≤ 12)
    (good : ∀ x ∈ (Dilate.cell ht Z).sites,
      x ∉ around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) L₁ →
        Good (Dilate.cell ht Z).sites U.sites ρ F c rad tol x) :
    U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) * (2 * (cutOf C Y Z I).boundary C) ≤
      1 / c * (mass (Dilate.cell ht Z) U C.δ (r + 2 * T) - mass (Dilate.cell ht Z) U C.δ r) +
        12 * C.η * tot U (around (Dilate.cell ht Z).sites
          (deficient (Dilate.cell ht Z).sites C.δ) (r + 2 * T)) fun _ => 1 := by
  obtain ⟨hδ, hδ', hη, hη', hL, -⟩ := valid
  set P := Dilate.cell ht Z with hP
  set D := deficient P.sites C.δ with hD
  set K := cutOf C Y Z I with hK
  have T0 : 0 ≤ T := by linarith only [hT, hL]
  have hI : InvSet P I := by
    rw [eI]
    exact around_inv (sites_inv _) deficient_inv _
  have twice : 2 * K.boundary C = ∑ x ∈ Z.reps, side K C x := by
    unfold Cut.boundary side
    change 2 * ((∑ x ∈ Z.reps, _) / 2) = _
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  rw [twice, ← convert_sum ht Z sub per (side_inv ht sep hI), ← mass_growth
    (by linarith only [T0] : r ≤ r + 2 * T)]
  have grow : tot U (around P.sites D (r + 2 * T) \ around P.sites D r) (fun _ => 1) ≤
      tot U (around P.sites D (r + 2 * T)) fun _ => 1 := by
    refine tot_mono fun x _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact zero_le_one
    · exact le_rfl
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left grow (by positivity)))
  rw [← tot_mul, ← tot_mul, ← tot_add]
  refine tot_mono fun w _ => ?_
  split_ifs with hw hb hb
  · -- a site in the collar
    beta_reduce
    rw [Dilate.sites] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    beta_reduce at hb ⊢
    rw [inv_smul_smul₀ ht.ne', mul_one]
    have hX := (dilate_mem ht Z).mpr hx
    have g := good _ hX fun near => hb.2 (around_mono hr near)
    have fin : (spokes U.sites ((1 + C.η) • x)).Finite :=
      (ball_finite (of_double sat) (11 / 10) _).subset fun y hy => ⟨hy.1, hy.2.2⟩
    have card : ((K.nbr x).card : ℝ) ≤ 12 := by
      rw [hK, nbr_card ht sep]
      exact_mod_cast deg _ hX
    have scaled (y : Point) : dist ((1 + C.η) • y) ((1 + C.η) • x) = (1 + C.η) * dist x y := by
      rw [dist_smul₀, Real.norm_of_nonneg ht.le, dist_comm]
    have large (y : Point) (hy : y ∈ K.nbr x) : 1 ≤ (1 + C.η) * dist x y := by
      obtain ⟨h1, h2, -⟩ := (nbr_mem ht sep x y).mp hy
      rw [← scaled]
      exact sep _ ((dilate_mem ht Z).mpr h1) _ hX fun e =>
        h2 (smul_right_injective Point ht.ne' e).symm
    have term (y : Point) (hy : y ∈ K.nbr x) :
        (if Cut.closeTo C K.G x y ∧ Cut.closeTo C (K.Z.sites \ K.G) x y then |dist x y - 1|
          else 0) ≤ (dist ((1 + C.η) • y) ((1 + C.η) • x) - 1) + C.η := by
      have h := large y hy
      rw [scaled]
      split_ifs
      · refine abs_le.mpr ⟨?_, ?_⟩
        · by_contra lt
          push Not at lt
          have h2 : (1 + C.η) * (dist x y) ≤ (1 + C.η) * (2 - (1 + C.η) * dist x y - C.η) :=
            mul_le_mul_of_nonneg_left (by linarith only [lt]) ht.le
          nlinarith only [h2, h, hη, mul_nonneg hη.le (sub_nonneg.mpr h)]
        · have := mul_nonneg hη.le (dist_nonneg (x := x) (y := y))
          linarith only [this, hη]
      · linarith only [h, hη]
    have sum : ∑ y ∈ K.nbr x, (dist ((1 + C.η) • y) ((1 + C.η) • x) - 1) ≤
        ∑ᶠ j ∈ spokes U.sites ((1 + C.η) • x), (dist j ((1 + C.η) • x) - 1) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ fin,
        ← Finset.sum_image (g := fun y : Point => (1 + C.η) • y)
          (f := fun j => dist j ((1 + C.η) • x) - 1) (smul_right_injective Point ht.ne').injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨h1, h2, h3⟩ := (nbr_mem ht sep x y).mp hy
        refine fin.mem_toFinset.mpr ⟨sub ((dilate_mem ht Z).mpr h1),
          fun e => h2 (smul_right_injective Point ht.ne' e).symm, ?_⟩
        rw [scaled]
        linarith only [h3, hδ']
      · obtain ⟨h1, h2, -⟩ := fin.mem_toFinset.mp hj
        have := of_double sat j h1 _ (sub hX) h2
        linarith only [this]
    have rad : ∑ᶠ j ∈ spokes U.sites ((1 + C.η) • x), (dist j ((1 + C.η) • x) - 1) ≤
        1 / c * weight U.sites ((1 + C.η) • x) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact g.radial
    calc side K C x ≤ ∑ y ∈ K.nbr x, ((dist ((1 + C.η) • y) ((1 + C.η) • x) - 1) + C.η) :=
          Finset.sum_le_sum term
      _ = ∑ y ∈ K.nbr x, (dist ((1 + C.η) • y) ((1 + C.η) • x) - 1) + (K.nbr x).card * C.η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (sum.trans rad) (mul_le_mul_of_nonneg_right card hη.le)
  · -- no boundary term outside the collar
    rw [Dilate.sites] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    beta_reduce at hb ⊢
    rw [inv_smul_smul₀ ht.ne']
    have hX := (dilate_mem ht Z).mpr hx
    refine le_of_eq (Finset.sum_eq_zero fun y hy => ite_eq_right ?_)
    rintro ⟨⟨a, ha, da⟩, e, ⟨he, he'⟩, de⟩
    refine hb ?_
    obtain ⟨h1, h2, h3⟩ := (nbr_mem ht sep x y).mp hy
    have short : dist x y ≤ 2 := by
      have := mul_nonneg hη.le (dist_nonneg (x := x) (y := y))
      linarith only [this, h3, hδ']
    have close {z : Point} (h : min (dist x z) (dist y z) ≤ C.L) :
        dist ((1 + C.η) • x) ((1 + C.η) • z) ≤ T := by
      have d : dist x z ≤ C.L + 2 := by
        rcases min_le_iff.mp h with h | h
        · linarith only [h]
        · linarith only [h, short, dist_triangle x y z]
      rw [dist_smul₀, Real.norm_of_nonneg ht.le]
      have l2 : 1 + C.η ≤ 2 := by linarith only [hη', hδ']
      have := mul_le_mul l2 d dist_nonneg (zero_le_two)
      linarith only [this, hT]
    have eIn : (1 + C.η) • e ∈ around P.sites D (r + T) := by
      rw [← eI]
      by_contra far
      exact he' ⟨he, far⟩
    refine ⟨around_mono (by linarith only) (around_move eIn hX (close de)), fun near => ha.2 ?_⟩
    rw [eI]
    refine around_move near ((dilate_mem ht Z).mpr ha.1) ?_
    rw [dist_comm]
    exact close da
  · -- added sites do not contribute
    refine absurd ?_ hw
    exact hb.1.1
  · exact le_rfl

end

end Crystal.Defect.Sums
