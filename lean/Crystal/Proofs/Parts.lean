-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All
public import Crystal.Defs.Pressure
public import Crystal.Defs.Limits
public import Crystal.Proofs.Asymptotic
public import Crystal.Proofs.Riesz
public import Crystal.Proofs.Local

/-!
# The parts of the main theorems

Each part of Theorems 1.1, 1.2, 1.3 and 6.1, from the estimates that its proof uses. The complete
theorems are in `Crystal.Paper.Statements`.
-/

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology

/-- Theorem 1.1(a), from the estimates in `phaseData`. -/
theorem low_pressure (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      ∀ p : ℝ, 0 ≤ p → p < (D s).pStar → winners b s p ((D s).H p) :=
  low_pressure_proof b hb D T data

/-- Theorem 1.1(b), from the estimates in `phaseData`. -/
theorem coexistence (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      occurs b s (D s).pStar ((D s).H (D s).pStar) ∧
      occurs b s (D s).pStar ((D s).F (D s).pStar) ∧
      (∀ X : Periodic, minimizes b s (D s).pStar X ↔
        congruent X.sites ((D s).H (D s).pStar) ∨ congruent X.sites ((D s).F (D s).pStar)) ∧
      ∀ p : ℝ, 0 ≤ p → occurs b s p ((D s).H p) → occurs b s p ((D s).F p) →
        p = (D s).pStar :=
  coexistence_proof b hb D T data

/-- Theorem 1.1(c), from the estimates in `phaseData`. -/
theorem high_pressure (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      ∀ p : ℝ, (D s).pStar < p → winners b s p ((D s).F p) :=
  high_pressure_proof b hb D T data

/-- Theorem 1.1(d), from the estimates in `phaseData`. -/
theorem volume_drop (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).vF (D s).pStar ∧
      (D s).vF (D s).pStar < (D s).vH (D s).pStar :=
  volume_drop_proof b hb D T data

/-- Theorem 1.1(e), from the estimates in `phaseData`. -/
theorem axial_crossing (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, StrictMonoOn (D s).axis (Set.Ici 0) ∧
      (D s).pAx ∈ Set.Ioo 0 (D s).pStar ∧
      ∀ p : ℝ, 0 ≤ p → ((D s).axis p = ideal ↔ p = (D s).pAx) :=
  axial_crossing_proof b hb D T data

/-- Theorem 1.1(f), from the estimates in `phaseData` and `ScaleLimits`. -/
theorem pressure_equivalent (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (D s).pStar / pressureLead b s) atTop (𝓝 1) :=
  pressure_equivalent_proof b hb D T data terms

/-- Theorem 1.1(g), from the estimates in `phaseData` and `ScaleLimits`. -/
theorem jump_equivalent (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (((D s).vH (D s).pStar - (D s).vF (D s).pStar) /
      (D s).vF (D s).pStar) / volumeLead b s) atTop (𝓝 1) :=
  jump_equivalent_proof b hb D T data terms

/-- Theorem 1.1(h), from the estimates in `phaseData` and `ScaleLimits`. -/
theorem axial_limit (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) (terms : ScaleLimits b D T) :
    Tendsto (fun s => (D s).pAx / (D s).pStar) atTop (𝓝 (b ^ (-b/(b-1)))) :=
  axial_limit_proof b hb D T data terms

/-- Theorem 1.1(i), from the estimates in `phaseData`. The cost of each contact is in normalized
units. Theorem 1.1 in `Crystal.Paper.Statements` gives more: the full bound (6.1) on one cut. -/
theorem interface_cost (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop,
      0 < c * ((T s).model (D s).pStar).J ∧
      ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧
        c * ((T s).model (D s).pStar).J * K.M ≤ K.excess ((T s).model (D s).pStar) :=
  interface_cost_proof b hb D T data

/-- Theorem 1.2(a), from the estimates in `clusterData`. -/
theorem free_surface (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, surfaceConclusion (lj b s) :=
  free_surface_proof b hb D data

/-- Theorem 1.2(b), from the estimates in `clusterData`. -/
theorem cube_dual (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w : ℝ, 0 < w →
      inCubes (lj b s) w (dualEnergy (lj b s) w) :=
  cube_dual_proof b hb D data

/-- Theorem 1.2(c), from the estimates in `clusterData`. -/
theorem cube_segment (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar),
      inCubes (lj b s) w (bulk (lj b s) (D s).pStar - (D s).pStar * w) :=
  cube_segment_proof b hb D data

/-- Theorem 1.2(d), from the estimates in `clusterData`. -/
theorem cube_plateau (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w : ℝ, (D s).vH 0 ≤ w →
      inCubes (lj b s) w (bulk (lj b s) 0) :=
  cube_plateau_proof b hb D data

/-- Theorem 1.2(e), from the estimates in `clusterData`. -/
theorem cube_local (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
      0 < w → sizes w L → samples L S →
      Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
      ∃ p : ℝ, 0 ≤ p ∧ dualEnergy (lj b s) w = bulk (lj b s) p - p*w ∧
        localOrder S (winning (D s) p) :=
  cube_local_proof b hb D data

/-- Theorem 1.2(f), from the estimates in `clusterData`. -/
theorem free_local (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ S : ℕ → Finset Point,
      (∀ᶠ n in atTop, (S n).card = n) →
      Tendsto (fun n => specific (lj b s) S n - freeMin (lj b s) n / n) atTop (𝓝 0) →
      localOrder S (fun T => T = (D s).H 0) :=
  free_local_proof b hb D data

/-- Theorem 1.2(g), from the estimates in `clusterData`. -/
theorem cube_lever (b : ℝ) (hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
      w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar) →
      sizes w L → samples L S →
      Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
      ∃ F, classified (D s) S F ∧
        Tendsto (fun n => frequency (F n) n) atTop (𝓝 (lever (D s) w)) ∧
        Tendsto (fun n => frequency (S n \ F n) n) atTop (𝓝 (1 - lever (D s) w)) :=
  cube_lever_proof b hb D data

/-- Theorem 1.3(a), from the estimates in `gaussianData`. -/
theorem gaussian_periodic (α : ℝ) (hα : 0 < α) (data : gaussianData α) :
    ∀ᶠ w : ℝ in atTop, 0 < w ∧ periodicFCC (gauss α) w :=
  gaussian_periodic_proof α hα data

/-- Theorem 1.3(b), from the estimates in `gaussianData`. -/
theorem gaussian_cubes (α : ℝ) (hα : 0 < α) (data : gaussianData α) :
    ∀ᶠ w : ℝ in atTop, 0 < w ∧ inCubes (gauss α) w (fccEnergy (gauss α) w) :=
  gaussian_cubes_proof α hα data

/-- Theorem 1.3(c), from the estimates in `powerData`. -/
theorem inverse_periodic (data : powerData) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → periodicFCC (power k) w :=
  inverse_periodic_proof data

/-- Theorem 1.3(d), from the estimates in `powerData`. -/
theorem inverse_cubes (data : powerData) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w →
      inCubes (power k) w (fccEnergy (power k) w) :=
  inverse_cubes_proof data

/-- Theorem 1.3(e), from the estimates in `powerData` and `bhsTransfer`. -/
theorem riesz_limit (data : powerData) (bhs : bhsTransfer) :
    ∀ᶠ k : ℝ in atTop, ∀ (d : ℕ) (A : Set (Ambient d)), admissible3 A →
      Tendsto (rieszScaled A k) atTop (𝓝 (unitZeta k / measure3 A ^ (k/3))) :=
  riesz_limit_proof data bhs

end Crystal
