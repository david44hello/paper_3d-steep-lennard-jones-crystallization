-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.All
public import Crystal.Main.Assembly
public import Crystal.Proofs.Parts
public import Crystal.Proofs.RieszAttain

/-!
# The main theorems

Theorems 1.1, 1.2, 1.3 and 6.1, with the same statements as in `RegistryChallenge.lean`. All
definitions are in `Crystal.Defs.All`. The hypotheses are published theorems of others: facts about
the packing score (`ScoreFacts`), the kissing number and packings with twelve contacts
(`ContactFacts`), and the asymptotics of the discrete Riesz energy (`RieszTransfer`).
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Filter Topology MeasureTheory Defect
open scoped Classical NNReal

/-! ### Proofs from the data -/

theorem isLeast_boxMin {W : Potential} {w : ℝ} (h : BoundaryEstimates W w) {L : ℕ → ℝ}
    (hL : sizes w L) : ∀ᶠ n in atTop, IsLeast (boxValues W n (L n)) (boxMin W L n) := by
  filter_upwards [h.attain L hL] with n hn
  obtain ⟨e, he⟩ := hn
  rwa [boxMin, he.csInf_eq]

theorem phaseDiagram {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) (terms : ScaleLimits b D T) : PhaseDiagram b D T where
  bounded := by
    filter_upwards [Limits.phase_floor data] with s hs p hp
    obtain ⟨e, he⟩ := hs
    refine ⟨e, ?_⟩
    rintro _ ⟨X, rfl⟩
    have : 0 ≤ X.volume := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    exact (he X).trans (le_add_of_nonneg_right (mul_nonneg hp this))
  low := low_pressure b hb D T data
  coexistence := (coexistence b hb D T data).mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  high := (high_pressure b hb D T data).mono fun _ h => h.2
  drop := volume_drop b hb D T data
  axial := axial_crossing b hb D T data
  pressure := pressure_equivalent b hb D T data terms
  jump := jump_equivalent b hb D T data terms
  axialPressure := axial_limit b hb D T data terms
  interface := by
    obtain ⟨C, c, d, B, p₀, hc, sc, all⟩ := data
    refine ⟨C, c, hc, sc.cpos, ?_⟩
    have low := low_pressure b hb D T ⟨C, c, d, B, p₀, hc, sc, all⟩
    filter_upwards [all, low] with s h hp
    have e := (h.2 _ hp.1.le).2
    exact ⟨fun p hp' => (h.2 p hp').1, mul_pos sc.cpos e.tail, fun X => Assembly.assemble sc e X⟩

theorem clusters_of_data {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} (data : clusterData b D) :
    Clusters b D where
  free := by
    filter_upwards [data, free_surface b hb D data] with s h hs
    exact ⟨fun n hn => ⟨hs.1 n hn, fun e he => csInf_le (h.surface.feasible n hn).2 he⟩, hs.2⟩
  attained := data.mono fun _ h w hw _ hL => isLeast_boxMin (h.boundary w hw) hL
  cubes := (cube_dual b hb D data).mono fun _ h w hw L hL => (h w hw L hL).2
  dual := by
    filter_upwards [data] with s h w hw
    obtain ⟨p, hp, tr⟩ := coveringTrial h.branch hw
    refine ⟨⟨p, hp, tr.dual h.branch hp⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [tr.dual h.branch hp]
    obtain ⟨X, Y, t, ht, ht', hv, he⟩ := tr
    have left := mul_le_mul_of_nonneg_left (h.branch.lower q hq X) ht
    have right := mul_le_mul_of_nonneg_left (h.branch.lower q hq Y) (sub_nonneg.mpr ht')
    have volume := mul_le_mul_of_nonneg_left hv hq
    unfold enthalpy at left right
    linarith only [left, right, he, volume]
  segment := by
    filter_upwards [data] with s h w hw
    exact (coexistenceTrial h.branch hw).dual h.branch h.branch.positive.le
  plateau := by
    filter_upwards [data] with s h w hw
    simpa using (vacuumTrial h.branch hw).dual h.branch le_rfl
  cubeOrder := cube_local b hb D data
  freeOrder := free_local b hb D data
  leverRule := cube_lever b hb D data

/-- Theorem 1.1, the pressure phase diagram: for each `b > 1` and all large `s` the enthalpy per
particle is minimized exactly by relaxed HCP below one positive pressure, by relaxed FCC above it
and by both at it. -/
theorem theorem_1_1 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    ∃ (D : ℝ → Branches) (T : ℝ → PathData), PhaseDiagram b D T := by
  obtain ⟨D, T, phase, terms, _⟩ := exists_data score contact hb
  exact ⟨D, T, phaseDiagram hb phase terms⟩

/-- Theorem 1.2, unrestricted clusters: for the crystals of Theorem 1.1, the minimal energies of `n`
particles in space and in cubes have the stated limits, and nearly minimizing clusters look locally
like the winning crystals. -/
theorem theorem_1_2 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    ∃ (D : ℝ → Branches) (T : ℝ → PathData), PhaseDiagram b D T ∧ Clusters b D := by
  obtain ⟨D, T, phase, terms, data⟩ := exists_data score contact hb
  exact ⟨D, T, phaseDiagram hb phase terms, clusters_of_data hb data⟩

/-- Theorem 1.3 for the Gaussian: at low density FCC is the unique periodic minimizer, and its
energy per particle is the limit of the minimal energies per particle in cubes. -/
theorem theorem_1_3_gaussian (score : ScoreFacts) (contact : ContactFacts) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ w : ℝ in atTop, periodicFCC (gauss α) w ∧ ∀ L, sizes w L →
      (∀ᶠ n in atTop, IsLeast (boxValues (gauss α) n (L n)) (boxMin (gauss α) L n)) ∧
        Tendsto (boxMin (gauss α) L) atTop (𝓝 (fccEnergy (gauss α) w)) := by
  have data : gaussianData α := gaussianFromFamily (exists_family score contact true) hα
  filter_upwards [data, gaussian_periodic α hα data, gaussian_cubes α hα data] with w h h₁ h₂
  exact ⟨h₁.2, fun L hL => ⟨isLeast_boxMin h.boundary hL, (h₂.2 L hL).2⟩⟩

/-- Theorem 1.3 for inverse powers with large exponent: at every density FCC is the unique periodic
minimizer, and its energy per particle is the limit of the minimal energies per particle in
cubes. -/
theorem theorem_1_3_power (score : ScoreFacts) (contact : ContactFacts) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → periodicFCC (power k) w ∧ ∀ L, sizes w L →
      (∀ᶠ n in atTop, IsLeast (boxValues (power k) n (L n)) (boxMin (power k) L n)) ∧
        Tendsto (boxMin (power k) L) atTop (𝓝 (fccEnergy (power k) w)) := by
  have data : powerData := powerFromFamily (exists_family score contact false)
  filter_upwards [data, inverse_periodic data, inverse_cubes data] with k h h₁ h₂ w hw
  exact ⟨h₁ w hw, fun L hL => ⟨isLeast_boxMin (h w hw).boundary hL, (h₂ w hw L hL).2⟩⟩

/-- Theorem 1.3 for compact rectifiable sets: for large exponents the constant in the asymptotics of
the minimal Riesz energy is the zeta function of FCC. -/
theorem theorem_1_3_riesz (score : ScoreFacts) (contact : ContactFacts) (riesz : RieszTransfer) :
    ∀ᶠ k : ℝ in atTop, ∀ (d : ℕ) (A : Set (Ambient d)), Rectifiable3 A →
      (∀ n, IsLeast {e | ∃ S : Finset (Ambient d), S.card = n ∧ (S : Set (Ambient d)) ⊆ A ∧
        pairSum (power k) S = e} (rieszMin A k n)) ∧
      Tendsto (rieszScaled A k) atTop (𝓝 (unitZeta k / (μHE[3] A).toReal ^ (k/3))) := by
  have data : powerData := powerFromFamily (exists_family score contact false)
  filter_upwards [data, eventually_gt_atTop (3 : ℝ)] with k hk hk3
  obtain ⟨C, hc, hall⟩ := riesz k hk3
  have hC := tendsto_nhds_unique hc (Riesz.identify k (hk 1 zero_lt_one))
  refine fun d A hA => ⟨fun n => ?_, hC ▸ hall d A hA⟩
  have hi : A.Infinite := by
    intro hf
    let _ : NullSingletonClass (μH[((3 : ℕ) : ℝ)] : Measure (Ambient d)) :=
      Measure.nullSingletonClass_hausdorff _ (by norm_num)
    have zero : (μHE[3] : Measure (Ambient d)) A = 0 := by
      rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
        hf.measure_zero _, smul_zero]
    exact hA.2.1.ne' zero
  obtain ⟨S, hs, hS, hmin⟩ := CompactPairs.powerMinimum hA.1 hi (zero_lt_three.trans hk3) n
  have least : IsLeast {e | ∃ S : Finset (Ambient d), S.card = n ∧
      (S : Set (Ambient d)) ⊆ A ∧ pairSum (power k) S = e} (pairSum (power k) S) := by
    refine ⟨⟨S, hs, hS, rfl⟩, ?_⟩
    rintro _ ⟨U, hU, hUA, rfl⟩
    exact hmin U hU hUA
  rwa [rieszMin, least.csInf_eq]

/-- Theorem 6.1, the quantitative periodic inequality: for all large `s` every periodic set has one
cut on which the volume bound (5.1) holds and the excess enthalpy pays for the defects, the strain
and the interfaces. -/
theorem theorem_6_1 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    periodicBound b :=
  Defect.theorem_6_1 score contact hb

end Crystal.Main
