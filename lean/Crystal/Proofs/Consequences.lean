-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Relaxation

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Deductions
variable {b : ℝ} {C : Charts} {D : ℝ → Branches} {T : ℝ → PathData}

/-- A single set of branch and cut estimates suffices for all pressure
conclusions. The local hypotheses are only needed for particle sampling. -/
theorem clusters (hb : 1 < b) (a : path b D T C)
    (fit : ∀ᶠ s : ℝ in atTop, ∀ p, 0 ≤ p →
      Defects.fixedFit (winning (D s) p) ((T s).unitLength p) C ((T s).model p))
    (shares : ∀ᶠ s : ℝ in atTop, Classification.comparisons (lj b s) (D s)) :
    clusterData b D :=
  Defects.allClusters hb (charts hb a fit) (volumesFromPhase hb (pressure hb a).1) shares

/-- Joint phase diagram for all sufficiently large real exponents, with
one choice of transition pressure for the whole diagram at that exponent. -/
theorem diagram (hb : 1 < b) (a : path b D T C) :
    ∀ᶠ s : ℝ in atTop, ∃ p : ℝ, 0 < p ∧ p = (D s).pStar ∧
      (∀ q, 0 ≤ q → q < p → winners b s q ((D s).H q)) ∧
      occurs b s p ((D s).H p) ∧ occurs b s p ((D s).F p) ∧
      (∀ X, minimizes b s p X ↔ congruent X.sites ((D s).H p) ∨ congruent X.sites ((D s).F p)) ∧
      (∀ q, p < q → winners b s q ((D s).F q)) ∧
      0 < (D s).vF p ∧ (D s).vF p < (D s).vH p ∧
      StrictMonoOn (D s).axis (Set.Ici 0) ∧ (D s).pAx ∈ Set.Ioo 0 p ∧
      (∀ q : ℝ, 0 ≤ q → ((D s).axis q = ideal ↔ q = (D s).pAx)) := by
  have h := (pressure hb a).1
  filter_upwards [low_pressure_proof b hb D T h,coexistence_proof b hb D T h,
    high_pressure_proof b hb D T h,volume_drop_proof b hb D T h,
    axial_crossing_proof b hb D T h] with s lo both hi vol ax
  exact ⟨(D s).pStar,lo.1,rfl,lo.2,both.2.1,both.2.2.1,both.2.2.2.1,
    hi.2,vol.1,vol.2,ax⟩

/-- No independent box or supporting-pressure hypotheses are used here. -/
theorem repulsion (inverse : pure false) (gaussian : pure true) :
    powerData ∧ ∀ α : ℝ, 0 < α → gaussianData α :=
  ⟨powerFromFamily (family inverse),fun _ h => gaussianFromFamily (family gaussian) h⟩

end Deductions

end Crystal
