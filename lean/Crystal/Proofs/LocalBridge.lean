-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Classification
public import Crystal.Proofs.Slabs

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Defects

/-- The same normalized estimates and geometry are used in the periodic
problem and in each padded sample. -/
def charts (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData) : Prop :=
  ∃ (C : Charts) (c d B p₀ : ℝ), C.valid ∧ Scales c d B p₀ ∧
    ∀ᶠ s : ℝ in atTop, BranchEstimates b s (D s) (T s) ∧
      ∀ p : ℝ, 0 ≤ p → AtPressure b s p (D s) (T s) C ∧
        Estimates C c d B p₀ ((T s).model p) ∧
        fixedFit (winning (D s) p) ((T s).unitLength p) C ((T s).model p)

variable {b : ℝ} {D : ℝ → Branches} {T : ℝ → PathData}

theorem periodic (data : charts b D T) : phaseData b D T := by
  obtain ⟨C,c,d,B,p₀,hc,sc,all⟩ := data
  refine ⟨C,c,d,B,p₀,hc,sc,all.mono fun s h => ⟨h.1,fun p hp => ?_⟩⟩
  exact ⟨(h.2 p hp).1,(h.2 p hp).2.1⟩

theorem occurrences (hb : 1 < b) (data : charts b D T)
    (shares : ∀ᶠ s : ℝ in atTop, Classification.comparisons (lj b s) (D s)) :
    ∀ᶠ s : ℝ in atTop, LocalInputs (lj b s) (D s) := by
  obtain ⟨C,c,d,B,p₀,hc,sc,all⟩ := data
  filter_upwards [all,shares,eventually_gt_atTop (3:ℝ)] with s hs hsh large
  constructor
  · intro w L S hw hl sample p hp
    obtain ⟨a,e,fit⟩ := hs.2 p hp
    exact boxed hb large hc sc a e fit hw hl sample
  · intro S card
    obtain ⟨a,e,fit⟩ := hs.2 0 le_rfl
    have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
    have star := (hs.1.crossing mono).1
    have winner : winning (D s) 0 = (fun V => V = (D s).H 0) := by
      funext V
      simp [winning,star.le,star.not_ge]
    rw [winner] at fit
    exact free hb large hc sc a e fit card
  · intro w L S hw hl sample
    exact Classification.typical hsh hw hl sample

/-- Geometry enters only at finite neighborhoods and through the two
local comparisons at coexistence. The surface and slab estimates are
deduced from the periodic problem. -/
theorem allClusters (hb : 1 < b) (data : charts b D T)
    (cont : ∀ᶠ s : ℝ in atTop, Bridge.continuousVolumes (D s))
    (shares : ∀ᶠ s : ℝ in atTop, Classification.comparisons (lj b s) (D s)) :
    clusterData b D :=
  Bridge.clusters hb (periodic data) cont (Surface.fromPhase hb (periodic data))
    (boundaryFromPhase hb (periodic data)) (occurrences hb data shares)

end Defects

end Crystal
