-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Slabs
public import Crystal.Proofs.BranchLink

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- All three density conclusions follow from the pressure comparison
and continuity of the winning volume curves. No local-order estimate is used. -/
theorem cubesFromPhase {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) (cont : ∀ᶠ s : ℝ in atTop, Bridge.continuousVolumes (D s)) :
    ∀ᶠ s : ℝ in atTop,
      (∀ w : ℝ, 0 < w → inCubes (lj b s) w (dualEnergy (lj b s) w)) ∧
      (∀ w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar),
        inCubes (lj b s) w (bulk (lj b s) (D s).pStar - (D s).pStar*w)) ∧
      (∀ w : ℝ, (D s).vH 0 ≤ w → inCubes (lj b s) w (bulk (lj b s) 0)) := by
  filter_upwards [Bridge.branches hb data cont,boundaryFromPhase hb data] with s br bd
  have lim {w p : ℝ} (hw : 0 < w) (hp : 0 ≤ p)
      (h : trial (lj b s) w (bulk (lj b s) p - p*w)) :
      inCubes (lj b s) w (bulk (lj b s) p - p*w) := by
    apply h.limit (p := p) (bd _ hw)
    intro X
    rw [sub_add_cancel]
    exact br.lower p hp X
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨p,hp,h⟩ := coveringTrial br hw
    rw [h.dual br hp]
    exact lim hw hp h
  · exact fun _ hw => lim (br.posF.trans_le hw.1) br.positive.le (coexistenceTrial br hw)
  · intro w hw
    have hp := (br.posF.trans br.jump).trans_le (br.decrease.trans hw)
    simpa using lim hp le_rfl (vacuumTrial br hw)

end Crystal
