-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Radius

variable {b s p a d z : ℝ} {D : Branches}

theorem rescaleF (hz : 0 < z) (k : ℝ) :
    (Cubic.lattice hz).energy (power k) = z^(-k) * siteEnergy (power k) (fcc 1) := by
  have he := Dilate.fcc_site (W := power k) (V := power k) (m := z^(-k))
    hz (fun r hr => Real.mul_rpow hz.le hr.le) 1
  rw [mul_one] at he
  rw [← he]
  exact Cubic.invariant _ ((Cubic.sites hz).symm ▸ congruent_self _)

theorem fccPath (hb : 1 < b) (hs : 3 < s) (star : 0 < D.pStar)
    (opt : ∀ p ≥ D.pStar, ∃ hz : 0 < D.f p,
      ∀ Y, enthalpy (lj b s) p (Cubic.lattice hz) ≤ enthalpy (lj b s) p Y) :
    ContinuousOn D.vF (Set.Ici D.pStar) := by
  have hf : ContinuousOn D.f (Set.Ici D.pStar) := by
    apply continuous (A := fun _ => siteEnergy (power (b*s)) (fcc 1))
      (B := fun _ => siteEnergy (power s) (fcc 1))
      (V := fun _ => 1 / Real.sqrt 2) hb hs continuousOn_const continuousOn_const continuousOn_const
    intro p hp
    obtain ⟨hz,low⟩ := opt p hp
    refine ⟨star.le.trans hp, powerPos (Cubic.sites zero_lt_one) hs (Cubic.origin 1),
      by positivity,hz,root hb hs low hz (rescaleF hz _) (rescaleF hz _) ?_⟩
    rw [Cubic.volume]
    ring
  exact (hf.pow 3).div_const _

def ratio (D : Branches) (p : ℝ) := D.d p / D.a p

theorem hcpPath (hb : 1 < b) (hs : 3 < s)
    (axis : ContinuousOn D.axis (Set.Ici 0))
    (opt : ∀ p ∈ Set.Icc 0 D.pStar, ∃ (ha : 0 < D.a p) (hd : 0 < D.d p),
      ∀ Y, enthalpy (lj b s) p (Hexagonal.cell ha hd) ≤ enthalpy (lj b s) p Y) :
    ContinuousOn D.vH (Set.Icc 0 D.pStar) := by
  let I := Set.Icc 0 D.pStar
  have pos (p : ℝ) (hp : p ∈ I) : 0 < ratio D p := by
    obtain ⟨ha,hd,_⟩ := opt p hp
    exact div_pos hd ha
  have c : ContinuousOn (ratio D) I := by
    apply ((axis.mono Set.Icc_subset_Ici_self).div_const 2).congr
    intro p _
    unfold ratio Branches.axis
    ring
  let V := fun p => Real.sqrt 3 / 2 * ratio D p
  have cv : ContinuousOn V I := c.const_mul _
  have hbs : 3 < b*s := hs.trans (lt_mul_of_one_lt_left (by linarith) hb)
  have ca : ContinuousOn D.a I := by
    apply continuous (A := fun p => profile (b*s) (ratio D p))
      (B := fun p => profile s (ratio D p)) (V := V) hb hs
      ((profile_cont hbs).comp c pos) ((profile_cont hs).comp c pos) cv
    intro p hp
    obtain ⟨ha,hd,low⟩ := opt p hp
    refine ⟨hp.1,profile_pos hs (pos p hp),mul_pos (by positivity) (pos p hp),ha,
      root hb hs low ha (rescaleH ha hd _) (rescaleH ha hd _) ?_⟩
    rw [Hexagonal.volume]
    unfold V ratio
    field_simp
  apply ((ca.pow 3).mul cv).congr
  intro p hp
  obtain ⟨ha,_,_⟩ := opt p hp
  change D.vH p = D.a p ^ 3 * V p
  unfold Branches.vH V ratio
  field_simp

end Radius

/-- Physical stationarity under uniform rescaling and continuity of the
axial ratio imply continuity of each winning specific volume up to and
including coexistence. This also covers zero pressure. -/
theorem volumesFromPhase {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) : ∀ᶠ s : ℝ in atTop, Bridge.continuousVolumes (D s) := by
  obtain ⟨C,c,d,B,p₀,_,sc,all⟩ := data
  filter_upwards [all,eventually_gt_atTop (3:ℝ)] with s h hs
  have mono := h.1.decreasing fun p hp => (h.2 p hp).1.unit_pos
  obtain ⟨star,root⟩ := h.1.crossing mono
  have minimum (p : ℝ) (hp : 0 ≤ p) (X : Periodic) (hx : minimizes b s p X) (Y : Periodic) :
      enthalpy (lj b s) p X ≤ enthalpy (lj b s) p Y := by
    obtain ⟨a,e⟩ := h.2 p hp
    apply le_of_mul_le_mul_left _ (show 0 < (T s).scale b s p from
      Real.rpow_pos_of_pos a.unit_pos _)
    rw [(a.optimal sc e X).mp hx]
    exact (a.comparison sc e Y).1
  constructor
  · apply Radius.fccPath hb hs star
    intro p hp
    have hpos := star.le.trans hp
    obtain ⟨a,e⟩ := h.2 p hpos
    have gap := (mono.antitoneOn star.le hpos hp).trans_eq root
    refine ⟨a.positive.1,minimum p hpos _ ((a.chooseF sc e gap).2 _ ?_)⟩
    rw [Cubic.sites]
    exact congruent_self _
  · apply Radius.hcpPath hb hs h.1.axial
    intro p hp
    obtain ⟨a,e⟩ := h.2 p hp.1
    have gap := root.ge.trans (mono.antitoneOn hp.1 star.le hp.2)
    refine ⟨a.positive.2.1,a.positive.2.2,minimum p hp.1 _ ((a.chooseH sc e gap).2 _ ?_)⟩
    rw [Hexagonal.sites]
    exact congruent_self _

theorem allDensitiesFromPhase {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop,
      (∀ w : ℝ, 0 < w → inCubes (lj b s) w (dualEnergy (lj b s) w)) ∧
      (∀ w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar),
        inCubes (lj b s) w (bulk (lj b s) (D s).pStar - (D s).pStar*w)) ∧
      (∀ w : ℝ, (D s).vH 0 ≤ w → inCubes (lj b s) w (bulk (lj b s) 0)) :=
  cubesFromPhase hb data (volumesFromPhase hb data)

end Crystal
