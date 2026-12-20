-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Diagram
public import Crystal.Proofs.Tiling

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Bridge

variable {W : Potential} {D : Branches} {p q v u : ℝ} {S U : Set Point}

/-- The two supporting inequalities order the two volumes. -/
theorem decreasing
    (lower : ∀ p, 0 ≤ p → ∀ X, bulk W p ≤ enthalpy W p X)
    (hp : 0 ≤ p) (lt : p < q) (a : realized W p v S) (b : realized W q u U) : u ≤ v := by
  obtain ⟨X,_,hx,he⟩ := a
  obtain ⟨Y,_,hy,hf⟩ := b
  have l := lower p hp Y
  have r := lower q (hp.trans lt.le) X
  rw [← he] at l
  rw [← hf] at r
  unfold enthalpy at l r
  rw [hx,hy] at l r
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [l,r]

/-- Arbitrarily small trial volumes and the pressure-zero energy floor
suffice for the decay of the winning volume. -/
theorem decay (lower : ∀ p, 0 ≤ p → ∀ X, bulk W p ≤ enthalpy W p X)
    (fccWinner : ∀ p, D.pStar ≤ p → realized W p (D.vF p) (D.F p))
    (star : 0 < D.pStar) : Tendsto D.vF atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y,hy,_,_⟩ := Repulsive.realize W (half_pos hε)
  filter_upwards [eventually_ge_atTop D.pStar,
    eventually_gt_atTop ((Y.energy W - bulk W 0) / (ε/2))] with p hp bound
  obtain ⟨X,_,hx,he⟩ := fccWinner p hp
  have left := lower 0 le_rfl X
  have right := lower p (star.le.trans hp) Y
  rw [← he] at right
  unfold enthalpy at left right
  rw [hx,hy] at right
  have pos : 0 < D.vF p := by
    rw [← hx]
    exact div_pos (Tiling.cell_pos X) X.n_pos
  rw [Real.dist_eq,sub_zero,abs_of_pos pos]
  apply lt_of_mul_lt_mul_left _ (star.le.trans hp)
  linarith only [left,right,(div_lt_iff₀ (half_pos hε)).mp bound]

/-- Only continuity of the winning volume branches is added to the
pressure problem. In particular the end behavior and support inequalities
are deductions. -/
def continuousVolumes (D : Branches) : Prop :=
  ContinuousOn D.vF (Set.Ici D.pStar) ∧ ContinuousOn D.vH (Set.Icc 0 D.pStar)

theorem branches {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (a : phaseData b D T) (h : ∀ᶠ s : ℝ in atTop, continuousVolumes (D s)) :
    ∀ᶠ s : ℝ in atTop, BranchInputs (lj b s) (D s) := by
  have v := volume_drop_proof b hb D T a
  obtain ⟨C,c,d,B,p₀,_,sc,all⟩ := a
  filter_upwards [all,h,v] with s hs cont vol
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨star,root⟩ := hs.1.crossing mono
  have lower : ∀ p, 0 ≤ p → ∀ X, bulk (lj b s) p ≤ enthalpy (lj b s) p X := by
    intro p hp X
    obtain ⟨u,e⟩ := hs.2 p hp
    apply le_of_mul_le_mul_left _ (show 0 < (T s).scale b s p from
      Real.rpow_pos_of_pos u.unit_pos _)
    rw [u.best_value sc e]
    exact (u.comparison sc e X).1
  have onF : ∀ p, (D s).pStar ≤ p →
      realized (lj b s) p ((D s).vF p) ((D s).F p) := by
    intro p hp
    have hp' := star.le.trans hp
    obtain ⟨u,e⟩ := hs.2 p hp'
    obtain ⟨X,hx,hv⟩ := u.fccCell
    have gap := (mono.antitoneOn star.le hp' hp).trans_eq root
    exact ⟨X,hx,hv,(u.chooseF sc e gap).2 X (hx.symm ▸ congruent_self _)⟩
  have onH : ∀ p, 0 ≤ p → p ≤ (D s).pStar →
      realized (lj b s) p ((D s).vH p) ((D s).H p) := by
    intro p hp hp'
    obtain ⟨u,e⟩ := hs.2 p hp
    obtain ⟨X,hx,hv⟩ := u.hcpCell
    have gap := root.ge.trans (mono.antitoneOn hp star.le hp')
    exact ⟨X,hx,hv,(u.chooseH sc e gap).2 X (hx.symm ▸ congruent_self _)⟩
  exact ⟨star,vol.2,lower,onF,onH,cont.1,cont.2,decay lower onF star,vol.1,
    decreasing lower le_rfl star (onH _ le_rfl star.le) (onH _ star.le le_rfl)⟩

theorem clusters {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (a : phaseData b D T) (h : ∀ᶠ s : ℝ in atTop, continuousVolumes (D s))
    (surface : ∀ᶠ s : ℝ in atTop, SurfaceInputs (lj b s))
    (bd : ∀ᶠ s : ℝ in atTop, ∀ w, 0 < w → BoundaryEstimates (lj b s) w)
    (localEst : ∀ᶠ s : ℝ in atTop, LocalInputs (lj b s) (D s)) : clusterData b D := by
  filter_upwards [branches hb a h,surface,bd,localEst] with s h₁ h₂ h₃ h₄
  exact ⟨h₂,h₃,h₁,h₄⟩

end Bridge

end Crystal
