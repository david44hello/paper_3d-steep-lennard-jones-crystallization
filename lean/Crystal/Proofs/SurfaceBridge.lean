-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Trimming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Surface

variable {b s : ℝ}

/-- The zero-pressure minimizing cell can be cut in its lattice coordinates.
The face cost follows from the summable first moment, and excess points
are removed one at a time using the lower bound for arbitrary clusters. -/
theorem inputs (hb : 1 < b) (hs : 4 < s)
    (lo : lowerInput (lj b s)) (X : Periodic) (hx : X.energy (lj b s) = bulk (lj b s) 0) :
    SurfaceInputs (lj b s) where
  feasible := fun n _ => FreeBounds.feasible hb n
  compactness := fun _ hn => FreeBounds.geometry hb (by linarith) hn
  lower := by
    obtain ⟨c,hc,h⟩ := lo
    exact ⟨c,hc,(eventually_gt_atTop 0).mono h⟩
  cut := by
    obtain ⟨A,hA,cost⟩ := Block.cost X hb hs
    let H := bulk (lj b s) 0
    let C := 12 * (X.n : ℝ) + 4 * A + 2 * |H|
    have hc : 0 < C := by unfold C; positivity
    have c₁ : 12 * (X.n : ℝ) ≤ C := by unfold C; linarith [abs_nonneg H]
    have c₂ : 4*A ≤ C := by unfold C; linarith [abs_nonneg H, X.n_pos]
    have c₃ : 2 * |H| ≤ C := by unfold C; linarith [X.n_pos]
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,m,hm,hsq,hcnt⟩ := chooseSide X.n (Nat.cast_pos.mp X.n_pos) hn
    have hn' : 0 ≤ areaScale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsize : (Block.points X k).card = n+m := (Block.size X k).trans hm
    have hz : lj b s 0 = 0 := by
      have hp : 0 < s := by linarith
      have hp' : 0 < b := by linarith
      rw [lj,Real.zero_rpow (by exact neg_ne_zero.mpr (mul_pos hp' hp).ne'),
        Real.zero_rpow (neg_ne_zero.mpr hp.ne'),mul_zero,sub_zero]
    refine ⟨m,hcnt.trans (mul_le_mul_of_nonneg_right c₁ hn'),_,
      ⟨Block.points X k,hsize,rfl⟩,?_,?_⟩
    · have hect : X.total (lj b s) = H * X.n := (div_eq_iff X.n_pos.ne').mp hx
      have hpop : (X.n : ℝ) * (k : ℝ)^3 = (n : ℝ) + m := by exact_mod_cast hm
      apply (cost k).trans
      rw [hect, ← hpop]
      have hsmall : A * (k : ℝ)^2 ≤ C * areaScale n :=
        (mul_le_mul_of_nonneg_left hsq hA.le).trans (by
          rw [← mul_assoc,mul_comm A]; exact mul_le_mul_of_nonneg_right c₂ hn')
      exact add_le_add (le_of_eq (by unfold H; ring)) hsmall
    · obtain ⟨e,he,hu⟩ := trim hz lo m hsize
      exact ⟨e,he,hu.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right c₃ (Nat.cast_nonneg _)))⟩

/-- No independent finite-cluster hypothesis is needed once the pressure
data are given. This uses only the comparison at pressure zero. -/
theorem fromPhase (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (h : phaseData b D T) : ∀ᶠ s : ℝ in atTop, SurfaceInputs (lj b s) := by
  obtain ⟨C,c,d,B,p₀,hc,sc,uniform⟩ := h
  filter_upwards [uniform,eventually_gt_atTop (4:ℝ)] with s he hs
  obtain ⟨a,est⟩ := he.2 0 le_rfl
  obtain ⟨X,_,win⟩ := (a.chooseH sc est he.1.start.le).1
  apply inputs hb hs (lower hb (by linarith) hc sc a est) X
  simpa [minimizes,enthalpy] using win

end Surface

/-- The full free-cluster conclusion from the pressure data alone. -/
theorem freeSurfaceFromPhase (b : ℝ) (hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (h : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, surfaceConclusion (lj b s) :=
  (Surface.fromPhase hb h).mono fun _ hs => Surface.bound hs

end Crystal
