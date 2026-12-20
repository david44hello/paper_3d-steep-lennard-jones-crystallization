-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Assembly
public import Crystal.Proofs.Crossing

public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

theorem congruent_self (S : Set Point) : congruent S S :=
  ⟨IsometryEquiv.refl Point, Set.image_id _⟩

theorem Periodic.n_pos (X : Periodic) : 0 < (X.n : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr X.inhabitedCell)

/-- Transfer from the full excess to the energy being minimized. This
argument works without assuming the original configuration separated. -/
theorem scaled_comparison {C : Charts} {A : Model} {c d B p₀ : ℝ}
    (sc : Scales c d B p₀) (e : Estimates C c d B p₀ A) (U : Periodic)
    (energy : ℝ) (pure : Prop)
    (scaling : ∀ K : Cut, K.valid C U →
      K.excess A = K.Y.n * (energy - A.best) ∧
      (K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C A = 0 → pure)) :
    A.best ≤ energy ∧ (energy = A.best → pure) := by
  obtain ⟨K,hv,hb⟩ := Assembly.assemble sc e U
  obtain ⟨scale,rigid⟩ := scaling K hv
  have ex : 0 ≤ K.excess A :=
    le_trans (mul_nonneg (mul_pos sc.cpos e.tail).le K.M_nonneg)
      (Cut.wall_projection hv sc.cpos e.pressure hb)
  constructor
  · rw [scale] at ex
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ex K.Y.n_pos)
  · intro eq
    have hx : K.excess A ≤ 0 := by rw [scale,eq,sub_self,mul_zero]
    obtain ⟨hm,hi,hw,hq⟩ := Cut.vanishing hv sc.cpos e.pressure e.tail hb hx
    exact rigid hm hi hw hq

namespace AtPressure

variable {C : Charts} {b s p c d B p₀ : ℝ} {D : Branches} {T : PathData}

theorem comparison (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (X : Periodic) :
    (T.model p).best ≤ T.scale b s p * enthalpy (lj b s) p X ∧
    (T.scale b s p * enthalpy (lj b s) p X = (T.model p).best →
      congruent X.sites (D.H p) ∨ congruent X.sites (D.F p)) := by
  obtain ⟨U,_,scaling⟩ := a.transport X
  exact scaled_comparison sc e U _ _ scaling

theorem best_value (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) :
    T.scale b s p * bulk (lj b s) p = (T.model p).best := by
  have unit : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
  obtain ⟨X,hX⟩ : ∃ X : Periodic,
      T.scale b s p * enthalpy (lj b s) p X = (T.model p).best := by
    unfold Model.best
    rcases le_total (T.model p).gF (T.model p).gH with f | h
    · obtain ⟨X,hx,_⟩ := a.fccCell
      rw [min_eq_left f]
      exact ⟨X,a.fccCost X (hx.symm ▸ congruent_self _)⟩
    · obtain ⟨X,hx,_⟩ := a.hcpCell
      rw [min_eq_right h]
      exact ⟨X,a.hcpCost X (hx.symm ▸ congruent_self _)⟩
  have least : IsLeast (Set.range (enthalpy (lj b s) p)) (enthalpy (lj b s) p X) := by
    refine ⟨⟨X,rfl⟩,?_⟩
    rintro _ ⟨Y,rfl⟩
    exact le_of_mul_le_mul_left (hX.le.trans (a.comparison sc e Y).1) unit
  change T.scale b s p * sInf (Set.range (enthalpy (lj b s) p)) = _
  rw [least.csInf_eq]
  exact hX

theorem optimal (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (X : Periodic) :
    minimizes b s p X ↔ T.scale b s p * enthalpy (lj b s) p X = (T.model p).best := by
  have unit : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
  rw [← a.best_value sc e]
  exact (mul_right_inj' unit.ne').symm

theorem chooseH (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (h : 0 ≤ T.gap p) :
    occurs b s p (D.H p) ∧ ∀ X : Periodic, congruent X.sites (D.H p) → minimizes b s p X := by
  have win : ∀ X : Periodic, congruent X.sites (D.H p) → minimizes b s p X := by
    intro X hx
    rw [a.optimal sc e, a.hcpCost X hx, Model.best, min_eq_right (sub_nonneg.mp h)]
  obtain ⟨X,hx,_⟩ := a.hcpCell
  exact ⟨⟨X,hx,win X (hx.symm ▸ congruent_self _)⟩,win⟩

theorem chooseF (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (h : T.gap p ≤ 0) :
    occurs b s p (D.F p) ∧ ∀ X : Periodic, congruent X.sites (D.F p) → minimizes b s p X := by
  have win : ∀ X : Periodic, congruent X.sites (D.F p) → minimizes b s p X := by
    intro X hx
    rw [a.optimal sc e, a.fccCost X hx, Model.best, min_eq_left (sub_nonpos.mp h)]
  obtain ⟨X,hx,_⟩ := a.fccCell
  exact ⟨⟨X,hx,win X (hx.symm ▸ congruent_self _)⟩,win⟩

theorem onlyH (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (h : 0 < T.gap p) :
    winners b s p (D.H p) := by
  obtain ⟨hit,win⟩ := a.chooseH sc e h.le
  refine ⟨hit,fun X => ⟨fun hx => ?_,win X⟩⟩
  have eq := (a.optimal sc e X).mp hx
  rcases (a.comparison sc e X).2 eq with hh | hf
  · exact hh
  · rw [a.fccCost X hf] at eq
    exact False.elim ((sub_pos.mp h).not_ge (eq.le.trans (min_le_right _ _)))

theorem onlyF (a : AtPressure b s p D T C) (sc : Scales c d B p₀)
    (e : Estimates C c d B p₀ (T.model p)) (h : T.gap p < 0) :
    winners b s p (D.F p) := by
  obtain ⟨hit,win⟩ := a.chooseF sc e h.le
  refine ⟨hit,fun X => ⟨fun hx => ?_,win X⟩⟩
  have eq := (a.optimal sc e X).mp hx
  rcases (a.comparison sc e X).2 eq with hh | hf
  · rw [a.hcpCost X hh] at eq
    exact False.elim ((sub_neg.mp h).not_ge (eq.le.trans (min_le_left _ _)))
  · exact hf

theorem shared (a : AtPressure b s p D T C) (h : occurs b s p (D.H p))
    (f : occurs b s p (D.F p)) : T.gap p = 0 := by
  obtain ⟨X,hx,ex⟩ := h
  obtain ⟨Y,hy,ey⟩ := f
  have aH := a.hcpCost X (hx.symm ▸ congruent_self _)
  have aF := a.fccCost Y (hy.symm ▸ congruent_self _)
  unfold minimizes at ex ey
  rw [ex] at aH
  rw [ey] at aF
  exact sub_eq_zero.mpr (aF.symm.trans aH)

end AtPressure

end Crystal
