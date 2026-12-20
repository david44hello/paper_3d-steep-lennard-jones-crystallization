-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Cubic
public import Crystal.Proofs.Repulsion

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- The ordinary change of repeat cell. It does not compare configurations
with different infinite site sets. -/
def repeatInvariant (W : Potential) : Prop :=
  ∀ U Y : Periodic, Y.sites = U.sites → (∀ j, ∃ i, Y.shift j = U.shift i) →
    Y.energy W = U.energy W ∧ Y.volume = U.volume

/-- The geometric propagation step for an entirely cubic packing. No
assertion about optimality or the value of the energy occurs here. -/
def cubicRigidity (C : Charts) (A : Model) : Prop :=
  ∀ (U : Periodic) (K : Cut), K.valid C U →
    K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C A = 0 →
    (∀ x ∈ K.regular, K.cubic x = true) → congruent U.sites (fcc A.zF)

theorem repeatExcess {U : Periodic} {K : Cut} {C : Charts} {A : Model}
    (hv : K.valid C U) (hi : repeatInvariant A.W) :
    K.excess A = K.Y.n * (enthalpy A.W A.P U - A.best) := by
  obtain ⟨he,hv'⟩ := hi U K.Y hv.1 hv.2.1
  rw [enthalpy,← he,← hv']
  unfold Cut.excess Periodic.energy Periodic.volume
  have h := K.Y.n_pos
  field_simp

namespace Repulsive

/-- A comparison supplied by the normalized assembly with the geometric
rigidity implication left as a separate premise. -/
structure Input (C : Charts) (A : Model) : Prop where
  pressure : 0 < A.P
  tail : 0 < A.J
  cubic : A.gF < A.gH
  rigid : cubicRigidity C A
  repeatCell : repeatInvariant A.W
  comparison : ∃ c : ℝ, 0 < c ∧ ∀ U : Periodic,
    ∃ K : Cut, K.valid C U ∧ K.bound C A c

variable {A : Model} {C : Charts} {W : Potential} {t m w : ℝ}

theorem cubicAtAll {K : Cut} (gap : A.gF < A.gH) (zero : K.gaps A = 0) :
    ∀ x ∈ K.regular, K.cubic x = true := by
  intro x hx
  have term := (Finset.sum_eq_zero_iff_of_nonneg (s := K.regular)
    (f := fun y => ((if K.cubic y then A.gF else A.gH) - A.best))
    (fun y _ => by
      apply sub_nonneg.mpr
      unfold Model.best
      split
      · exact min_le_left _ _
      · exact min_le_right _ _)).mp zero x hx
  by_contra h
  rw [ite_eq_right h,Model.best,min_eq_left gap.le] at term
  exact gap.ne' (sub_eq_zero.mp term)

theorem normalized (h : Input C A) (U : Periodic) :
    A.gF ≤ enthalpy A.W A.P U ∧
    (enthalpy A.W A.P U = A.gF → congruent U.sites (fcc A.zF)) := by
  obtain ⟨c,hc,compare⟩ := h.comparison
  obtain ⟨K,hv,hb⟩ := compare U
  have ex : 0 ≤ K.excess A :=
    le_trans (mul_nonneg (mul_pos hc h.tail).le K.M_nonneg)
      (Cut.wall_projection hv hc h.pressure.le hb)
  have scaling := repeatExcess hv h.repeatCell
  rw [Model.best,min_eq_left h.cubic.le] at scaling
  constructor
  · rw [scaling] at ex
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ex K.Y.n_pos)
  · intro eq
    have hx : K.excess A ≤ 0 := by rw [scaling,eq,sub_self,mul_zero]
    obtain ⟨hm,hi,hw,hq⟩ := Cut.vanishing hv hc h.pressure.le h.tail hb hx
    have zero : K.gaps A = 0 := by
      unfold Cut.bound at hb
      rw [hm,hi,hw,hq] at hb
      linarith only [hb,hx,K.gap_nonneg A]
    exact h.rigid U K hv hm hi hw hq (cubicAtAll h.cubic zero)

def spacing (w : ℝ) := (Real.sqrt 2 * w) ^ (1/3 : ℝ)

theorem spacing_pos (hw : 0 < w) : 0 < spacing w := by
  unfold spacing
  positivity

theorem volume_eq (hw : 0 < w) : spacing w ^ 3 / Real.sqrt 2 = w := by
  have h : 0 < Real.sqrt 2 := by positivity
  unfold spacing
  rw [← Real.rpow_mul_natCast (mul_pos h hw).le,show ((1/3:ℝ) * ↑(3:ℕ)) = 1 by norm_num,
    Real.rpow_one,mul_div_cancel_left₀ _ h.ne']

theorem realize (W : Potential) (hw : 0 < w) :
    ∃ X : Periodic, X.volume = w ∧ X.sites = fccAt w ∧ X.energy W = fccEnergy W w := by
  have hz := spacing_pos hw
  have eq := Cubic.sites hz
  exact ⟨Cubic.lattice hz,(Cubic.volume hz).trans (volume_eq hw),eq,
    Cubic.invariant W (eq.symm ▸ congruent_self _)⟩

theorem fcc_units (hw : 0 < w) (ht : 0 < t) (hm : 0 < m)
    (rel : Dilate.relates W A.W t m) (hz : t * spacing w = A.zF) :
    A.gF = m * (fccEnergy W w + A.P*t^3/m*w) := by
  have hvol : A.zF^3 / Real.sqrt 2 = t^3*w := by
    rw [← hz,mul_pow,mul_div_assoc,volume_eq hw]
  rw [Model.gF,Model.HF,hvol,← hz,Dilate.fcc_site ht rel]
  change m * fccEnergy W w + _ = _
  field_simp

/-- The supporting line, including its equality case against *all*
periodic competitors, follows before restricting the density. -/
theorem support (h : Input C A) (hw : 0 < w) (ht : 0 < t) (hm : 0 < m)
    (rel : Dilate.relates W A.W t m) (hz : t * spacing w = A.zF) :
    ∃ p : ℝ, 0 < p ∧ ∀ X : Periodic,
      fccEnergy W w + p*w ≤ enthalpy W p X ∧
      (enthalpy W p X = fccEnergy W w + p*w → congruent X.sites (fccAt w)) := by
  refine ⟨A.P*t^3/m,div_pos (mul_pos h.pressure (pow_pos ht _)) hm,fun X => ?_⟩
  obtain ⟨bound,eq⟩ := normalized h (Dilate.cell ht X)
  rw [fcc_units hw ht hm rel hz,Dilate.changeUnits ht hm rel] at bound eq
  refine ⟨le_of_mul_le_mul_left bound hm,fun he => ?_⟩
  have geom := eq (congrArg (m * ·) he)
  rw [Dilate.sites,← hz,← Dilate.fcc_image ht] at geom
  exact Dilate.equivariant ht geom

theorem inputs (h : Input C A) (hw : 0 < w) (ht : 0 < t) (hm : 0 < m)
    (rel : Dilate.relates W A.W t m) (hz : t * spacing w = A.zF)
    (boundary : BoundaryEstimates W w) : RepulsiveInputs W w where
  boundary := boundary
  modelCrystal := realize W hw
  pressure := support h hw ht hm rel hz
  invariant := fun _ hg => Cubic.invariant W hg

end Repulsive

end Crystal
