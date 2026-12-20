-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Hexagonal
public import Crystal.Proofs.Diagram

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Physical

/-- Geometric rigidity in normalized units. The absence of deletions,
exceptions, strain and mixed edges is required simultaneously. -/
def rigidity (C : Charts) (A : Model) : Prop :=
  ∀ (U : Periodic) (K : Cut), K.valid C U →
    K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C A = 0 →
    congruent U.sites (hcp A.z₁ (Model.layer A.z₁ A.z₂)) ∨ congruent U.sites (fcc A.zF)

structure Units (b s p : ℝ) (D : Branches) (T : PathData) (C : Charts) : Prop where
  ratio : (T.model p).b = b
  exponent : (T.model p).s = s
  family : (T.model p).gaussian = false
  admissible : (T.model p).allowed
  relaxation : (T.model p).relaxed C.box
  unit_pos : 0 < T.unitLength p
  weight : (T.model p).u = b * (T.unitLength p) ^ ((b-1)*s)
  pressure : p = (T.model p).P * T.dilation b s p
  spacings : D.f p = T.unitLength p * (T.model p).zF ∧
    D.a p = T.unitLength p * (T.model p).z₁ ∧
    D.d p = T.unitLength p * Model.layer (T.model p).z₁ (T.model p).z₂
  charts : rigidity C (T.model p)

variable {b s p : ℝ} {D : Branches} {T : PathData} {C : Charts}

theorem dimensions {A : Model} (hc : C.valid) (ha : A.allowed) (h : A.relaxed C.box) :
    0 < A.zF ∧ 0 < A.z₁ ∧ 0 < Model.layer A.z₁ A.z₂ := by
  have bound : C.box / A.s < 1/4 := by
    rw [div_lt_iff₀ (show 0 < A.s by linarith only [ha.2.1])]
    linarith only [ha.2.1,hc.2.2.2.2.2.2.2.2.2.1]
  have f := (abs_le.mp h.1).1
  have u := abs_le.mp h.2.1
  have v := (abs_le.mp h.2.2.1).1
  refine ⟨by linarith,by linarith,Real.sqrt_pos.mpr ?_⟩
  have h₁ : A.z₁^2 ≤ (5/4:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h₂ : (3/4:ℝ)^2 ≤ A.z₂^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith only [h₁,h₂]

theorem hex_image {t : ℝ} (ht : 0 < t) (a d : ℝ) :
    Dilate.cloud t (hcp a d) = hcp (t*a) (t*d) := by
  ext x
  constructor
  · rintro ⟨x,⟨i,j,k,u,hu,h₁,h₂,h₃⟩,rfl⟩
    refine ⟨i,j,k,u,hu,?_,?_,?_⟩
    all_goals simp only [PiLp.smul_apply,smul_eq_mul,h₁,h₂,h₃]; ring
  · rintro ⟨i,j,k,u,hu,h₁,h₂,h₃⟩
    refine ⟨t⁻¹ • x,⟨i,j,k,u,hu,?_,?_,?_⟩,smul_inv_smul₀ ht.ne' x⟩
    all_goals simp only [PiLp.smul_apply,smul_eq_mul,h₁,h₂,h₃]; field_simp

namespace Units

theorem cost (a : Units b s p D T C) :
    Dilate.relates (lj b s) (T.model p).W (T.unitLength p)⁻¹ (T.scale b s p) := by
  intro r hr
  have hu := a.unit_pos
  simp only [Model.W,a.family,Bool.false_eq_true,ite_false,a.ratio,a.exponent,a.weight,
    lj,PathData.scale,Real.mul_rpow (inv_pos.mpr hu).le hr.le,
    Real.inv_rpow hu.le,Real.rpow_neg hu.le,inv_inv]
  have product : (T.unitLength p) ^ ((b-1)*s) * T.unitLength p ^ s =
      T.unitLength p ^ (b*s) := by rw [← Real.rpow_add hu]; ring_nf
  rw [← product]
  ring

theorem pressure_eq (a : Units b s p D T C) :
    (T.model p).P * ((T.unitLength p)⁻¹)^3 / T.scale b s p = p := by
  have factor := PathData.factors (b := b) (s := s) a.unit_pos
  have hscale : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
  have hu := a.unit_pos
  apply Eq.trans _ a.pressure.symm
  field_simp
  linear_combination -(T.model p).P * factor

theorem units (a : Units b s p D T C) (X : Periodic) :
    enthalpy (T.model p).W (T.model p).P (Dilate.cell (inv_pos.mpr a.unit_pos) X) =
      T.scale b s p * enthalpy (lj b s) p X := by
  have hscale : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
  rw [Dilate.changeUnits _ hscale a.cost,a.pressure_eq]

theorem normF (a : Units b s p D T C) :
    Dilate.cloud (T.unitLength p)⁻¹ (D.F p) = fcc (T.model p).zF := by
  rw [Branches.F,Dilate.fcc_image (inv_pos.mpr a.unit_pos),a.spacings.1,
    inv_mul_cancel_left₀ a.unit_pos.ne']

theorem normH (a : Units b s p D T C) :
    Dilate.cloud (T.unitLength p)⁻¹ (D.H p) =
      hcp (T.model p).z₁ (Model.layer (T.model p).z₁ (T.model p).z₂) := by
  rw [Branches.H,hex_image (inv_pos.mpr a.unit_pos),a.spacings.2.1,a.spacings.2.2,
    inv_mul_cancel_left₀ a.unit_pos.ne',inv_mul_cancel_left₀ a.unit_pos.ne']

theorem evaluateF (a : Units b s p D T C) (hf : 0 < D.f p) (X : Periodic)
    (hx : congruent X.sites (D.F p)) :
    T.scale b s p * enthalpy (lj b s) p X = (T.model p).gF := by
  have hg : congruent X.sites (Cubic.lattice hf).sites := by rw [Cubic.sites]; exact hx
  obtain ⟨v,_⟩ := Motion.invariant hg (lj b s)
  have he := Cubic.invariant (lj b s) hx
  have t := inv_pos.mpr a.unit_pos
  have henergy := Dilate.pointed t a.cost (D.F p) 0
  rw [a.normF,smul_zero] at henergy
  have hp : T.scale b s p * p = (T.model p).P * ((T.unitLength p)⁻¹)^3 := by
    have scalePos : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
    exact (mul_comm _ _).trans ((div_eq_iff scalePos.ne').mp a.pressure_eq).symm
  rw [enthalpy,he,v,Cubic.volume,mul_add,← mul_assoc _ p,hp]
  change T.scale b s p * pointedEnergy (lj b s) (D.F p) 0 + _ = _
  rw [← henergy,a.spacings.1,Model.gF,Model.HF,siteEnergy]
  have hu := a.unit_pos
  field_simp

theorem evaluateH (a : Units b s p D T C) (ha : 0 < D.a p) (hd : 0 < D.d p)
    (X : Periodic) (hx : congruent X.sites (D.H p)) :
    T.scale b s p * enthalpy (lj b s) p X = (T.model p).gH := by
  have hg : congruent X.sites (Hexagonal.cell ha hd).sites := by
    rw [Hexagonal.sites]; exact hx
  obtain ⟨v,e⟩ := Motion.invariant hg (lj b s)
  have henergy := Dilate.pointed (inv_pos.mpr a.unit_pos) a.cost (D.H p) 0
  rw [a.normH,smul_zero] at henergy
  have hp : T.scale b s p * p = (T.model p).P * ((T.unitLength p)⁻¹)^3 := by
    have scalePos : 0 < T.scale b s p := Real.rpow_pos_of_pos a.unit_pos _
    exact (mul_comm _ _).trans ((div_eq_iff scalePos.ne').mp a.pressure_eq).symm
  rw [enthalpy,e,v,Hexagonal.volume,Hexagonal.energy,mul_add,← mul_assoc _ p,hp]
  change T.scale b s p * pointedEnergy (lj b s) (D.H p) 0 + _ = _
  rw [← henergy,a.spacings.2.1,a.spacings.2.2,Model.gH,Model.HH,siteEnergy]
  have hu := a.unit_pos
  field_simp

/-- Construct both crystal cells explicitly and pass to a possibly larger
cell by the translation-tiling identity. -/
theorem atPressure (a : Units b s p D T C) (hc : C.valid) : AtPressure b s p D T C := by
  obtain ⟨hf,ha,hd⟩ := dimensions hc a.admissible a.relaxation
  have f : 0 < D.f p := (a.spacings.1.symm ▸ mul_pos a.unit_pos hf)
  have u : 0 < D.a p := (a.spacings.2.1.symm ▸ mul_pos a.unit_pos ha)
  have v : 0 < D.d p := (a.spacings.2.2.symm ▸ mul_pos a.unit_pos hd)
  refine ⟨a.ratio,a.exponent,a.family,a.admissible,a.relaxation,a.unit_pos,
    a.weight,a.pressure,a.spacings,⟨f,u,v⟩,⟨Cubic.lattice f,Cubic.sites f,Cubic.volume f⟩,
    ⟨Hexagonal.cell u v,Hexagonal.sites u v,Hexagonal.volume u v⟩,
    a.evaluateF f,a.evaluateH u v,?_⟩
  intro X
  have t := inv_pos.mpr a.unit_pos
  refine ⟨Dilate.cell t X,Dilate.sites t X,fun K valid => ?_⟩
  constructor
  · rw [repeatExcess valid (Tiling.invariant _),a.units]
  · intro hm hi hw hq
    have pure := a.charts _ K valid hm hi hw hq
    rw [Dilate.sites,← a.normH,← a.normF] at pure
    exact pure.imp (Dilate.equivariant t) (Dilate.equivariant t)

end Units
end Physical

end Crystal
