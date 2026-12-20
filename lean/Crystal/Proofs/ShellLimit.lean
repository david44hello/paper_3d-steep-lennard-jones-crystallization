-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.ScaleTerms
public import Crystal.Proofs.Physical

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace ScaleTerms

def mass (b s u : ℝ) := ideal ^ (-(b*s)) + u * ideal ^ (-s)
def shape (b s u : ℝ) := u * ideal ^ (-s) - b * ideal ^ (-(b*s))

/-- Uniform shell remainders. The second inequality uses the difference
of the two components of the HCP displacement. -/
structure Errors (b s ε : ℝ) (T : PathData) : Prop where
  nn : 0 ≤ ε
  gap : ∀ p, 0 ≤ p → |T.gap p + (T.model p).W ideal| ≤ ε * mass b s (T.model p).u
  split : ∀ p, 0 ≤ p →
    |6*s*(b^2-(T.model p).u)*((T.model p).z₂-(T.model p).z₁) +
      4 * shape b s (T.model p).u| ≤ ε * mass b s (T.model p).u
  derivative : ∀ p, 0 < p → |T.slopeU p / ideal ^ (-s) - 1| ≤ ε

variable {b s u ε p : ℝ} {D : Branches} {T : PathData} {C : Charts}

theorem factor (b s : ℝ) :
    critical b s * ideal ^ (-s) = ideal ^ (-(b*s)) := by
  unfold critical
  rw [← Real.rpow_add (zero_lt_one.trans gt_one)]
  ring_nf

theorem mass_eq (b s u : ℝ) :
    mass b s u = (1 + u / critical b s) * ideal ^ (-(b*s)) := by
  have hc := critical_pos b s
  unfold mass
  rw [← factor]
  field_simp

theorem shape_eq (b s u : ℝ) :
    shape b s u = (u / critical b s - b) * ideal ^ (-(b*s)) := by
  have hc := critical_pos b s
  unfold shape
  rw [← factor]
  field_simp

theorem weight_nn (a : AtPressure b s p D T C) : 0 ≤ (T.model p).u :=
  (a.admissible.2.2 a.family).1

theorem gap_eq (a : AtPressure b s p D T C) :
    (T.model p).W ideal = (1 - (T.model p).u / critical b s) * ideal ^ (-(b*s)) := by
  have hc := critical_pos b s
  simp only [Model.W,a.family,Bool.false_eq_true,ite_false,a.ratio,a.exponent]
  rw [← factor]
  field_simp

theorem gap_at_root (a : AtPressure b s p D T C) (e : Errors b s ε T)
    (hp : 0 ≤ p) (hz : T.gap p = 0) :
    |(T.model p).u / critical b s - 1| ≤ ε * (1 + (T.model p).u / critical b s) := by
  have hi := Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) (-(b*s))
  have h := e.gap p hp
  rw [hz,zero_add,gap_eq a,abs_mul,abs_of_pos hi,abs_sub_comm,mass_eq,← mul_assoc] at h
  exact le_of_mul_le_mul_right h hi

theorem equal_lengths (a : AtPressure b s p D T C) (hc : C.valid)
    (axis : D.axis p = ideal) : (T.model p).z₂ = (T.model p).z₁ := by
  have dims := Physical.dimensions hc a.admissible a.relaxation
  have ha := a.positive.2.1
  have h := (div_eq_iff ha.ne').mp axis
  rw [a.spacings.2.1,a.spacings.2.2] at h
  have norm : 2 * Model.layer (T.model p).z₁ (T.model p).z₂ = ideal * (T.model p).z₁ := by
    apply mul_left_cancel₀ a.unit_pos.ne'
    linarith only [h]
  have hadd := a.relaxation.2.2.1
  have small : C.box / (T.model p).s < 1 := by
    have large := a.admissible.2.1
    apply (div_lt_iff₀ (by linarith : 0 < (T.model p).s)).mpr
    linarith only [large,hc.2.2.2.2.2.2.2.2.2.1]
  have hz : 0 < (T.model p).z₂ := by linarith only [(abs_le.mp hadd).1,small]
  have pos := Real.sqrt_pos.mp dims.2.2
  have hsq := congrArg (· ^ 2) norm
  change (2 * Real.sqrt _ )^2 = (Real.sqrt (8/3) * _)^2 at hsq
  rw [mul_pow,Real.sq_sqrt pos.le,mul_pow (Real.sqrt _),Real.sq_sqrt (by norm_num)] at hsq
  apply (sq_eq_sq₀ hz.le dims.2.1.le).mp
  linarith only [hsq]

theorem shape_at_ideal (a : AtPressure b s p D T C) (e : Errors b s ε T)
    (hc : C.valid) (hp : 0 ≤ p) (axis : D.axis p = ideal) :
    |(T.model p).u / critical b s - b| ≤ ε * (1 + (T.model p).u / critical b s) := by
  have hi := Real.rpow_pos_of_pos (zero_lt_one.trans gt_one) (-(b*s))
  have h := e.split p hp
  rw [equal_lengths a hc axis,sub_self,mul_zero,zero_add,shape_eq,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_mul,abs_of_pos hi,mass_eq,← mul_assoc ε,
    ← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h hi
  linarith only [h',abs_nonneg ((T.model p).u / critical b s - b)]

/-- A relative error with a moving scale also controls the absolute error
of the normalized weight. No a priori uniform bound on the weight ratio
is required. -/
theorem relative_limit {v error : ℝ → ℝ} {limit : ℝ}
    (small : Tendsto error atTop (𝓝 0))
    (h : ∀ᶠ s : ℝ in atTop, 0 ≤ error s ∧
      |v s - limit| ≤ error s * (1 + v s)) :
    Tendsto v atTop (𝓝 limit) := by
  have hi := small.mul_const (2*(1+limit))
  rw [zero_mul] at hi
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [h,small.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with s hs he
  rw [Real.dist_eq]
  have hx := mul_le_mul_of_nonneg_left (le_abs_self (v s - limit)) hs.1
  have hy := mul_le_mul_of_nonneg_right he (abs_nonneg (v s - limit))
  linarith only [hx,hy,hs.2]

theorem fromShells {D : ℝ → Branches} {T : ℝ → PathData} {error : ℝ → ℝ}
    (hb : 1 < b) (data : phaseData b D T) (small : Tendsto error atTop (𝓝 0))
    (shells : ∀ᶠ s : ℝ in atTop, Errors b s (error s) (T s)) : ScaleLimits b D T := by
  apply assemble hb data
  · obtain ⟨C,c,d,B,p₀,_,_,all⟩ := data
    apply relative_limit small
    filter_upwards [all,shells] with s hs h
    have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
    obtain ⟨pos,root⟩ := hs.1.crossing mono
    exact ⟨h.nn,gap_at_root (hs.2 _ pos.le).1 h pos.le root⟩
  · obtain ⟨C,c,d,B,p₀,hc,_,all⟩ := data
    apply relative_limit small
    filter_upwards [all,shells] with s hs h
    have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
    obtain ⟨pos,root⟩ := hs.1.crossing mono
    obtain ⟨_,ht,he⟩ := hs.1.axis pos root
    exact ⟨h.nn,shape_at_ideal (hs.2 _ ht.1.le).1 h hc ht.1.le ((he _ ht.1.le).mpr rfl)⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [shells,low_pressure_proof b hb D T data] with s h hs
    rw [Real.dist_eq]
    exact h.derivative _ hs.1

end ScaleTerms

end Crystal
