-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Padded
public import Crystal.Proofs.SurfaceCount
public import Crystal.Proofs.Surface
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

variable {b s c d B p₀ p : ℝ} {C : Charts} {T : PathData} {D : Branches}

theorem scaleLJ (a : AtPressure b s p D T C) :
    Dilate.relates (lj b s) (T.model p).W (T.unitLength p)⁻¹ (T.scale b s p) := by
  intro r hr
  have hx := a.unit_pos
  have hu : (T.unitLength p) ^ ((b-1)*s) * (T.unitLength p)^s = T.scale b s p := by
    rw [← Real.rpow_add hx, show (b-1)*s+s = b*s by ring]
    rfl
  simp only [Model.W, a.family, Bool.false_eq_true, ite_false, a.ratio,
    a.exponent, a.weight, Real.mul_rpow (inv_pos.mpr hx).le hr.le,
    Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv, lj]
  unfold PathData.scale at *
  linear_combination -b * r^(-s) * hu

theorem isolate {X : Periodic} {t : ℝ} (ht : 0 < t)
    (gap : ∀ x ∈ X.reps, ∀ y ∈ X.sites, y ∉ X.reps → 2 ≤ t * dist x y) :
    Copies.isolated (Dilate.cell ht X) := by
  intro x hx y hy hn
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  rw [Dilate.sites] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  have hre : w ∈ X.reps := by
    by_contra hm
    rw [dist_smul₀,Real.norm_of_nonneg ht.le] at hn
    exact hn.not_ge (gap _ hz _ hw hm)
  exact Finset.mem_image_of_mem _ hre

theorem repeatCluster (hb : 1 < b) (hs : 3 < s) {n : ℕ} (hn : 0 < n)
    {e : ℝ} (he : e ∈ freeValues (lj b s) n) {a : ℝ} (ha : 0 < a) :
    ∃ X : Periodic, X.n = n ∧ X.total (lj b s) ≤ e ∧
      Copies.isolated (Dilate.cell (inv_pos.mpr ha) X) := by
  obtain ⟨S,hc,rfl⟩ := he
  let U := S.image (Compression.squeeze S)
  have hU : inBox n n U := by
    refine ⟨(Finset.card_image_iff.mpr (Compression.inj S)).trans hc, ?_⟩
    intro y hy i
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact hc ▸ Compression.range S x i
  have cost : finiteEnergy (lj b s) U ≤ finiteEnergy (lj b s) S := by
    have h := FreeBounds.mono (S := S) (f := FreeBounds.kernel (lj b s))
      (g := fun x y => FreeBounds.kernel (lj b s) (Compression.squeeze S x) (Compression.squeeze S y))
      (FreeBounds.noIncrease hb (by linarith : 0 < s) S)
    rw [FreeBounds.mapped _ _ (Compression.inj S), FreeBounds.twice] at h
    exact le_of_mul_le_mul_left h (by norm_num)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < 2*a + 1 := by positivity
  let X := Padded.tiled hn hp hm hU
  have hg := Padded.gap hn hp hm hU
  refine ⟨X,hU.1,le_trans (Padded.energyBound (X := X) hb hs ?_) cost, isolate _ ?_⟩
  · intro x hx y hy hy'
    exact le_trans (by linarith : 1 ≤ 2*a+1) (hg x hx y hy hy')
  · intro x hx y hy hy'
    rw [le_inv_mul_iff₀ ha]
    exact le_trans (by linarith : a*2 ≤ 2*a+1) (hg x hx y hy hy')

def lowerInput (W : Potential) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ e ∈ freeValues W n,
    ∃ r : ℕ, 0 < r ∧ ∃ keep bad : Fin r → ℕ, (∀ i, keep i ≤ n) ∧
      (∀ i, c * areaScale (keep i) ≤ (bad i : ℝ)) ∧ c ≤ 1 ∧
      c * (∑ i, (((n - keep i : ℕ) : ℝ) + bad i)) ≤
        (r : ℝ) * (e - n * bulk W 0)

/-- The periodic inequality on an enlarged cell pays for deletions and
exposed sites. The constant is uniform over all populations and configurations. -/
theorem lower (hb : 1 < b) (hs : 3 < s) (hc : C.valid)
    (sc : Scales c d B p₀) (a : AtPressure b s 0 D T C)
    (est : Estimates C c d B p₀ (T.model 0)) : lowerInput (lj b s) := by
  let v := T.scale b s 0
  have hv : 0 < v := Real.rpow_pos_of_pos a.unit_pos _
  refine ⟨min (1/121) (c/v), lt_min (by norm_num) (div_pos sc.cpos hv), ?_⟩
  intro n hn e he
  obtain ⟨X,hnx,hu,hiso⟩ := repeatCluster hb hs hn he a.unit_pos
  let Z := Dilate.cell (inv_pos.mpr a.unit_pos) X
  obtain ⟨K,hk,hbound⟩ := Assembly.assemble sc est Z
  obtain ⟨r,hr,hpop,keep,bad,hkeep,hbad,hcount⟩ := Copies.counts hc hk hiso
  have hzn : Z.n = n := (Dilate.population _ X).trans hnx
  rw [hzn] at hpop hkeep hcount
  refine ⟨r,hr,keep,bad,hkeep,?_,(min_le_left _ _).trans (by norm_num),?_⟩
  · intro i
    have nn : 0 ≤ areaScale (keep i) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) nn).trans (by linarith [hbad i])
  have hz : (T.model 0).P = 0 := by
    have hd : 0 < T.dilation b s 0 := Real.rpow_pos_of_pos a.unit_pos _
    exact (mul_eq_zero.mp a.pressure.symm).resolve_right hd.ne'
  have lowerEx : c * (K.m + K.bad) ≤ K.excess (T.model 0) := by
    unfold Cut.bound at hbound
    rw [hz,add_zero,mul_one] at hbound
    linarith only [hbound, mul_nonneg sc.cpos.le (K.Q_nonneg C (T.model 0)),
      mul_nonneg (mul_pos sc.cpos est.tail).le K.M_nonneg, K.gap_nonneg (T.model 0)]
  have upperEx : K.excess (T.model 0) ≤
      v * ((r : ℝ) * (e - n * bulk (lj b s) 0)) := by
    rw [repeatExcess hk (Tiling.invariant _), hpop, enthalpy, hz,zero_mul,add_zero,
      ← a.best_value sc est]
    have hze : Z.energy (T.model 0).W = v * X.energy (lj b s) :=
      Dilate.energy (inv_pos.mpr a.unit_pos) (scaleLJ a) X
    rw [hze,Periodic.energy,hnx,Nat.cast_mul]
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change (r : ℝ)*n*(v*(X.total (lj b s) / n)-v*bulk (lj b s) 0) ≤ _
    calc
      _ = v*((r : ℝ)*(X.total (lj b s)-n*bulk (lj b s) 0)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (Nat.cast_nonneg _)) hv.le
  rw [hcount]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg
    (Cut.removed_nonneg hk) K.bad_nonneg)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ hv, mul_comm _ v]
  exact lowerEx.trans upperEx

end Surface
end Crystal
