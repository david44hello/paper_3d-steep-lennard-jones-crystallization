-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Glue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Slab
open Tiling Block

variable {b s t : ℝ}

theorem energySplit (X : Periodic) (hb : 1 < b) (hs : 3 < s) :
    X.energy (lj b s) = X.energy (power (b*s)) - b * X.energy (power s) := by
  have h (x : Point) :
      pointedEnergy (lj b s) X.sites x = pointedEnergy (power (b*s)) X.sites x -
        b * pointedEnergy (power s) X.sites x := by
    have h₁ := series X x (hs.trans (lt_mul_of_one_lt_left (by linarith) hb))
    have h₂ := series X x hs
    unfold pointedEnergy
    rw [← mul_div_assoc, ← tsum_mul_left, ← sub_div,
      ← h₁.tsum_sub (h₂.mul_left b)]
    rfl
  unfold Periodic.energy Periodic.total
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem scaleCost (X : Periodic) (ht : 0 < t) (k : ℝ) :
    (Dilate.cell ht X).energy (power k) = t^(-k) * X.energy (power k) :=
  Dilate.energy ht (fun _ hr => Real.mul_rpow ht.le hr.le) X

/-- A small contraction gives strict room for gaps at arbitrarily small
energy cost. The convergent power sums scale separately. -/
theorem contract (X : Periodic) (hb : 1 < b) (hs : 3 < s) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : Periodic, Y.volume < X.volume ∧ Y.energy (lj b s) < X.energy (lj b s) + ε := by
  let f (t : ℝ) := t ^ (-(b*s)) * X.energy (power (b*s)) -
    b * (t ^ (-s) * X.energy (power s))
  have cont : ContinuousAt f 1 := by
    unfold f
    exact ((Real.continuousAt_rpow_const 1 _ (.inl one_ne_zero)).mul continuousAt_const).sub
      (continuousAt_const.mul
        ((Real.continuousAt_rpow_const 1 _ (.inl one_ne_zero)).mul continuousAt_const))
  have eq : f 1 = X.energy (lj b s) := by simp [f,energySplit X hb hs]
  have low : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have high : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have cost : ∀ᶠ t in 𝓝[<] (1:ℝ), f t < X.energy (lj b s) + ε :=
    cont.continuousWithinAt.eventually_lt_const (eq.trans_lt (lt_add_of_pos_right _ he))
  obtain ⟨t,ht,hl,hc⟩ := (low.and (high.and cost)).exists
  refine ⟨Dilate.cell ht X,?_,?_⟩
  · rw [Dilate.volume]
    exact mul_lt_of_lt_one_left (div_pos (cell_pos X) X.n_pos)
      (pow_lt_one₀ ht.le hl (by decide))
  · rw [energySplit _ hb hs,scaleCost,scaleCost]
    exact hc

/-- A gap larger than the norm bound for the inverse frame suffices
for separated translates of a full block of cells. -/
theorem spacing (X : Periodic) :
    ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, ∀ ht : 0 < (k : ℝ)+R,
      ∀ v ∈ L (Dilate.cell ht X), ∀ w ∈ L (Dilate.cell ht X), v ≠ w →
        apart (translate (points X k) v) (translate (points X k) w) := by
  obtain ⟨R,hr,hbound⟩ := SemilinearMapClass.bound_of_continuous
    X.frame.symm.toLinearMap X.frame.symm.toLinearMap.continuous_of_finiteDimensional
  refine ⟨R,hr,?_⟩
  intro k ht v hv w hw hne x hx y hy
  obtain ⟨u,hu⟩ := (shifts _ _).mp ((L (Dilate.cell ht X)).sub_mem hv hw)
  have hu' : u ≠ 0 := by
    rintro rfl
    have hz : (Dilate.cell ht X).shift 0 = 0 := by
      rw [Periodic.shift,show (WithLp.toLp 2 (fun i => (((0 : Index) i) : ℝ)) : Point) = 0
        by ext; simp, map_zero]
    exact hne (sub_eq_zero.mp (hu.trans hz))
  obtain ⟨i,hi⟩ := Padded.normShift hu'
  have he (z : Point) (hz : z ∈ points X k) :
      X.frame.symm (z - X.origin) i ∈ Set.Ico (0 : ℝ) k := by
    obtain ⟨⟨a,j⟩,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hj⟩ := Finset.mem_product.mp hp
    have hj' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hj i)
    have h₁ : 0 ≤ (j i : ℝ) := by exact_mod_cast hj'.1
    have h₂ : (j i : ℝ)+1 ≤ k := by exact_mod_cast (Int.add_one_le_of_lt hj'.2)
    have h := X.inCell a ha i
    change X.frame.symm (a + X.shift j - X.origin) i ∈ _
    rw [add_sub_right_comm,map_add,Periodic.shift,LinearEquiv.symm_apply_apply]
    change X.frame.symm (a-X.origin) i + (j i : ℝ) ∈ _
    exact ⟨add_nonneg h.1 h₁,by linarith [h.2]⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  have hz' := he z hz
  have ha' := he a ha
  have shift : X.frame.symm (v-w) i = (k+R) * u i := by
    rw [hu]
    change X.frame.symm (((k:ℝ)+R) • X.shift u) i = _
    rw [map_smul,Periodic.shift,LinearEquiv.symm_apply_apply]
    rfl
  let d := z + v - (a + w)
  have heq : X.frame.symm d i = X.frame.symm (z-X.origin) i -
      X.frame.symm (a-X.origin) i + (k+R)*u i := by
    rw [show d = (z-X.origin)-(a-X.origin)+(v-w) by unfold d; abel,map_add,map_sub]
    change _ - _ + X.frame.symm (v-w) i = _
    rw [shift]
    rfl
  have lower : R ≤ |X.frame.symm d i| := by
    rw [heq]
    rcases le_abs.mp hi with h | h
    · apply le_trans _ (le_abs_self _)
      linarith only [hz'.1,ha'.2,mul_le_mul_of_nonneg_left h ht.le]
    · apply le_trans _ (neg_le_abs _)
      linarith only [hz'.2,ha'.1,mul_le_mul_of_nonneg_left h ht.le]
  have upper : |X.frame.symm d i| ≤ R * ‖d‖ :=
    (PiLp.norm_apply_le (X.frame.symm d) i).trans (hbound d)
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_left _ hr
  rw [mul_one]
  exact lower.trans upper

theorem cellVolume {t : ℝ} (ht : 0 < t) (X : Periodic) :
    (Dilate.cell ht X).cellVolume = t^3 * X.cellVolume := by
  have h := Dilate.volume ht X
  rw [Periodic.volume, Periodic.volume, Dilate.population, ← mul_div_assoc] at h
  exact (div_left_inj' X.n_pos.ne').mp h

theorem patternExists (X : Periodic) (hb : 1 < b) (hs : 4 < s) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Pattern, P.volume < X.volume ∧ P.energy (lj b s) < X.energy (lj b s) + ε := by
  obtain ⟨Y,hv,hy⟩ := contract X hb (by linarith : 3 < s) (half_pos he)
  obtain ⟨R,hr,hsep⟩ := spacing Y
  obtain ⟨A,ha,hcost⟩ := Block.cost Y hb hs
  have large : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have conv : Tendsto (fun k : ℕ => (1 + R / k)^3 * Y.volume) atTop (𝓝 Y.volume) := by
    simpa using (((large.const_div_atTop R).const_add 1).pow 3).mul_const Y.volume
  obtain ⟨k,hk,hv',he'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((conv.eventually_lt_const hv).and ((large.const_div_atTop (A / Y.n)).eventually_lt_const
      (half_pos he)))).exists
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hn := Y.n_pos
  have hc : 0 < (points Y k).card := by
    rw [size]
    exact Nat.mul_pos (Nat.cast_pos.mp hn) (pow_pos hk _)
  let P : Pattern := ⟨Dilate.cell (add_pos hp hr) Y,points Y k,hc,hsep k _⟩
  refine ⟨P,?_,?_⟩
  · apply lt_of_eq_of_lt _ hv'
    change (Dilate.cell (add_pos hp hr) Y).cellVolume / (points Y k).card = _
    rw [cellVolume,size,Nat.cast_mul,Nat.cast_pow,Periodic.volume]
    field_simp
  · have upper : P.energy (lj b s) ≤ Y.energy (lj b s) + A / Y.n / k := by
      change finiteEnergy (lj b s) (points Y k) / (points Y k).card ≤ _
      rw [size,Nat.cast_mul,Nat.cast_pow,Periodic.energy]
      apply (div_le_div_of_nonneg_right (hcost k) (by positivity)).trans
      exact le_of_eq (by field_simp)
    linarith only [upper,hy,he']

end Slab
end Crystal
