-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Padded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Padded

variable {b s w : ℝ} {L : ℕ → ℝ}

theorem volume {n : ℕ} {l m : ℝ} {S : Finset Point}
    (hn : 0 < n) (hl : 0 < l) (hm : 0 < m) (h : inBox n l S) :
    (tiled hn hl hm h).volume = (l+m)^3 / n := by
  have frame : (tiled hn hl hm h).frame.toLinearMap = (l+m) •
      (LinearMap.id : Point →ₗ[ℝ] Point) := by ext x : 1; rfl
  rw [Periodic.volume, Periodic.cellVolume, frame, LinearMap.det_smul,
    finrank_euclideanSpace_fin, LinearMap.det_id, mul_one, abs_of_pos (by positivity)]
  exact congrArg (fun u : ℕ => (l+m)^3 / u) h.1

theorem grows (hw : 0 < w) (hl : sizes w L) : Tendsto L atTop atTop := by
  have hc : Tendsto (fun n => L n ^ 3) atTop atTop := by
    apply (hl.2.pos_mul_atTop hw tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hc).congr'
  filter_upwards [hl.1] with n hn
  change (L n ^ 3) ^ (1/3:ℝ) = L n
  rw [← Real.rpow_natCast_mul hn.le,show (↑(3:ℕ) * (1/3:ℝ)) = 1 by norm_num, Real.rpow_one]

theorem sizesPad (hl : sizes w L) {m : ℕ → ℝ} (h : Tendsto (fun n => m n / L n) atTop (𝓝 0)) :
    Tendsto (fun n => (L n + m n)^3 / (n : ℝ)) atTop (𝓝 w) := by
  have h' := hl.2.mul ((h.const_add 1).pow 3)
  rw [add_zero,one_pow,mul_one] at h'
  apply h'.congr'
  filter_upwards [hl.1, eventually_gt_atTop 0] with n hn hp
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hp
  field_simp

theorem trial (hb : 1 < b) (hs : 3 < s) {n : ℕ} {l m : ℝ} {S : Finset Point}
    (hn : 0 < n) (hl : 0 < l) (hm : 1 ≤ m) (h : inBox n l S) :
    ∃ X : Periodic, X.reps = S ∧ X.volume = (l+m)^3 / n ∧
      X.energy (lj b s) ≤ finiteEnergy (lj b s) S / n := by
  have hm' := zero_lt_one.trans_le hm
  let X := tiled hn hl hm' h
  have near : ∀ x ∈ X.reps, ∀ y ∈ X.sites, y ∉ X.reps → 1 ≤ dist x y :=
    fun x hx y hy hv => hm.trans (gap hn hl hm' h x hx y hy hv)
  refine ⟨X,rfl,volume hn hl hm' h,?_⟩
  rw [Periodic.energy,show X.n = n from h.1]
  exact div_le_div_of_nonneg_right (energyBound hb hs near) (Nat.cast_nonneg _)

theorem select {E : Type} [Nonempty E] (P : ℕ → E → Prop)
    (h : ∀ᶠ n in atTop, ∃ y, P n y) :
    ∃ f : ℕ → E, ∀ᶠ n in atTop, P n (f n) := by
  have pointwise : ∀ n, ∃ y, (∃ t, P n t) → P n y := by
    intro n
    by_cases hh : ∃ y, P n y
    · exact ⟨_,fun _ => hh.choose_spec⟩
    · exact ⟨Classical.arbitrary E,fun ht => (hh ht).elim⟩
  choose f hf using pointwise
  exact ⟨f,h.mono hf⟩

theorem pad (hb : 1 < b) (hs : 3 < s) (hw : 0 < w) (hl : sizes w L) :
    ∃ X : ℕ → Periodic, Tendsto (fun n => (X n).volume) atTop (𝓝 w) ∧
      ∀ᶠ n in atTop, (X n).energy (lj b s) ≤ boxMin (lj b s) L n := by
  have existsCell : ∀ᶠ n in atTop, ∃ X : Periodic, X.volume = (L n + 1)^3 / n ∧
      X.energy (lj b s) ≤ boxMin (lj b s) L n := by
    filter_upwards [hl.1,eventually_gt_atTop 0] with n hn hp
    obtain ⟨e,he⟩ := FreeBounds.boxLeast hb (by linarith : 0 < s) n hn
    obtain ⟨S,hS,heq⟩ := he.1
    obtain ⟨X,_,hx,hx'⟩ := trial hb hs hp hn le_rfl hS
    exact ⟨X,hx,hx'.trans_eq (heq.trans he.csInf_eq.symm)⟩
  obtain ⟨_,X,_⟩ := existsCell.exists
  let _ : Nonempty Periodic := ⟨X⟩
  obtain ⟨f,hf⟩ := select _ existsCell
  refine ⟨f, ?_,hf.mono fun _ h => h.2⟩
  exact (sizesPad hl ((grows hw hl).const_div_atTop 1)).congr' (hf.mono fun _ h => h.1.symm)

end Padded

def slabTrials (W : Potential) (w : ℝ) : Prop :=
  ∀ L, sizes w L → ∀ (X Y : Periodic) (t : ℝ), 0 ≤ t → t ≤ 1 →
    t * X.volume + (1-t) * Y.volume ≤ w →
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ e ∈ boxValues W n (L n),
        e ≤ t * X.energy W + (1-t) * Y.energy W + err n

theorem ljBoundary {b s w : ℝ} (hb : 1 < b) (hs : 3 < s) (hw : 0 < w)
    (upper : slabTrials (lj b s) w) : BoundaryEstimates (lj b s) w where
  attain := fun _ hl => hl.1.mono fun _ hn => FreeBounds.boxLeast hb (by linarith) _ hn
  pad := by
    intro L hl
    obtain ⟨X,hv,he⟩ := Padded.pad hb hs hw hl
    exact ⟨X,fun _ => 0,hv,tendsto_const_nhds,by simpa using he⟩
  slabs := upper

end Crystal
