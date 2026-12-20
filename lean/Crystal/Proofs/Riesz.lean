-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Repulsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Riesz

def side (n : ℕ) : ℝ := (n : ℝ) ^ (1/3 : ℝ)

theorem sidePos {n : ℕ} (hn : 0 < n) : 0 < side n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem sideSizes : sizes 1 side := by
  refine ⟨(eventually_gt_atTop 0).mono fun _ h => sidePos h, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold side
  rw [← Real.rpow_mul_natCast hn'.le, show (1/3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num,
    Real.rpow_one, div_self hn'.ne']

theorem scaleSum (k : ℝ) {a : ℝ} (ha : 0 < a) (S : Finset Point) :
    pairSum (power k) (S.image (fun x => a • x)) = a ^ (-k) * pairSum (power k) S := by
  have hinj := smul_right_injective Point ha.ne'
  unfold pairSum
  rw [Finset.sum_image hinj.injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Subsingleton.elim (fun u v : Point => Classical.propDecidable (u = v))
        (inferInstance : DecidableEq Point)]
  rw [← Finset.image_erase hinj S x, Finset.sum_image hinj.injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold power
  rw [dist_smul₀, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le dist_nonneg]

theorem scaleBox {a L : ℝ} (ha : 0 < a) {n : ℕ} {S : Finset Point}
    (hs : inBox n L S) :
    inBox n (a*L) (S.image fun x => a • x) := by
  refine ⟨(Finset.card_image_of_injective S (smul_right_injective Point ha.ne')).trans hs.1, ?_⟩
  intro x hx i
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hi := hs.2 hy i
  change 0 ≤ a * y i ∧ a * y i ≤ a * L
  exact ⟨mul_nonneg ha.le hi.1, mul_le_mul_of_nonneg_left hi.2 ha.le⟩

theorem scaleEnergy (k : ℝ) {n : ℕ} (hn : 0 < n) (S : Finset Point) :
    (n : ℝ) ^ (-1-k/3) * pairSum (power k) S =
      2 * (finiteEnergy (power k) (S.image fun x => side n • x) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [finiteEnergy, scaleSum k (sidePos hn), side, ← Real.rpow_mul hn'.le,
      show (-1-k/3 : ℝ) = 1/3 * (-k) - 1 by ring, Real.rpow_sub hn', Real.rpow_one]
  ring

/-- A minimizing configuration in the expanded box shrinks to a minimizer
on the unit cube. Trial configurations expand in the opposite direction. -/
theorem scaleMinimum (k : ℝ) {n : ℕ} (hn : 0 < n) {e : ℝ}
    (he : IsLeast (boxValues (power k) n (side n)) e) :
    rieszScaled (cube 1) k n = 2 * boxMin (power k) side n := by
  obtain ⟨S, hs, hS⟩ := he.1
  let U := S.image fun x => (side n)⁻¹ • x
  have ha := sidePos hn
  have hu : inBox n 1 U := by
    simpa [U, ha.ne'] using scaleBox (inv_pos.mpr ha) hs
  have hi : U.image (fun x => side n • x) = S := by
    simp [U, Finset.image_image, Function.comp_def, smul_inv_smul₀ ha.ne']
  have unitMin : rieszMin (cube 1) k n = pairSum (power k) U := by
    apply IsLeast.csInf_eq
    refine ⟨⟨U, hu.1, hu.2, rfl⟩, ?_⟩
    rintro _ ⟨T, ht, hc, rfl⟩
    have hex : inBox n (side n) (T.image fun x => side n • x) := by
      simpa using scaleBox ha (show inBox n 1 T from ⟨ht, hc⟩)
    have hle := he.2 (show finiteEnergy (power k) (T.image fun x => side n • x) / n ∈
      boxValues (power k) n (side n) from ⟨_, hex, rfl⟩)
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-1-k/3))
    rw [scaleEnergy k hn, scaleEnergy k hn, hi, hS]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  rw [rieszScaled, unitMin, scaleEnergy k hn, hi, hS, boxMin, he.csInf_eq]

theorem identify (k : ℝ) (h : RepulsiveInputs (power k) 1) :
    Tendsto (rieszScaled (cube 1) k) atTop (𝓝 (unitZeta k)) := by
  have hbox := ((repulsiveLimit h) side sideSizes).2
  have hz : (2 : ℝ) * fccEnergy (power k) 1 = unitZeta k := by
    unfold fccEnergy siteEnergy pointedEnergy unitZeta
    ring
  rw [← hz]
  apply (hbox.const_mul 2).congr'
  filter_upwards [h.boundary.attain side sideSizes, eventually_gt_atTop 0] with n hl hn
  obtain ⟨v, hv⟩ := hl
  exact (scaleMinimum k hn hv).symm

end Riesz

theorem riesz_limit_proof (data : powerData) (bhs : bhsTransfer) :
    ∀ᶠ k : ℝ in atTop, ∀ (d : ℕ) (A : Set (Ambient d)), admissible3 A →
      Tendsto (rieszScaled A k) atTop (𝓝 (unitZeta k / measure3 A ^ (k/3))) := by
  filter_upwards [data, eventually_gt_atTop (3 : ℝ)] with k hk hk3
  obtain ⟨C, hc, hall⟩ := bhs k hk3
  have hC := tendsto_nhds_unique hc (Riesz.identify k (hk 1 zero_lt_one))
  rw [← hC]
  exact hall

end Crystal
