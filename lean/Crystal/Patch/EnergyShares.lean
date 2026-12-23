-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.EnergyLinear
public import Crystal.Patch.EnergyVolume

/-! The Voronoi volumes of the regular sites and the equal shares of the cells at these sites differ
by the length errors of the contacts at the boundary of the regular part. -/

@[expose] public section
noncomputable section
open Real Set Metric MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-- Cells inside the regular part give their whole volume to regular sites, in both counts. Only the
cells with regular and other vertices contribute to the difference. -/
theorem shares_volume : ∃ ε > (0:ℝ), ε ≤ 1/100 ∧ ∃ C > (0:ℝ), ∀ Λ Z G D, Cfg Λ Z G D 8 ε →
    |∑ x ∈ D with x ∈ G, (volume.real (Cells.Vor Z x) - ∑ S ∈ cellsAt Z x, vol S/S.card)|
      ≤ C*Bdry Z G 4 D := by
  obtain ⟨C₁, hC₁, ε₁, hε₁, hε₁', hshare⟩ := chart_share
  obtain ⟨K₂, hK₂, hmix⟩ := mixed_edges
  refine ⟨ε₁, hε₁, hε₁', C₁*K₂, by positivity, fun Λ Z G D hcfg => ?_⟩
  have hZ := hcfg.sep
  have hR := hcfg.rep
  have hG : Inv Λ G := Inv.of hcfg.inv
  have h1 : ∑ x ∈ D with x ∈ G, (volume.real (Cells.Vor Z x) - ∑ S ∈ cellsAt Z x, vol S/S.card)
      = ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, (sv S x - vol S/S.card) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨a, φ, hch⟩ := hcfg.cha x (Finset.mem_filter.1 hx).2
    rw [volume_vor hZ hch hε₁', Finset.sum_sub_distrib]
  have h4 := balanced (D := D) hZ hR hG (δ := fun S x => sv S x - vol S/S.card)
    (e := fun S => C₁*eSum Z (fun l => |l - 1|) S)
    (fun l _ S x => by simp only [sv_sh, vol_sh, card_sh])
    (fun S hS => by
      have h5 : (S.card : ℝ) ≠ 0 := by
        rcases hS.card with h | h <;> rw [h] <;> norm_num
      have h6 : S.Nonempty := Finset.card_pos.1 (by rcases hS.card with h | h <;> omega)
      rw [Finset.sum_sub_distrib, sum_sv h6, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring)
    (fun S hS x hxS hxG => by
      obtain ⟨a, φ, hch⟩ := hcfg.cha x hxG
      exact hshare Z x ε₁ a φ hZ hch le_rfl S ((mem_cellsAt hZ).2 ⟨hS, hxS⟩))
  rw [h1, mul_assoc]
  refine h4.trans ?_
  have h7 := mul_le_mul_of_nonneg_left (hmix Λ Z G D hZ hR hG) hC₁.le
  refine le_trans (le_of_eq ?_) h7
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

end Crystal.Patch
