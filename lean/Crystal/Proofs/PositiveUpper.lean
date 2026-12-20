-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.PositiveLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Positive

open Slab Tiling MeasureTheory
open scoped Pointwise

variable {W : Potential} {z w : ℝ} {L : ℕ → ℝ}

theorem subCost (h : Law W) (hz : 0 < z) (S : Finset Point) (sub : (S : Set Point) ⊆ fcc z)
    (x : Point) (hx : x ∈ S) :
    (∑ y ∈ S.erase x, W (dist x y)) ≤ 2 * siteEnergy W (fcc z) := by
  let X := Cubic.lattice hz
  have ht : X.sites = fcc z := Cubic.sites hz
  have hs : (S : Set Point) ⊆ X.sites := sub.trans ht.ge
  let F := S.erase x
  let e : F → neighbors X x := fun y =>
    ⟨y.val, hs (Finset.mem_erase.mp y.property).2, (Finset.mem_erase.mp y.property).1⟩
  have hi : Function.Injective e := fun _ _ he =>
    Subtype.ext (congrArg (fun a : neighbors X x => a.val) he)
  have le := (sum h X x).sum_le_tsum (F.attach.image e)
    (fun y _ => h.nonneg _ (dist_pos.mpr y.property.2.symm))
  rw [Finset.sum_image hi.injOn] at le
  rw [← Cubic.atSite W (sub hx), ← ht, pointedEnergy, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (by norm_num)]
  exact (Finset.sum_attach F (fun y => W (dist x y))).ge.trans le

theorem finiteBound (h : Law W) (hz : 0 < z) {S : Finset Point}
    (sub : (S : Set Point) ⊆ fcc z) : finiteEnergy W S ≤ S.card * siteEnergy W (fcc z) := by
  have bound := Finset.sum_le_sum (s := S) (subCost h hz S sub)
  change FreeBounds.total S (FreeBounds.kernel W) ≤ _ at bound
  rw [FreeBounds.twice,Finset.sum_const,nsmul_eq_mul] at bound
  linarith only [bound]

/-- Count lattice sites in an expanding cube by covering the interior
with fundamental cells whose base points belong to the cube. -/
theorem fillFCC (hz : 0 < z) (hw : 0 < w) (hl : sizes w L)
    (hv : z^3 / Real.sqrt 2 < w) :
    ∀ᶠ n in atTop, ∃ S : Finset Point, inBox n (L n) S ∧ (S : Set Point) ⊆ fcc z := by
  let X := Cubic.lattice hz
  have eq : X.cellVolume = z^3 / Real.sqrt 2 := by
    have v := Cubic.volume hz
    rw [Periodic.volume,Periodic.n,show (Cubic.lattice hz).reps = {0} by rfl,
      Finset.card_singleton,Nat.cast_one,div_one] at v
    exact v
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded (basis X))
  have limit := interior hw hl 1 R
  rw [one_mul] at limit
  filter_upwards [limit.eventually_const_lt hv, innerPositive hw hl zero_lt_one R,
    eventually_gt_atTop 0] with n hn hi hp
  let V := fcc z ∩ cube (L n)
  have enough : ∃ D : Finset Point, (D : Set Point) ⊆ V ∧ n ≤ D.card := by
    rcases Set.finite_or_infinite V with hf | hf
    · obtain ⟨D,hD⟩ := hf.exists_finset_coe
      refine ⟨D,hD.subset,?_⟩
      let B := rect (innerOrigin 0 R) (innerWidth (widths 1 (L n)) R)
      have cover : B ⊆ ⋃ v ∈ D, v +ᵥ domain X := by
        intro y hy
        let v : Point := (ZSpan.floor (basis X) y).val
        have hy' : y-v ∈ domain X := ZSpan.fract_mem_fundamentalDomain (basis X) y
        have vin : v ∈ V := by
          constructor
          · rw [← Cubic.sites hz]
            have z0 : (0:Point) ∈ X.reps := Finset.mem_singleton_self _
            simpa only [zero_add] using
              (located (X := X) ⟨0,z0⟩ (ZSpan.floor (basis X) y))
          · intro i
            have hdist : |y i - v i| ≤ R := (PiLp.norm_apply_le (y-v) i).trans (hR _ hy')
            have hwidth : widths 1 (L n) i ≤ L n := by
              fin_cases i <;> simp [widths]
            have hh : (0 : ℝ)+R ≤ y i ∧ y i ≤ (0 : ℝ)+R+(widths 1 (L n) i - 2*R) := hy i
            constructor <;> linarith only [hh.1,hh.2,hwidth,(abs_le.mp hdist).1,(abs_le.mp hdist).2]
        exact Set.mem_iUnion₂.mpr ⟨v,show v ∈ (D : Set Point) by rwa [hD],
          Set.mem_vadd_set.mpr ⟨y-v,hy',add_sub_cancel _ _⟩⟩
      have bound := countCells X B D cover
      rw [rectVolume _ _ hi] at bound
      rw [← eq,lt_div_iff₀ (Nat.cast_pos.mpr hp)] at hn
      have cnt : (n : ℝ) < D.card := by
        apply lt_of_mul_lt_mul_right _ (cell_pos X).le
        rw [mul_comm]
        exact hn.trans_le bound
      exact Nat.cast_le.mp cnt.le
    · obtain ⟨D,sub,hc⟩ := hf.exists_subset_card_eq n
      exact ⟨D,sub,hc.ge⟩
  obtain ⟨D,sub,hcnt⟩ := enough
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq hcnt
  exact ⟨S,⟨hc,fun _ hx => (sub (hS hx)).2⟩,fun _ hx => (sub (hS hx)).1⟩

def attained (W : Potential) (w : ℝ) : Prop :=
  ∀ L, sizes w L → ∀ᶠ n in atTop, ∃ e, IsLeast (boxValues W n (L n)) e

/-- At fixed density, a single contracted FCC trial beats the prescribed
two-phase upper bound because the latter lies above the supporting plane. -/
theorem upper (h : Law W) (hw : 0 < w) (att : attained W w)
    (support : ∃ p : ℝ, 0 < p ∧ ∀ X : Periodic, fccEnergy W w + p*w ≤ enthalpy W p X) :
    slabTrials W w := by
  intro L hl X Y t ht ht' hv
  obtain ⟨p,hp,hpr⟩ := support
  let e := t * X.energy W + (1-t)*Y.energy W
  have hmix : fccEnergy W w ≤ e := by
    have left := mul_le_mul_of_nonneg_left (hpr X) ht
    have right := mul_le_mul_of_nonneg_left (hpr Y) (sub_nonneg.mpr ht')
    unfold enthalpy at left right
    unfold e
    linarith only [left,right,mul_le_mul_of_nonneg_left hv hp.le]
  let err (n : ℕ) := max 0 (boxMin W L n - e)
  refine ⟨err,tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · exact fun _ h' => Eventually.of_forall fun _ => h'.trans_le (le_max_left _ _)
  · intro ε he
    obtain ⟨z,hz,vol,cost⟩ := tightFCC h hw he
    filter_upwards [fillFCC hz hw hl vol,att L hl,eventually_gt_atTop 0] with n hS least hp'
    obtain ⟨S,hs,sub⟩ := hS
    obtain ⟨v,minimal⟩ := least
    have hle : boxMin W L n ≤ finiteEnergy W S / n := by
      rw [boxMin,minimal.csInf_eq]
      exact minimal.2 ⟨S,hs,rfl⟩
    have hc := finiteBound h hz sub
    rw [hs.1] at hc
    have hu := hle.trans ((div_le_iff₀ (Nat.cast_pos.mpr hp')).mpr
      (hc.trans_eq (mul_comm _ _)))
    exact max_lt he (by linarith only [hu,hmix,cost])
  · filter_upwards [att L hl] with n hmin
    obtain ⟨v,hv⟩ := hmin
    refine ⟨v,hv.1,?_⟩
    change v ≤ e + err n
    have he : v = boxMin W L n := hv.csInf_eq.symm
    rw [he]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)

end Positive
end Crystal
