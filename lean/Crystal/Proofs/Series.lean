-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Stretch
public import Crystal.Proofs.GaussianMinimum
public import Crystal.Proofs.Physical
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Series

variable {A : Model} {E : Type} {U : Set Point} {D : Set E}

abbrev roots (U : Set Point) := {y // y ∈ U ∧ y ≠ (0:Point)}

def value (W : Potential) (U : Set Point) (f : E → Point → ℝ) (x : E) :=
  (∑' y : roots U, W (f x y.val)) / 2

theorem powers {k m : ℝ} (hk : 3 < k) (hm : 0 < m)
    {X : Periodic} (hx : X.sites = U)
    {f : E → Point → ℝ} (lo : ∀ x ∈ D, ∀ y, m * ‖y‖ ≤ f x y) :
    ∃ g : roots U → ℝ, Summable g ∧ ∀ y : roots U, ∀ x ∈ D, power k (f x y.val) ≤ g y := by
  refine ⟨_,(Radius.powerSum hx hk).mul_left (m ^ (-k)),?_⟩
  intro y x h
  unfold power
  rw [← Real.mul_rpow hm.le (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (norm_pos_iff.mpr y.property.2))
    (lo x h _) (by linarith)

theorem summableBound (a : A.allowed) {m : ℝ} (hm : 0 < m)
    {X : Periodic} (hx : X.sites = U)
    {f : E → Point → ℝ} (lo : ∀ x ∈ D, ∀ y, m * ‖y‖ ≤ f x y) :
    ∃ g : roots U → ℝ, Summable g ∧ ∀ y : roots U, ∀ x ∈ D, ‖A.W (f x y.val)‖ ≤ g y := by
  have hs : 3 < A.s := lt_trans (by norm_num) a.2.1
  have hp : 0 < A.s := by linarith
  have hpos (y : roots U) (x : E) (h : x ∈ D) : 0 < f x y.val :=
    (mul_pos hm (norm_pos_iff.mpr y.property.2)).trans_le (lo x h _)
  cases h : A.gaussian
  · obtain ⟨g,hg,bg⟩ := powers (hs.trans (lt_mul_of_one_lt_left hp a.1)) hm hx lo
    obtain ⟨q,hq,bq⟩ := powers hs hm hx lo
    have hu := (a.2.2 h).1
    refine ⟨_,hg.add (hq.mul_left A.u),fun y x he => ?_⟩
    simp only [Model.W,h,Bool.false_eq_true,ite_false]
    apply (norm_sub_le _ _).trans
    have pos := hpos y x he
    rw [Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
      Real.norm_of_nonneg (mul_nonneg hu (Real.rpow_nonneg pos.le _))]
    exact add_le_add (bg y x he) (mul_le_mul_of_nonneg_left (bq y x he) hu)
  · obtain ⟨k,C,hk,hC,bound⟩ := (Positive.gaussian hp).decay
    obtain ⟨g,hg,bg⟩ := powers (by linarith : 3 < k) hm hx lo
    refine ⟨_,(hg.mul_left C).mul_left (Real.exp A.s),fun y x he => ?_⟩
    simp only [Model.W,h,ite_true,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show -A.s*(f x y.val ^ 2-1) = A.s + -A.s * f x y.val ^ 2 by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (bound _ (hpos y x he)).trans (mul_le_mul_of_nonneg_left (bg y x he) hC.le)

theorem continuous [TopologicalSpace E] (a : A.allowed) {m : ℝ} (hm : 0 < m)
    {X : Periodic} (hx : X.sites = U)
    {f : E → Point → ℝ} (cont : ∀ y, ContinuousOn (fun x => f x y) D)
    (lo : ∀ x ∈ D, ∀ y, m * ‖y‖ ≤ f x y) : ContinuousOn (value A.W U f) D := by
  obtain ⟨g,hg,bound⟩ := summableBound a hm hx lo
  have hc : ContinuousOn A.W (Set.Ioi 0) := by
    unfold Model.W
    cases A.gaussian
    · simp only [Bool.false_eq_true,ite_false]
      exact (CompactPairs.continuousPower (A.b*A.s)).sub
        ((CompactPairs.continuousPower A.s).const_mul A.u)
    · simp only [ite_true]
      fun_prop
  unfold value
  apply ContinuousOn.div_const
  apply continuousOn_tsum (u := g) _ hg bound
  intro y
  exact hc.comp (cont y.val) fun x h =>
    (mul_pos hm (norm_pos_iff.mpr y.property.2)).trans_le (lo x h _)

theorem fccValue (W : Potential) {a : ℝ} (h : 0 < a) :
    siteEnergy W (fcc a) = value W (fcc 1) (fun t x => t*‖x‖) a := by
  have eq := Dilate.fcc_site (W := fun r => W (a*r)) (V := W) (m := 1)
    h (fun _ _ => (one_mul _).symm) 1
  rw [mul_one,one_mul] at eq
  rw [eq]
  simp only [siteEnergy,pointedEnergy,value,dist_zero_left]

def radius (x : ℝ × ℝ) (y : Point) :=
  x.1 * ‖Radius.stretch (Model.layer x.1 x.2 / x.1) y‖

theorem hcpValue (W : Potential) {x : ℝ × ℝ} (ha : 0 < x.1)
    (hd : 0 < Model.layer x.1 x.2) :
    siteEnergy W (hcp x.1 (Model.layer x.1 x.2)) = value W (hcp 1 1) radius x := by
  let q := Model.layer x.1 x.2 / x.1
  have hq : 0 < q := div_pos hd ha
  let e := (Radius.vertical hq).trans (Dilate.scale ha).toEquiv
  have he : e '' hcp 1 1 = hcp x.1 (Model.layer x.1 x.2) := by
    change ((fun u => x.1 • u) ∘ (Radius.vertical hq)) '' hcp 1 1 = _
    rw [Set.image_comp,Radius.stretch_sites]
    change Dilate.cloud _ _ = _
    rw [Physical.hex_image ha,mul_one,mul_div_cancel₀ _ ha.ne']
  have he0 : e 0 = 0 := by
    change x.1 • Radius.stretch q 0 = 0
    rw [Radius.stretch_zero,smul_zero]
  let equiv : roots (hcp 1 1) ≃ roots (hcp x.1 (Model.layer x.1 x.2)) :=
    e.subtypeEquiv (fun y => by
      rw [← he]
      refine and_congr ?_ (by rw [← he0,e.injective.ne_iff,he0])
      simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right])
  rw [siteEnergy,pointedEnergy,← equiv.tsum_eq]
  unfold value
  apply congrArg (· / 2)
  apply tsum_congr
  intro y
  change W (dist 0 (x.1 • Radius.stretch q y.val)) = _
  rw [dist_zero_left,norm_smul,Real.norm_of_nonneg ha.le]
  rfl

end Series

end Crystal
