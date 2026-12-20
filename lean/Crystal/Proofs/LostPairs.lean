-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Blocks
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Block

variable {b s A : ℝ} {X : Periodic} {x : Point}

abbrev Neighbors (X : Periodic) (x : Point) := {y // y ∈ X.sites ∧ y ≠ x}

def loss (X : Periodic) (x : Point) (b s : ℝ) (k : ℕ) (u : Index) (y : Neighbors X x) :=
  if y.val + X.shift u ∉ points X k then b * power s (dist x y.val) else 0

def moment (X : Periodic) (x : Point) (A b s : ℝ) (y : Neighbors X x) :=
  6 * (2 + A * dist x y.val) * (b * power s (dist x y.val))

theorem series (X : Periodic) (x : Point) (hs : 3 < s) :
    Summable (fun y : Neighbors X x => power s (dist x y.val)) := by
  let f : Neighbors X x → X.sites := fun y => ⟨y.val,y.property.1⟩
  have hin : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : X.sites => z.val) h)
  have h := (Padded.powers X x s hs).comp_injective hin
  exact h.congr fun _ => rfl

theorem lossSum (hb : 1 < b) (hs : 3 < s) (X : Periodic) (x : Point)
    (k : ℕ) (u : Index) : Summable (loss X x b s k u) := by
  have pos (y : Neighbors X x) : 0 ≤ b * power s (dist x y.val) :=
    mul_nonneg (zero_lt_one.trans hb).le (Real.rpow_nonneg dist_nonneg _)
  apply Summable.of_nonneg_of_le _ _ ((series X x hs).mul_left b)
  · intro y
    unfold loss
    split
    · exact pos y
    · exact le_rfl
  · intro y
    unfold loss
    split
    · exact le_rfl
    · exact pos y

theorem momentSum (X : Periodic) (x : Point) (A b : ℝ) (hs : 4 < s) :
    Summable (moment X x A b s) := by
  have h₁ := (series X x (by linarith : 3 < s)).mul_left (12*b)
  have h₂ := (series X x (by linarith : 3 < s-1)).mul_left (6*A*b)
  apply (h₁.add h₂).congr
  intro y
  have hp : 0 < dist x y.val := dist_pos.mpr y.property.2.symm
  simp only [moment, power, show -(s-1) = 1 + (-s) by ring, Real.rpow_add hp, Real.rpow_one]
  ring

theorem oneSite (hb : 1 < b) (hs : 3 < s) {k : ℕ} (u : Index)
    (x : Point) (X : Periodic) :
    ∑ y ∈ (points X k).erase (x+X.shift u), lj b s (dist (x+X.shift u) y) ≤
      2 * pointedEnergy (lj b s) X.sites x + ∑' y, loss X x b s k u y := by
  let F := (points X k).erase (x+X.shift u)
  have lift (y : F) : y.val - X.shift u ∈ X.sites ∧ y.val - X.shift u ≠ x := by
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp y.property
    have hy' : y.val ∈ X.sites := by
      obtain ⟨⟨z,v⟩,hz,hz'⟩ := Finset.mem_image.mp hy
      exact ⟨z,(Finset.mem_product.mp hz).1,v,hz'.symm⟩
    constructor
    · rw [sub_eq_add_neg]
      exact Tiling.add_shift hy'
        ⟨-X.shift u,(Tiling.L X).neg_mem ((Tiling.shifts X _).mpr ⟨u,rfl⟩)⟩
    · exact fun he => hne (sub_eq_iff_eq_add.mp he)
  let e : F → Neighbors X x := fun y => ⟨y.val-X.shift u,lift y⟩
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (sub_left_inj.mp (congrArg (fun z : Neighbors X x => z.val) h))
  let f := fun y : Neighbors X x => lj b s (dist x y.val)
  have hf : Summable f := Padded.summable X x hb hs
  have hg := lossSum hb hs X x k u
  have bound := (hf.add hg).sum_le_tsum (F.attach.image e) (by
    intro y hy
    have out : y.val + X.shift u ∉ points X k := by
      intro hit
      have hin : y.val + X.shift u ∈ F :=
        Finset.mem_erase.mpr ⟨fun h => y.property.2 (add_right_cancel h), hit⟩
      apply hy
      refine Finset.mem_image.mpr ⟨⟨_,hin⟩,Finset.mem_attach _ _,?_⟩
      exact Subtype.ext (add_sub_cancel_right _ _)
    simp only [f, loss, ite_eq_left out, lj,power,sub_add_cancel]
    exact Real.rpow_nonneg dist_nonneg _)
  rw [hf.tsum_add hg, Finset.sum_image hi.injOn] at bound
  rw [pointedEnergy, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply le_trans _ bound
  rw [← Finset.sum_attach F (fun y => lj b s (dist (x+X.shift u) y))]
  apply Finset.sum_le_sum
  intro y _
  have hy : (e y).val + X.shift u ∈ points X k := by
    change y.val - X.shift u + X.shift u ∈ _
    rw [sub_add_cancel]
    exact (Finset.mem_erase.mp y.property).2
  simp only [f, loss, ite_eq_right (not_not.mpr hy), add_zero]
  have hd : dist (x+X.shift u) y.val = dist x (e y).val := by
    rw [← dist_add_right x (e y).val (X.shift u)]
    change _ = dist _ (y.val - X.shift u + X.shift u)
    rw [sub_add_cancel]
  rw [hd]

theorem totalLoss (hb : 1 < b) (hs : 4 < s) (k : ℕ)
    (h : ∀ y ∈ X.sites, (((box k).filter (fun u => y + X.shift u ∉ points X k)).card : ℝ)
        ≤ (k : ℝ)^2 * (6 * (2 + A * dist x y))) :
    (∑ u ∈ box k, ∑' y, loss X x b s k u y) ≤ (k : ℝ)^2 * ∑' y, moment X x A b s y := by
  have hu : ∀ u ∈ box k, Summable (loss X x b s k u) :=
    fun u _ => lossSum hb (by linarith) X x k u
  rw [← Summable.tsum_finsetSum hu, ← tsum_mul_left]
  apply (summable_sum hu).tsum_le_tsum _ ((momentSum X x A b hs).mul_left _)
  intro y
  unfold loss moment
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((k : ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (h _ y.property.1) (mul_nonneg
    (zero_lt_one.trans hb).le (Real.rpow_nonneg (dist_nonneg (x := x) (y := y.val)) (-s)))

theorem cost (X : Periodic) (hb : 1 < b) (hs : 4 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      finiteEnergy (lj b s) (points X k) ≤ (k : ℝ)^3 * X.total (lj b s) + C * (k : ℝ)^2 := by
  obtain ⟨A,_,hA⟩ := missing X
  let Q := ∑ x ∈ X.reps, ∑' y, moment X x A b s y
  refine ⟨|Q| + 1, by positivity, ?_⟩
  intro k
  have key : 2 * finiteEnergy (lj b s) (points X k) ≤
      (k : ℝ)^3 * (2 * X.total (lj b s)) + (k : ℝ)^2 * Q := by
    rw [← FreeBounds.twice, FreeBounds.total]
    unfold points
    rw [Finset.sum_image (siteInj X k), Finset.sum_product]
    unfold Q Periodic.total
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    apply (Finset.sum_le_sum (s := box k) fun u _ =>
      oneSite hb (by linarith : 3 < s) (k := k) u x X).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,boxCount,Nat.cast_pow]
    exact add_le_add le_rfl (totalLoss hb hs k (fun y hy => hA _ hx _ hy k))
  linarith only [key, mul_le_mul_of_nonneg_left (le_abs_self Q) (sq_nonneg (k : ℝ)),
    mul_nonneg (sq_nonneg (k : ℝ)) (abs_nonneg Q),sq_nonneg (k : ℝ)]

end Block
end Crystal
