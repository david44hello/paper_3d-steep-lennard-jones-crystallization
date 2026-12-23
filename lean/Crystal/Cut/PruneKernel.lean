-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Grid
public import Crystal.Proofs.LostPairs
public import Crystal.Proofs.Reduction
public import Mathlib

/-!
# Inverse power sums over sets with few points in every small cube

Space is divided into cubes of side one quarter. The sum of a truncated inverse power over a
set is at most the largest number of points in a cube times a universal constant.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect.Pruning
open Filter Topology
open scoped Classical
open Block (Index)
open Crystal.Positive (integer weight)

/-- Index of the cube of side one quarter that contains the point. -/
def cubeOf (x : Point) : Index := fun i => ⌊4 * x i⌋

/-- Two points in the same cube have distance less than one half. -/
theorem cubeOf_close {y z : Point} (h : cubeOf y = cubeOf z) : dist y z < 1/2 := by
  have one (i : Fin 3) : (y i - z i)^2 < 1/16 := by
    have hi : ⌊4 * y i⌋ = ⌊4 * z i⌋ := congrFun h i
    have h' := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor hi)
    nlinarith only [h'.1,h'.2]
  rw [EuclideanSpace.dist_eq,Real.sqrt_lt' (by norm_num),Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  linarith only [one 0,one 1,one 2]

theorem cubeOf_near (x : Point) : ‖integer (cubeOf x) - (4:ℝ) • x‖ ≤ 2 := by
  have one (i : Fin 3) : ‖(integer (cubeOf x) - (4:ℝ) • x) i‖^2 ≤ 1 := by
    change ‖((⌊4 * x i⌋ : ℤ) : ℝ) - 4 * x i‖^2 ≤ 1
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith only [Int.floor_le (4 * x i),Int.lt_floor_add_one (4 * x i)]
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by norm_num),Fin.sum_univ_three]
  linarith only [one 0,one 1,one 2]

theorem cubeOf_far (y z : Point) :
    ‖integer (cubeOf y - cubeOf z)‖ ≤ 4 * dist y z + 4 := by
  have e : integer (cubeOf y - cubeOf z) =
      (integer (cubeOf y) - (4:ℝ) • y) - (integer (cubeOf z) - (4:ℝ) • z) + (4:ℝ) • (y-z) := by
    ext i
    simp [integer]
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,dist_eq_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  linarith only [norm_sub_le (integer (cubeOf y) - (4:ℝ) • y) (integer (cubeOf z) - (4:ℝ) • z),
    cubeOf_near y,cubeOf_near z]

/-- The inverse eighth power, truncated at one. -/
def kern (r : ℝ) : ℝ := min 1 (r ^ (-8:ℝ))

/-- A summable bound for the kernel between two cubes with a given difference of indices. -/
def cubeCost (j : Index) : ℝ := (if j = 0 then 1 else 0) + (8:ℝ)^(8:ℝ) * weight j

def cubeMass : ℝ := ∑' j, cubeCost j

theorem cubeCost_nn (j : Index) : 0 ≤ cubeCost j :=
  add_nonneg (by split <;> norm_num) (mul_nonneg (by positivity) (Positive.weightNonneg j))

theorem cubeCost_sum : Summable cubeCost :=
  (hasSum_ite_eq (0 : Index) (1:ℝ)).summable.add (Positive.weights.mul_left _)

theorem cubeMass_nn : 0 ≤ cubeMass := tsum_nonneg cubeCost_nn

theorem kern_cube (y z : Point) : kern (dist y z) ≤ cubeCost (cubeOf y - cubeOf z) := by
  set j := cubeOf y - cubeOf z with hj
  by_cases h : j = 0
  · have w := mul_nonneg (show (0:ℝ) ≤ 8^(8:ℝ) by positivity) (Positive.weightNonneg j)
    unfold cubeCost
    rw [ite_eq_left h]
    linarith only [w,min_le_left 1 (dist y z ^ (-8:ℝ)),show kern (dist y z) ≤ 1 from min_le_left _ _]
  have hm := Positive.integerNorm h
  have far := cubeOf_far y z
  rw [← hj] at far
  have eq : cubeCost j = (‖integer j‖/8)^(-8:ℝ) := by
    unfold cubeCost weight power
    rw [ite_eq_right h,zero_add,Real.div_rpow (norm_nonneg _) (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),div_inv_eq_mul,mul_comm]
  rw [eq]
  rcases le_or_gt (‖integer j‖/8) (dist y z) with near | near
  · exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith only [hm]) near (by norm_num))
  · refine (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (by linarith only [hm]) (by linarith only [far,near]) (by norm_num))

/-- The kernel sum is controlled by the largest number of points in a cube. -/
theorem kernSum {F : Finset Point} {N : ℕ}
    (h : ∀ j, (F.filter (cubeOf · = j)).card ≤ N) (x : Point) :
    ∑ y ∈ F, kern (dist x y) ≤ N * cubeMass := by
  apply (Finset.sum_le_sum fun y _ => kern_cube x y).trans
  rw [← Finset.sum_fiberwise_of_maps_to (t := F.image cubeOf) (g := cubeOf)
    (fun y hy => Finset.mem_image_of_mem _ hy)]
  have fib (j : Index) : ∑ y ∈ F.filter (cubeOf · = j), cubeCost (cubeOf x - cubeOf y) ≤
      N * cubeCost (cubeOf x - j) := by
    rw [Finset.sum_congr rfl (g := fun _ => cubeCost (cubeOf x - j))
      (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (cubeCost_nn _)
  apply (Finset.sum_le_sum fun j _ => fib j).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  have sm : Summable fun j => cubeCost (cubeOf x - j) :=
    (Equiv.subLeft (cubeOf x)).summable_iff.mpr cubeCost_sum
  exact (sm.sum_le_tsum _ fun j _ => cubeCost_nn _).trans_eq
    ((Equiv.subLeft (cubeOf x)).tsum_eq cubeCost)

/-- A separated set has at most one point in every cube. -/
theorem sep_count {S : Set Point} (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ dist x y)
    (F : Finset Point) (hF : (F : Set Point) ⊆ S) (j : Index) :
    (F.filter (cubeOf · = j)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
  by_contra hne
  exact (cubeOf_close (ex.trans ey.symm)).not_ge (h x (hF hx) y (hF hy) hne)

/-- A lower bound for a sum over the other points of a set, with finitely many terms kept. -/
theorem split_lower {f : Point → ℝ} {S : Set Point} {x : Point} {N : ℕ} {β : ℝ}
    (sm : Summable fun y : {y // y ∈ S ∧ y ≠ x} => f y.val) (G : Finset Point)
    (hG : ∀ y ∈ G, y ∈ S ∧ y ≠ x) (hβ : 0 ≤ β)
    (hf : ∀ y ∈ S, y ≠ x → y ∉ G → -(β * kern (dist x y)) ≤ f y)
    (count : ∀ F : Finset Point, (F : Set Point) ⊆ S →
      ∀ j, (F.filter (cubeOf · = j)).card ≤ N) :
    ∑ y ∈ G, f y - β * (N * cubeMass) ≤ ∑' y : {y // y ∈ S ∧ y ≠ x}, f y.val := by
  let G' : Finset {y // y ∈ S ∧ y ≠ x} := G.subtype _
  apply ge_of_tendsto sm.hasSum
  filter_upwards [eventually_ge_atTop G'] with U hU
  let F := U.map (Function.Embedding.subtype _)
  have hF : ∑ y ∈ U, f y.val = ∑ y ∈ F, f y := 
    (Finset.sum_map U (Function.Embedding.subtype _) f).symm
  have mem (y : Point) (hy : y ∈ F) : y ∈ S ∧ y ≠ x := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    exact z.property
  have sub : G ⊆ F := fun y hy => Finset.mem_map.mpr
    ⟨⟨y,hG y hy⟩,hU (Finset.mem_subtype.mpr hy),rfl⟩
  rw [hF,← Finset.sum_sdiff sub]
  have low : -(β * (N * cubeMass)) ≤ ∑ y ∈ F \ G, f y := by
    have k := kernSum (F := F \ G) (count _ fun y hy =>
      (mem y (Finset.mem_sdiff.mp hy).1).1) x
    have t := Finset.sum_le_sum (s := F \ G) fun y hy =>
      hf y (mem y (Finset.mem_sdiff.mp hy).1).1 (mem y (Finset.mem_sdiff.mp hy).1).2
        (Finset.mem_sdiff.mp hy).2
    rw [Finset.sum_neg_distrib,← Finset.mul_sum] at t
    linarith only [t,mul_le_mul_of_nonneg_left k hβ]
  linarith only [low]

theorem split_upper {f : Point → ℝ} {S : Set Point} {x : Point} {N : ℕ} {β : ℝ}
    (sm : Summable fun y : {y // y ∈ S ∧ y ≠ x} => f y.val) (G : Finset Point)
    (hG : ∀ y ∈ G, y ∈ S ∧ y ≠ x) (hβ : 0 ≤ β)
    (hf : ∀ y ∈ S, y ≠ x → y ∉ G → f y ≤ β * kern (dist x y))
    (count : ∀ F : Finset Point, (F : Set Point) ⊆ S →
      ∀ j, (F.filter (cubeOf · = j)).card ≤ N) :
    ∑' y : {y // y ∈ S ∧ y ≠ x}, f y.val ≤ ∑ y ∈ G, f y + β * (N * cubeMass) := by
  have h := split_lower (f := fun y => -f y) sm.neg G hG hβ
    (fun y hy hne hn => neg_le_neg (hf y hy hne hn)) count
  rw [tsum_neg,Finset.sum_neg_distrib] at h
  linarith only [h]

/-! ### The interactions -/

variable {A : Model} {r ρ : ℝ}

theorem gauss_power {s : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Real.exp (-s * (r^2-1)) ≤ r ^ (-(2*s)) := by
  rw [Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.mpr
  have h := Real.log_le_sub_one_of_pos (pow_pos hr 2)
  rw [Real.log_pow] at h
  push_cast at h
  nlinarith only [h,hs]

theorem upper_tail (ha : A.allowed) (hr : 1 ≤ r) : A.W r ≤ r ^ (-A.s) := by
  have hs : 0 < A.s := by linarith only [ha.2.1]
  have hr' := zero_lt_one.trans_le hr
  unfold Model.W
  cases h : A.gaussian
  · simp only [Bool.false_eq_true,ite_false]
    have hu := mul_nonneg (ha.2.2 h).1 (Real.rpow_nonneg hr'.le (-A.s))
    have := Real.rpow_le_rpow_of_exponent_le hr
      (show -(A.b*A.s) ≤ -A.s by nlinarith only [ha.1,hs])
    linarith only [hu,this]
  · simp only [ite_true]
    exact (gauss_power hs hr').trans
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hs]))

theorem lower_tail (ha : A.allowed) (hr : 0 < r) : -(A.b * r ^ (-A.s)) ≤ A.W r := by
  have hp := Real.rpow_nonneg hr.le (-A.s)
  unfold Model.W
  cases h : A.gaussian
  · simp only [Bool.false_eq_true,ite_false]
    linarith only [mul_le_mul_of_nonneg_right (Exceptional.upper ha h) hp,
      Real.rpow_nonneg hr.le (-(A.b*A.s))]
  · simp only [ite_true]
    linarith only [mul_nonneg (zero_lt_one.trans ha.1).le hp,Real.exp_pos (-A.s * (r^2-1))]

theorem kern_out (hr : 1 ≤ r) : kern r = r ^ (-8:ℝ) :=
  min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))

theorem kern_in (h₀ : 0 < r) (hr : r ≤ 1) : kern r = 1 :=
  min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h₀ hr (by norm_num))

/-- Beyond a radius larger than one the interaction is small compared with the kernel. -/
theorem far_kern (hρ : 1 ≤ ρ) (hs : 8 ≤ A.s) (hr : ρ ≤ r) :
    r ^ (-A.s) ≤ ρ ^ (8-A.s) * kern r := by
  have hr' := hρ.trans hr
  have hp := zero_lt_one.trans_le hr'
  rw [kern_out hr',show -A.s = (8-A.s) + -8 by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hρ) hr
    (by linarith only [hs])) (Real.rpow_nonneg hp.le _)

theorem lower_kern (ha : A.allowed) (hs : 8 ≤ A.s) (hr : 0 < r) :
    -(A.b * kern r) ≤ A.W r := by
  rcases le_total r 1 with h | h
  · rw [kern_in hr h]
    linarith only [Exceptional.floorBound ha hr]
  · have t := far_kern le_rfl hs h
    rw [Real.one_rpow,one_mul] at t
    linarith only [lower_tail ha hr,mul_le_mul_of_nonneg_left t (zero_lt_one.trans ha.1).le]

theorem upper_kern (ha : A.allowed) (hs : 8 ≤ A.s) (hr : 1 ≤ r) : A.W r ≤ kern r := by
  have t := far_kern le_rfl hs hr
  rw [Real.one_rpow,one_mul] at t
  exact (upper_tail ha hr).trans t

/-- The interaction is absolutely summable over the other sites of a periodic set. -/
theorem siteSum (ha : A.allowed) (X : Periodic) (x : Point) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => A.W (dist x y.val) := by
  have hs := ha.2.1
  cases h : A.gaussian
  · have t : 3 < A.b*A.s := by nlinarith only [ha.1,hs]
    refine ((Block.series X x t).sub ((Block.series X x (by linarith only [hs] : 3 < A.s)).mul_left
      A.u)).congr fun y => ?_
    simp [Model.W,h,power]
  · refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_)
      (Block.series X x (by linarith only [hs] : 3 < 2*A.s))
    · simp only [Model.W,h,ite_true]
      exact (Real.exp_pos _).le
    · simp only [Model.W,h,ite_true]
      exact gauss_power (by linarith only [hs]) (dist_pos.mpr y.property.2.symm)

end Crystal.Defect.Pruning
