-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Layers
public import Crystal.Proofs.PotentialBounds

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Exceptional
variable {A : Model} {c d B p₀ : ℝ} {X : Periodic} {C : Charts} {K : Cut}

theorem upper (ha : A.allowed) (h : A.gaussian = false) : A.u ≤ A.b := by
  have hs : 0 < A.s := by linarith only [ha.2.1]
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hi := Real.rpow_le_rpow_of_exponent_le hr.le
    (show -(A.b*A.s) ≤ -A.s by nlinarith only [ha.1,hs])
  apply (ha.2.2 h).2.trans
  apply (div_le_iff₀ (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (zero_lt_one.trans ha.1).le

theorem floorBound (ha : A.allowed) {r : ℝ} (hr : 0 < r) : 1-A.b ≤ A.W r := by
  unfold Model.W
  cases h : A.gaussian
  · simp only [Bool.false_eq_true,ite_false]
    exact (PairBounds.floorValue (s := A.s) ha.1 hr).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (upper ha h) (Real.rpow_pos_of_pos hr _).le) _)
  · exact (sub_nonpos.mpr ha.1.le).trans (Real.exp_pos _).le

theorem unit (ha : A.allowed) : A.W 1 ≤ 1 := by
  cases h : A.gaussian
  · simp [Model.W,h,(ha.2.2 h).1]
  · simp [Model.W,h]

theorem contacts (hv : K.valid C X) (A : Model) {x : Point} (hx : x ∈ K.Z.reps)
    (D : ℝ) (lo : ∀ r : ℝ, 0 < r → D ≤ A.W r) :
    (K.nbr x).card * D ≤ ∑ y ∈ K.nbr x, A.W (dist x y) := by
  have contact := hv.2.2.2.2.2.2.2.2.1 x (Copies.rep hx)
  simpa using Finset.sum_le_sum (s := K.nbr x)
    (fun y hy => lo _ (dist_pos.mpr ((contact y).mp hy).2.1))

def remainder (K : Cut) (A : Model) (c : ℝ) :=
  ∀ x ∈ K.exceptional,
    (∑ y ∈ K.nbr x, A.W (dist x y)) / 2 - c ≤ pointedEnergy A.W K.Z.sites x

theorem largePressure (ha : A.allowed) (sc : Scales c d B p₀)
    (small : 3*A.W (Real.sqrt 2) ≤ c) (threshold : 6*A.b + 2*c ≤ d*p₀/2)
    (hv : K.valid C X) (tail : remainder K A c) (hp : p₀ < A.P) :
    K.bad * (A.ref - d*A.P/2) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad := by
  have hd : 0 ≤ d := by linarith only [sc.cpos,sc.reserve]
  have big := mul_le_mul_of_nonneg_left hp.le hd
  have term (x : Point) (hx : x ∈ K.exceptional) :
      A.ref - d*A.P/2 - A.P*vCell ≤ pointedEnergy A.W K.Z.sites x := by
    have hx' := (Finset.mem_filter.mp hx).1
    have deg : ((K.nbr x).card : ℝ) ≤ 12 := by
      exact_mod_cast hv.2.2.2.2.2.2.2.2.2.1 x (Copies.rep hx')
    have h := contacts hv A hx' (1-A.b) (fun r hr => floorBound ha hr)
    unfold Model.ref
    linarith only [tail x hx,h,mul_le_mul_of_nonpos_right deg (sub_nonpos.mpr ha.1.le),
      small,unit ha,big,threshold]
  have total := Finset.sum_le_sum term
  rw [Finset.sum_const,nsmul_eq_mul] at total
  unfold Cut.bad Cut.exceptionalEnergy
  linarith only [total]

def gain (C : Charts) (c p₀ : ℝ) := 16 * c * (1+p₀) * C.count

theorem deficient_subset (hv : K.valid C X) : K.deficient ⊆ K.exceptional := by
  intro x hx
  obtain ⟨hx,hdeg⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx,fun hg => ?_⟩
  exact hdeg.ne (hv.2.2.2.2.2.2.2.2.2.2.1 x hg).1

theorem deficit (hv : K.valid C X) (sc : Scales c d B p₀) (ha : A.allowed)
    (power : A.gaussian = false) (near : A.b - A.u ≤ c/6)
    (weak : gain C c p₀ + c/6 ≤ A.b - 1)
    (tail : remainder K A c) (x : Point) (hx : x ∈ K.exceptional) :
    6*A.W 1 - 2*c + (if x ∈ K.deficient then gain C c p₀ else 0) / 2 ≤
      pointedEnergy A.W K.Z.sites x := by
  have one : A.W 1 = 1 - A.u := by simp [Model.W,power]
  have hx' := (Finset.mem_filter.mp hx).1
  have cost := contacts hv A hx' (1-A.b) (fun _ hr => floorBound ha hr)
  have deg := hv.2.2.2.2.2.2.2.2.2.1 x (Copies.rep hx')
  have neg := sub_nonpos.mpr ha.1.le
  split
  next h =>
    have cut : ((K.nbr x).card : ℝ) ≤ 11 := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_filter.mp h).2
    linarith only [cost,tail x hx,one,near,weak,sc.cpos,mul_le_mul_of_nonpos_right cut neg]
  next =>
    have max : ((K.nbr x).card : ℝ) ≤ 12 := by exact_mod_cast deg
    linarith only [cost,tail x hx,one,near,mul_le_mul_of_nonpos_right max neg]

theorem lowPressure (hv : K.valid C X) (sc : Scales c d B p₀) (ha : A.allowed)
    (power : A.gaussian = false) (near : A.b - A.u ≤ c/6)
    (weak : gain C c p₀ + c/6 ≤ A.b - 1) (small : 3*A.W (Real.sqrt 2) ≤ c)
    (tail : remainder K A c) (hp : A.P ≤ p₀) :
    K.bad * (A.ref + 4*c*(1+A.P)) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad := by
  have total := Finset.sum_le_sum (deficit hv sc ha power near weak tail)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (deficient_subset hv),
    Finset.sum_const,nsmul_eq_mul] at total
  have mult : 0 ≤ 16*c*(1+p₀) := by
    have hc := sc.cpos
    have hf : 0 ≤ p₀ := zero_le_one.trans sc.transition
    positivity
  have paid := mul_le_mul_of_nonneg_left hv.2.2.2.2.2.2.2.2.2.2.2 mult
  have low := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp sc.cpos.le) K.bad_nonneg
  have rest := mul_nonneg (mul_nonneg sc.cpos.le
    (zero_le_one.trans sc.transition)) K.bad_nonneg
  have bound := mul_le_mul_of_nonneg_right small K.bad_nonneg
  have pos := mul_nonneg sc.cpos.le K.bad_nonneg
  unfold gain at total
  change K.bad * _ + (K.deficient.card : ℝ) * _ / 2 ≤ K.exceptionalEnergy A at total
  unfold Model.ref
  linarith only [total,paid,low,rest,bound,pos]

end Exceptional

end Crystal
