-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

open MeasureTheory

namespace Compression

/-- Along each coordinate retain the union of the unit intervals starting
at the sites. Removing the intervening gaps preserves all short distances. -/
def cover (S : Finset Point) (i : Fin 3) : Set ℝ :=
  ⋃ x ∈ S, Set.Icc (x i) (x i + 1)

def piece (S : Finset Point) (i : Fin 3) (t : ℝ) := cover S i ∩ Set.Iic t

def squeeze (S : Finset Point) (x : Point) : Point :=
  WithLp.toLp 2 fun i => volume.real (piece S i (x i))

theorem compactCover (S : Finset Point) (i : Fin 3) : IsCompact (cover S i) :=
  S.isCompact_biUnion fun _ _ => isCompact_Icc

theorem compactPiece (S : Finset Point) (i : Fin 3) (t : ℝ) :
    IsCompact (piece S i t) := (compactCover S i).inter_right isClosed_Iic

theorem range (S : Finset Point) (x : Point) (i : Fin 3) :
    squeeze S x i ∈ Set.Icc (0 : ℝ) S.card := by
  refine ⟨measureReal_nonneg, ?_⟩
  apply (measureReal_mono (μ := volume) (show piece S i (x i) ⊆ cover S i from
    Set.inter_subset_left) (compactCover S i).measure_lt_top.ne).trans
  apply (measureReal_biUnion_finset_le (μ := volume) S
    (fun y => Set.Icc (y i) (y i + 1))).trans
  simp [Real.volume_real_Icc]

theorem coordinate {S : Finset Point} {x y : Point} (hx : x ∈ S) {i : Fin 3}
    (h : x i ≤ y i) :
    min (y i - x i) 1 ≤ squeeze S y i - squeeze S x i ∧
      squeeze S y i - squeeze S x i ≤ y i - x i := by
  let A := piece S i (x i)
  let B := piece S i (y i)
  have hab : A ⊆ B := fun _ hz => ⟨hz.1, le_trans hz.2 h⟩
  have hm := (compactPiece S i (x i)).measurableSet
  have hb : volume B ≠ ⊤ := (compactPiece S i (y i)).measure_lt_top.ne
  change min (y i - x i) 1 ≤ volume.real B - volume.real A ∧
    volume.real B - volume.real A ≤ y i - x i
  rw [← measureReal_sdiff hab hm hb]
  have left : Set.Ioc (x i) (min (y i) (x i + 1)) ⊆ B \ A := by
    intro t ht
    have ht' := le_min_iff.mp ht.2
    refine ⟨⟨?_, ht'.1⟩, fun he => ht.1.not_ge he.2⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, ht.1.le, ht'.2⟩
  have right : B \ A ⊆ Set.Ioc (x i) (y i) := by
    intro t ht
    exact ⟨lt_of_not_ge fun htx => ht.2 ⟨ht.1.1, htx⟩, ht.1.2⟩
  have lo := measureReal_mono (μ := volume) left (measure_ne_top_of_subset Set.sdiff_subset hb)
  have hi := measureReal_mono (μ := volume) right (measure_Ioc_lt_top.ne)
  rw [Real.volume_real_Ioc_of_le (le_min h (by linarith)), ← min_sub_sub_right,
      add_sub_cancel_left] at lo
  rw [Real.volume_real_Ioc_of_le h] at hi
  exact ⟨lo, hi⟩

theorem coordinateDist {S : Finset Point} {x y : Point} (hx : x ∈ S) (hy : y ∈ S)
    (i : Fin 3) :
    min (dist (x i) (y i)) 1 ≤ dist (squeeze S x i) (squeeze S y i) ∧
      dist (squeeze S x i) (squeeze S y i) ≤ dist (x i) (y i) := by
  wlog h : x i ≤ y i generalizing x y
  · rw [dist_comm (x i), dist_comm (squeeze S x i)]
    exact this hy hx (le_of_not_ge h)
  have q := coordinate hx h
  have he := le_trans (le_min (sub_nonneg.mpr h) zero_le_one) q.1
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (squeeze S x i),
    abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg he]
  exact q

/-- Distances can only decrease, but a shortened pair still has distance
at least one. The whole image has a population-dependent diameter. -/
theorem distances {S : Finset Point} {x y : Point} (hx : x ∈ S) (hy : y ∈ S) :
    dist (squeeze S x) (squeeze S y) ≤ dist x y ∧
    (dist (squeeze S x) (squeeze S y) = dist x y ∨ 1 ≤ dist (squeeze S x) (squeeze S y)) := by
  constructor
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (coordinateDist hx hy i).2 _)
  by_cases h : 1 ≤ dist (squeeze S x) (squeeze S y)
  · exact .inr h
  left
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hl, hr⟩ := coordinateDist hx hy i
  have hlt := lt_of_le_of_lt (PiLp.dist_apply_le (squeeze S x) (squeeze S y) i) (lt_of_not_ge h)
  have hxy : dist (x i) (y i) ≤ 1 := by
    by_contra! h'
    rw [min_eq_right h'.le] at hl
    exact hlt.not_ge hl
  rw [min_eq_left hxy] at hl
  rw [le_antisymm hr hl]

theorem inj (S : Finset Point) : Set.InjOn (squeeze S) (↑S : Set Point) := by
  intro x hx y hy he
  have h := (distances hx hy).2
  rw [he, dist_self] at h
  exact dist_eq_zero.mp (h.resolve_right (by norm_num)).symm

theorem diameter (S : Finset Point) (x y : Point) :
    dist (squeeze S x) (squeeze S y) ≤ 3 * S.card := by
  have bound (i : Fin 3) : dist (squeeze S x i) (squeeze S y i) ≤ S.card := by
    have hx := range S x i
    have hy := range S y i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ dist_nonneg (bound i) 2)
  rw [← EuclideanSpace.dist_sq_eq] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 3 * (S.card : ℝ))).mp
  apply hh.trans
  norm_num
  nlinarith [sq_nonneg (S.card : ℝ)]

end Compression
end Crystal
