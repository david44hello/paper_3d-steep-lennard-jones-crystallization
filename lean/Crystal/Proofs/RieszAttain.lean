-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

open MeasureTheory

namespace CompactPairs

variable {E : Type} [MetricSpace E]

/-- A sublevel of the ordered energy inherits a common separation because
one small-distance term would exceed the entire available energy. -/
theorem powerSpacing {k : ℝ} (hk : 0 < k) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset E, pairSum (power k) S ≤ B → spaced S δ := by
  have blow := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hk)
  have positive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hd, hB⟩ := (positive.and
    (blow.eventually (eventually_ge_atTop B))).exists
  refine ⟨δ, hd, ?_⟩
  intro S hs x hx y hy hxy
  have pos (u v : E) : 0 ≤ power k (dist u v) := Real.rpow_nonneg dist_nonneg _
  have bound : power k (dist x y) ≤ pairSum (power k) S := by
    apply le_trans (Finset.single_le_sum (f := fun z => power k (dist x z))
      (fun z _ => pos x z) (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩ : y ∈ S.erase x))
    exact Finset.single_le_sum (f := fun u => ∑ z ∈ S.erase u, power k (dist u z))
      (fun u _ => Finset.sum_nonneg fun z _ => pos u z) hx
  by_contra! hlt
  exact (Real.rpow_lt_rpow_of_neg (dist_pos.mpr hxy) hlt (neg_lt_zero.mpr hk)).not_ge
    ((bound.trans hs).trans hB)

theorem powerMinimum {A : Set E} (hc : IsCompact A) (hi : A.Infinite)
    {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ∃ S : Finset E, S.card = n ∧ (S : Set E) ⊆ A ∧
      ∀ U : Finset E, U.card = n → (U : Set E) ⊆ A →
        pairSum (power k) S ≤ pairSum (power k) U := by
  obtain ⟨T, ht, hnt⟩ := hi.exists_subset_card_eq n
  obtain ⟨δ, hd, hsp⟩ := powerSpacing (E := E) hk (pairSum (power k) T)
  have hT := hsp T le_rfl
  obtain ⟨S, hs, ha, hmin⟩ :=
    minimum (continuousPower k) hc hd (n := n) ⟨T, hnt, ht, hT⟩
  refine ⟨S, hs, ha, ?_⟩
  intro U hu hU
  rcases le_total (pairSum (power k) U) (pairSum (power k) T) with h | h
  · exact hmin U hu hU (hsp U h)
  · exact (hmin _ hnt ht hT).trans h

end CompactPairs

/-- For every population, the infimum in the rectifiable-set formula is
attained. Only compactness and positive measure are needed here. -/
theorem riesz_attained {d : ℕ} {A : Set (Ambient d)} (ha : admissible3 A)
    {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ∃ S : Finset (Ambient d), S.card = n ∧ (S : Set (Ambient d)) ⊆ A ∧
      pairSum (power k) S = rieszMin A k n := by
  have hi : A.Infinite := by
    intro hf
    let _ : NullSingletonClass (μH[3] : Measure (Ambient d)) :=
      Measure.nullSingletonClass_hausdorff _ (by norm_num)
    have hm := ha.2.1
    simp [measure3, hf.measure_zero (μH[3])] at hm
  obtain ⟨S, hs, hA, hmin⟩ := CompactPairs.powerMinimum ha.1 hi hk n
  refine ⟨S, hs, hA, ?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨S, hs, hA, rfl⟩, ?_⟩
  rintro _ ⟨T, ht, htA, rfl⟩
  exact hmin T ht htA

end Crystal
