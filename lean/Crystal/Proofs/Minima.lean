-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.FreeBounds
public import Crystal.Proofs.RieszAttain
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace FreeBounds

variable {b s : ℝ}

theorem closedCube (L : ℝ) : IsCompact (cube L) := by
  let A : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Icc 0 L
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_Icc
  have he : cube L = (fun x : Fin 3 → ℝ => WithLp.toLp 2 x) '' A := by
    ext x
    constructor
    · exact fun hx => ⟨x.ofLp, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact fun i => hy i (Set.mem_univ _)
  rw [he]
  exact hA.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

theorem largeCube {L : ℝ} (hL : 0 < L) : (cube L).Infinite := by
  intro hf
  apply Set.Icc_infinite hL
  apply (hf.image (fun x : Point => x 0)).subset
  intro y hy
  exact ⟨WithLp.toLp 2 fun _ => y, fun _ => hy, rfl⟩

theorem cubeMinimum (hb : 1 < b) (hs : 0 < s) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ U : Finset Point, inBox n L U ∧
      ∀ S : Finset Point, inBox n L S → finiteEnergy (lj b s) U ≤ finiteEnergy (lj b s) S := by
  obtain ⟨T, ht, hc⟩ := (largeCube hL).exists_subset_card_eq n
  obtain ⟨δ, hd, hsp⟩ := separate hb hs n (finiteEnergy (lj b s) T)
  have hT := hsp T hc le_rfl
  obtain ⟨U, hu, ha, hmin⟩ :=
    CompactPairs.minimum (CompactPairs.continuousLJ b s) (closedCube L) hd
      (n := n) ⟨T, hc, ht, hT⟩
  refine ⟨U, ⟨hu, ha⟩, ?_⟩
  intro S hS
  have hcmp : ∀ V, inBox n L V → CompactPairs.spaced V δ →
      finiteEnergy (lj b s) U ≤ finiteEnergy (lj b s) V :=
    fun V hv hv' => div_le_div_of_nonneg_right (hmin V hv.1 hv.2 hv') (by norm_num)
  rcases le_total (finiteEnergy (lj b s) S) (finiteEnergy (lj b s) T) with h | h
  · exact hcmp S hS (hsp S hS.1 h)
  · exact (hcmp T ⟨hc, ht⟩ hT).trans h

/-- Existence for the physical potential, at every population. Coordinate
compression is a direct alternative to the strict subadditivity argument. -/
theorem freeMinimum (hb : 1 < b) (hs : 0 < s) (n : ℕ) :
    freeMin (lj b s) n ∈ freeValues (lj b s) n := by
  obtain ⟨U, hu, hmin⟩ := cubeMinimum hb hs n
    (show 0 < (n : ℝ) + 1 by positivity)
  have hleast : IsLeast (freeValues (lj b s) n) (finiteEnergy (lj b s) U) := by
    refine ⟨⟨U, hu.1, rfl⟩, ?_⟩
    rintro _ ⟨S, hc, rfl⟩
    have hbox : inBox n (n+1) (S.image (Compression.squeeze S)) := by
      refine ⟨(Finset.card_image_iff.mpr (Compression.inj S)).trans hc, ?_⟩
      intro y hy i
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      have hi := Compression.range S x i
      exact ⟨hi.1, hi.2.trans (by rw [hc]; linarith)⟩
    apply (hmin _ hbox).trans
    have h := mono (S := S) (f := kernel (lj b s))
      (g := fun x y => kernel (lj b s) (Compression.squeeze S x) (Compression.squeeze S y))
      (noIncrease hb hs S)
    rw [mapped _ _ (Compression.inj S), twice] at h
    exact le_of_mul_le_mul_left h (by norm_num)
  unfold freeMin
  rw [hleast.csInf_eq]
  exact hleast.1

theorem boxLeast (hb : 1 < b) (hs : 0 < s) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ e, IsLeast (boxValues (lj b s) n L) e := by
  obtain ⟨U, hu, hmin⟩ := cubeMinimum hb hs n hL
  refine ⟨_, ⟨U, hu, rfl⟩, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  exact div_le_div_of_nonneg_right (hmin T ht) (Nat.cast_nonneg n)

theorem powerBoxLeast {k : ℝ} (hk : 0 < k) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ e, IsLeast (boxValues (power k) n L) e := by
  obtain ⟨U, hu, ha, hmin⟩ := CompactPairs.powerMinimum (closedCube L) (largeCube hL) hk n
  refine ⟨_, ⟨U, ⟨hu, ha⟩, rfl⟩, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hmin T ht.1 ht.2) (by norm_num)) (Nat.cast_nonneg n)

end FreeBounds
end Crystal
