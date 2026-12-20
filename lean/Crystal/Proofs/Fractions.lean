-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Rectangles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Slab
open Tiling

variable {b s w q t : ℝ} {L : ℕ → ℝ} {m : ℕ → ℕ}

def widths (q l : ℝ) : Axis := ![q*l-1,l,l]
def rightOrigin (q l : ℝ) : Axis := ![q*l+1,0,0]

theorem inCube {l : ℝ} (hl : 0 < l) (hq : 0 < q) (hq' : q < 1)
    {S T : Finset Point} (hs : (S : Set Point) ⊆ rect 0 (widths q l))
    (ht : (T : Set Point) ⊆ rect (rightOrigin q l) (widths (1-q) l)) :
    ((↑(S ∪ T : Finset Point) : Set Point) ⊆ cube l) ∧ apart S T := by
  constructor
  · intro z hz i
    rcases Finset.mem_union.mp hz with ha | ha
    · have h := hs ha i
      fin_cases i
      · change 0 ≤ z 0 ∧ z 0 ≤ 0 + (q*l-1) at h
        change 0 ≤ z 0 ∧ z 0 ≤ l
        exact ⟨h.1,by linarith [h.2,mul_lt_of_lt_one_left hl hq']⟩
      · simpa [widths] using h
      · simpa [widths] using h
    · have h := ht ha i
      fin_cases i
      · change q*l+1 ≤ z 0 ∧ z 0 ≤ q*l+1+((1-q)*l-1) at h
        change 0 ≤ z 0 ∧ z 0 ≤ l
        constructor <;> linarith [h.1,h.2,mul_pos hq hl]
      · simpa [rightOrigin,widths] using h
      · simpa [rightOrigin,widths] using h
  · intro x hx y hy
    have ha : x 0 ≤ 0+(q*l-1) := (hs hx 0).2
    have hb : q*l+1 ≤ y 0 := (ht hy 0).1
    apply le_trans _ (PiLp.dist_apply_le x y 0)
    rw [Real.dist_eq]
    exact (show 1 ≤ -(x 0-y 0) by linarith).trans (neg_le_abs _)

theorem interior (hw : 0 < w) (hl : sizes w L) (q R : ℝ) :
    Tendsto (fun n => (∏ i, innerWidth (widths q (L n)) R i) / n)
      atTop (𝓝 (q*w)) := by
  have hg := Padded.grows hw hl
  have h := ((((hg.const_div_atTop (1+2*R)).const_sub q).mul
    (((hg.const_div_atTop (2*R)).const_sub 1).pow 2)).mul hl.2)
  simp only [sub_zero,one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [hl.1,eventually_gt_atTop 0] with n hn hp
  have hp' : (0:ℝ) < n := Nat.cast_pos.mpr hp
  rw [Fin.prod_univ_three]
  change (q - (1 + 2*R) / L n) * (1 - 2*R / L n)^2 * (L n ^ 3 / n) =
    (q*L n-1-2*R) * (L n-2*R) * (L n-2*R) / n
  field_simp
  ring

theorem innerPositive (hw : 0 < w) (hl : sizes w L) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ i, 0 ≤ innerWidth (widths q (L n)) R i := by
  have hg := Padded.grows hw hl
  filter_upwards [hg.eventually (eventually_ge_atTop ((1+2*R)/q)),
    hg.eventually (eventually_ge_atTop (2*R))] with n h₁ h₂
  intro i
  have hq' := (div_le_iff₀ hq).mp h₁
  fin_cases i
  · change 0 ≤ q*L n-1-2*R
    linarith only [hq']
  · exact sub_nonneg.mpr h₂
  · exact sub_nonneg.mpr h₂

def fee (P : Pattern) (W : Potential) :=
  (|P.energy W| + 2 * |bulk W 0|) * P.patch.card

/-- A fixed pattern that is strictly denser than required fills all
sufficiently large slabs, with only a bounded trimming charge. -/
theorem oneSlab (P : Pattern) (a : ℕ → Axis) (hb : 1 < b) (hs : 0 < s)
    (lo : Surface.lowerInput (lj b s)) (hw : 0 < w) (hl : sizes w L) (hq : 0 < q)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    (slack : t * P.volume < q*w) :
    ∀ᶠ n in atTop, ∃ S : Finset Point, (S : Set Point) ⊆ rect (a n) (widths q (L n)) ∧
      S.card = m n ∧ finiteEnergy (lj b s) S ≤ m n * P.energy (lj b s) + fee P (lj b s) := by
  obtain ⟨R,_,margin⟩ := P.sizeBound
  have room := (hm.mul_const P.volume).eventually_lt (interior hw hl q R) slack
  filter_upwards [room,innerPositive hw hl hq R,eventually_gt_atTop 0] with n hn hi hp
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hp
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hnp] at hn
  obtain ⟨D,hD,hd,hsub⟩ := fit P margin (n := m n) (a n) (widths q (L n)) hi hn.le
  obtain ⟨S,hs',hcard,hcost⟩ := P.place hb hs lo hD _ hd
  exact ⟨S,(Finset.coe_subset.mpr hs').trans hsub,hcard,hcost⟩

theorem populations (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ f g : ℕ → ℕ, (∀ n, f n + g n = n) ∧
      Tendsto (fun n => (f n : ℝ)/n) atTop (𝓝 t) ∧
      Tendsto (fun n => (g n : ℝ)/n) atTop (𝓝 (1-t)) := by
  let f (n : ℕ) := ⌊t*n⌋₊
  have le (n : ℕ) : f n ≤ n :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg n) ht')).trans_eq
      (Nat.floor_natCast n)
  have hsmall : Tendsto (fun n : ℕ => t - 1/(n:ℝ)) atTop (𝓝 t) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_sub t
  have h : Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
      exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n)))
  refine ⟨f,fun n => n-f n,fun n => Nat.add_sub_of_le (le n),h,?_⟩
  apply (h.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_sub (le n),sub_div,div_self (Nat.cast_pos.mpr hn).ne']

end Slab
end Crystal
