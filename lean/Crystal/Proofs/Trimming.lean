-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.LostPairs
public import Crystal.Proofs.SurfaceLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Surface

variable {b s : ℝ} {W : Potential} {S : Finset Point} {n : ℕ}

theorem baseline (h : lowerInput W) (hs : S.Nonempty) :
    S.card * bulk W 0 ≤ finiteEnergy W S := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨r,hr,keep,bad,_,_,_,hp⟩ := h S.card (Finset.card_pos.mpr hs)
    (finiteEnergy W S) ⟨S,rfl,rfl⟩
  have hn : 0 ≤ c * (∑ i, (((S.card-keep i : ℕ) : ℝ) + bad i)) :=
    mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => by positivity)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn.trans hp) (Nat.cast_pos.mpr hr))

def row (W : Potential) (S : Finset Point) (x : Point) := ∑ y ∈ S, W (dist x y)

theorem rows (h : W 0 = 0) (S : Finset Point) :
    (∑ x ∈ S, row W S x) = 2 * finiteEnergy W S := by
  rw [← FreeBounds.twice]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [FreeBounds.kernel, Finset.sum_erase_eq_sub hx, h, row]

theorem delete (h : W 0 = 0) {x : Point} (hx : x ∈ S) :
    finiteEnergy W (S.erase x) = finiteEnergy W S - row W S x := by
  have rx (y : Point) : row W (S.erase x) y = row W S y - W (dist x y) := by
    rw [row,Finset.sum_erase_eq_sub hx,row,dist_comm]
  have e := rows h (S.erase x)
  simp_rw [rx] at e
  rw [Finset.sum_sub_distrib,Finset.sum_erase_eq_sub hx,rows h,
    Finset.sum_erase_eq_sub hx,dist_self,h,sub_zero] at e
  unfold row at *
  linarith only [e]

/-- The sum of the removal costs is minus twice the energy. Trimming a
site chosen by averaging therefore costs at most a fixed constant. -/
theorem trim (h : W 0 = 0) (lo : lowerInput W) (m : ℕ)
    (hc : S.card = n+m) :
    ∃ e ∈ freeValues W n, e ≤ finiteEnergy W S + 2 * |bulk W 0| * m := by
  induction m generalizing S with
  | zero =>
    exact ⟨_,⟨S,hc,rfl⟩,by simp⟩
  | succ m ih =>
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    have av : ∑ _x ∈ S, (2 * bulk W 0) ≤ ∑ x ∈ S, row W S x := by
      rw [rows h, Finset.sum_const,nsmul_eq_mul]
      linarith only [baseline lo hs]
    obtain ⟨x,hx,hcost⟩ := Finset.exists_le_of_sum_le hs av
    obtain ⟨e,he,hu⟩ := ih (S := S.erase x) (by rw [Finset.card_erase_of_mem hx,hc]; omega)
    refine ⟨e,he,?_⟩
    rw [delete h hx] at hu
    rw [Nat.cast_succ]
    linarith only [hu, hcost, neg_le_abs (bulk W 0)]

/-- Choose the least block with sufficient population and estimate the
rounding loss using the preceding block. -/
theorem chooseSide (N : ℕ) (hN : 0 < N) (hn : 0 < n) :
    ∃ k m : ℕ, N*k^3 = n+m ∧ (k : ℝ)^2 ≤ 4 * areaScale n ∧
      (m : ℝ) ≤ 12 * N * areaScale n := by
  have hex : ∃ k : ℕ, n ≤ N*k^3 := by
    refine ⟨n, le_trans ?_ (Nat.le_mul_of_pos_left _ hN)⟩
    exact Nat.le_self_pow (by decide) _
  let k := Nat.find hex
  have hle : n ≤ N*k^3 := Nat.find_spec hex
  have hk : 0 < k := Nat.pos_of_ne_zero fun he => by simp [he,hn.ne'] at hle
  have hlt : N*(k-1)^3 < n := lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hk (by decide)))
  let l := k-1
  have kl : k = l+1 := (Nat.sub_add_cancel hk).symm
  have cube : l^3 < n := (Nat.le_mul_of_pos_left _ hN).trans_lt hlt
  have hh : (l : ℝ)^2 ≤ areaScale n := by
    have lr : (l : ℝ)^3 ≤ (n : ℝ) := by exact_mod_cast cube.le
    have he := Real.rpow_le_rpow (by positivity) lr (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [← Real.rpow_natCast_mul (by positivity),show (↑(3 : ℕ) * (2/3:ℝ)) = ↑(2:ℕ)
      by norm_num,Real.rpow_natCast] at he
    exact he
  have hs : (k : ℝ)^2 ≤ 4 * areaScale n := by
    rcases Nat.eq_zero_or_pos l with h | h
    · have hn' : 1 ≤ areaScale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      rw [kl,h]
      norm_num
      linarith
    · have h1 : (1:ℝ) ≤ l := by exact_mod_cast h
      rw [kl,Nat.cast_add,Nat.cast_one]
      nlinarith
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨k,m,hm,hs,?_⟩
  have hprev : (N:ℝ) * (l:ℝ)^3 ≤ n := by exact_mod_cast hlt.le
  have hpop : (N:ℝ) * (k:ℝ)^3 = n + (m:ℝ) := by exact_mod_cast hm
  have inc : (k:ℝ)^3 - (l:ℝ)^3 ≤ 3 * (k:ℝ)^2 := by
    rw [kl,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) l]
  linarith only [hprev,hpop,mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)]

end Surface
end Crystal
