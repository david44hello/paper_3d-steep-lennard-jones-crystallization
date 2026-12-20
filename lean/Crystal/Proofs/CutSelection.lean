-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Reduction
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Adaptive

/-- A fixed upper index suffices independently of the mass and period. -/
theorem horizon {H ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ H * ((N:ℝ)+1)^3 < (1+ε)^N := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (lt_add_of_pos_right 1 he)
  have hlim := ht.const_mul (8*H)
  rw [mul_zero] at hlim
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_lt_const zero_lt_one)).exists
  refine ⟨n,hn,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  rcases le_or_gt 0 H with hp | hp
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have eq : H * (2*n:ℝ)^3 = 8*H*(n:ℝ)^3 := by ring
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hn'] : (n:ℝ)+1 ≤ 2*n) 3) hp).trans_lt (eq.trans_lt h)
  · exact (mul_neg_of_neg_of_pos hp (by positivity)).trans (by positivity)

/-- W(n) records the mass through layer 2n+1. Middle layers are the
candidate cuts. A rapid increase across every collar would contradict
the cubic upper bound, including when the initial mass is zero. -/
theorem select {H ε mass : ℝ} {N : ℕ} (he : 0 < ε)
    (hn : 0 < N) (enough : H * ((N:ℝ)+1)^3 < (1+ε)^N)
    (W : ℕ → ℝ) (hm : 0 ≤ mass) (start : mass ≤ W 0)
    (finish : W N ≤ H*((N:ℝ)+1)^3*mass) :
    ∃ n < N, W (n+1) - W n ≤ ε * W n := by
  by_contra! fast
  have grow (n : ℕ) (h : n ≤ N) : (1+ε)^n * mass ≤ W n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hn' := Nat.lt_of_succ_le h
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hn'.le) (by positivity)).trans
        (by linarith only [fast _ hn'])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have last := mul_le_mul_of_nonneg_left (grow n (Nat.le_succ n))
    (show 0 ≤ 1+ε by positivity)
  have contra := mul_le_mul_of_nonneg_right enough.le hm
  rw [pow_succ' (1+ε) n,mul_assoc (1+ε)] at contra
  linarith only [contra,finish,last,fast n (Nat.lt_succ_self _)]

variable {C : Charts} {c d B loss D : ℝ} {A : Model} {X : Periodic}

/-- Estimates before the choice of the collar. The mass is the excess
of the local packing score, including the added sites. The two errors
are the transfers across the collar and the scaling error. -/
structure Collar (C : Charts) (c d B loss D err : ℝ) (A : Model)
    (X : Periodic) (K : Cut) (mass : ℝ) : Prop where
  geometry : K.valid C X
  pruning : K.m * (A.ref + 3*c*(1+A.P)) ≤ K.Y.total A.W - K.Z.total A.W
  tail : Exceptional.remainder K A c
  patch : ∃ g, Layers.profile K g ∧
    (1+A.P)*K.Q C A - loss*K.M - A.P*B*K.boundary C - c/2*K.bad ≤ Reduction.residual A K g D
  surplus : K.regularVolume + vCell*K.bad + mass - err ≤ K.Y.cellVolume
  boundary : K.boundary C ≤ err
  count : d*K.bad ≤ mass/2

theorem localCut {H G ε ξ base : ℝ} {N : ℕ} (hB : 0 < B) (hG : 0 ≤ G) (he : 0 < ε)
    (small : (1+B)*(G*ε + ξ) ≤ 1/2)
    (hn : 0 < N) (enough : H*((N:ℝ)+1)^3 < (1+ε)^N)
    (W V : ℕ → ℝ) (hm : 0 ≤ base) (start : base ≤ W 0)
    (finish : W N ≤ H*((N:ℝ)+1)^3*base)
    (layers : ∀ n < N, 0 ≤ W n ∧ W n ≤ V n ∧
      ∃ K, Collar C c d B loss D (G*(W (n+1)-W n) + ξ*V n) A X K (V n)) :
    ∃ K, Reduction.Local C c d B loss D A K X := by
  obtain ⟨n,hlt,good⟩ := select he hn enough W hm start finish
  obtain ⟨nn,le,K,t⟩ := layers n hlt
  refine ⟨K,t.geometry,t.pruning,?_,t.tail,t.patch⟩
  have gap := mul_le_mul_of_nonneg_left
    (good.trans (mul_le_mul_of_nonneg_left le he.le)) hG
  have pay := mul_le_mul_of_nonneg_right small (nn.trans le)
  have charge := mul_le_mul_of_nonneg_left t.boundary hB.le
  linarith only [pay,charge,gap,t.surplus,t.count,mul_le_mul_of_nonneg_left gap hB.le]

end Adaptive

end Crystal
