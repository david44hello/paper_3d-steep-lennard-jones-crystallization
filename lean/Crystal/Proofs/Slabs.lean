-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Fractions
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

variable {b s t w : ℝ} {L : ℕ → ℝ} {X Y : Periodic}

theorem chooseFraction {P Q : Pattern} (hp : P.volume < X.volume)
    (hq : Q.volume < Y.volume) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : 0 < w) (fit : t * X.volume + (1-t) * Y.volume ≤ w) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ t * P.volume < q*w ∧ (1-t) * Q.volume < (1-q)*w := by
  have gap : t * P.volume + (1-t)*Q.volume < w := by
    apply lt_of_lt_of_le _ fit
    rcases ht.eq_or_lt with e | h
    · rw [← e]
      simpa using hq
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h)
        (mul_le_mul_of_nonneg_left hq.le (sub_nonneg.mpr ht'))
  have pv : 0 < P.volume := div_pos (Tiling.cell_pos P.cell) (Nat.cast_pos.mpr P.positive)
  have qv : 0 < Q.volume := div_pos (Tiling.cell_pos Q.cell) (Nat.cast_pos.mpr Q.positive)
  have h₁ := mul_nonneg ht pv.le
  have h₂ := mul_nonneg (sub_nonneg.mpr ht') qv.le
  let q := ((w + t*P.volume - (1-t)*Q.volume)/2) / w
  have eq : q*w = (w + t*P.volume - (1-t)*Q.volume)/2 := div_mul_cancel₀ _ hw.ne'
  refine ⟨q,?_,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  · apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  · linarith
  · linarith

theorem combine (P Q : Pattern) (hb : 1 < b) (hs : 0 < s)
    (lo : Surface.lowerInput (lj b s)) (hw : 0 < w) (hl : sizes w L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {q : ℝ} (h₁ : 0 < q) (h₂ : q < 1)
    (hp : t * P.volume < q*w) (hq : (1-t) * Q.volume < (1-q)*w)
    {u : ℝ} (hu : t * P.energy (lj b s) + (1-t)*Q.energy (lj b s) < u) :
    ∀ᶠ n in atTop, boxMin (lj b s) L n < u := by
  obtain ⟨f,g,hfg,hf,hg⟩ := populations ht ht'
  have first := oneSlab P (fun _ => 0) hb hs lo hw hl h₁ hf hp
  have second := oneSlab Q (fun n => rightOrigin q (L n)) hb hs lo hw hl
    (sub_pos.mpr h₂) hg hq
  let W := lj b s
  have decay := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (fee P W + fee Q W)
  have conv := ((hf.mul_const (P.energy W)).add (hg.mul_const (Q.energy W))).add decay
  rw [add_zero] at conv
  filter_upwards [hl.1,first,second,conv.eventually_lt_const hu,eventually_gt_atTop 0]
    with n hn hp' hq' limit hpos
  have positive : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  obtain ⟨S,hS,cs,es⟩ := hp'
  obtain ⟨T,hT,ct,et⟩ := hq'
  obtain ⟨sub,hsep⟩ := inCube hn h₁ h₂ hS hT
  obtain ⟨v,hv⟩ := FreeBounds.boxLeast hb hs n hn
  have count : (S ∪ T).card = n := by
    rw [Finset.card_union_of_disjoint hsep.disjoint,cs,ct,hfg]
  have minle : boxMin W L n ≤ finiteEnergy W (S ∪ T) / n := by
    rw [boxMin,show sInf (boxValues W n (L n)) = v from hv.csInf_eq]
    exact hv.2 ⟨S ∪ T,⟨count,sub⟩,rfl⟩
  apply minle.trans_lt
  apply lt_of_le_of_lt _ limit
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,
    div_le_div_iff_of_pos_right positive]
  linarith only [glue hb hs hsep, es, et]

/-- Contraction, fixed-width collars and integer trimming give the slab
upper bound for arbitrary periodic competitors, including the endpoints. -/
theorem trialLimit (hb : 1 < b) (hs : 4 < s) (lo : Surface.lowerInput (lj b s))
    (hw : 0 < w) (hl : sizes w L) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (vol : t * X.volume + (1-t) * Y.volume ≤ w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, boxMin (lj b s) L n < t * X.energy (lj b s) + (1-t)*Y.energy (lj b s) + ε := by
  obtain ⟨P,pv,pc⟩ := patternExists X hb hs (half_pos he)
  obtain ⟨Q,qv,qc⟩ := patternExists Y hb hs (half_pos he)
  obtain ⟨q,hq,hq',hp,hq''⟩ := chooseFraction pv qv ht ht' hw vol
  apply combine P Q hb (by linarith) lo hw hl ht ht' hq hq' hp hq''
  linarith only [mul_le_mul_of_nonneg_left pc.le ht,
    mul_le_mul_of_nonneg_left qc.le (sub_nonneg.mpr ht'),he]

theorem trials (hb : 1 < b) (hs : 4 < s) (lo : Surface.lowerInput (lj b s)) (hw : 0 < w) :
    slabTrials (lj b s) w := by
  intro L hl X Y t ht ht' hv
  let W := lj b s
  let e := t * X.energy W + (1-t)*Y.energy W
  let err (n : ℕ) := max 0 (boxMin W L n - e)
  refine ⟨err, tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · exact fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_left _ _)
  · intro ε he
    filter_upwards [trialLimit hb hs lo hw hl ht ht' hv he] with n hn
    exact max_lt he (sub_lt_iff_lt_add'.mpr hn)
  · filter_upwards [hl.1] with n hn
    obtain ⟨v,hv⟩ := FreeBounds.boxLeast hb (by linarith : 0 < s) n hn
    have eq : boxMin W L n = v := hv.csInf_eq
    refine ⟨v,hv.1,?_⟩
    change v ≤ e + err n
    rw [← eq]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)

end Slab

theorem boundaryFromSurface {b s : ℝ} (hb : 1 < b) (hs : 4 < s)
    (lo : Surface.lowerInput (lj b s)) :
    ∀ w : ℝ, 0 < w → BoundaryEstimates (lj b s) w :=
  fun _ hw => ljBoundary hb (by linarith) hw (Slab.trials hb hs lo hw)

theorem boundaryFromPhase {b : ℝ} (hb : 1 < b) {D : ℝ → Branches} {T : ℝ → PathData}
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, ∀ w : ℝ, 0 < w → BoundaryEstimates (lj b s) w := by
  obtain ⟨C,c,d,B,p₀,hc,sc,uniform⟩ := data
  filter_upwards [uniform,eventually_gt_atTop (4:ℝ)] with s he hs
  obtain ⟨a,est⟩ := he.2 0 le_rfl
  exact boundaryFromSurface hb hs (Surface.lower hb (by linarith) hc sc a est)

end Crystal
