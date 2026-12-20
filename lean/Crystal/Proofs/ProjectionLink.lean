-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Neighborhood
public import Crystal.Proofs.CubeBridge

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Defects

variable {b s w p c d B p₀ : ℝ} {D : Branches} {T : PathData}
  {C : Charts} {S : ℕ → Finset Point} {L : ℕ → ℝ} {win : Set Point → Prop}

theorem event_eq (F : Finset Point) (win : Set Point → Prop) (R ε : ℝ) :
    F.filter (fun x => ¬∃ V, win V ∧ matchesAt F x V R ε) = F.filter (fail F win R ε) := by
  ext x
  simp only [Finset.mem_filter,fail]

theorem paddedEnergy (hb : 1 < b) (hs : 3 < s) {X : Periodic} {m : ℝ}
    (hm : 1 ≤ m) (pad : padding X m) :
    X.energy (lj b s) ≤ finiteEnergy (lj b s) X.reps / X.n :=
  div_le_div_of_nonneg_right (Padded.energyBound hb hs
    fun x hx y hy h => hm.trans (pad x hx y hy h)) X.n_pos.le

theorem boxed (hb : 1 < b) (hs : 3 < s) (hc : C.valid) (sc : Scales c d B p₀)
    (aP : AtPressure b s p D T C) (e : Estimates C c d B p₀ (T.model p))
    (fit : fixedFit win (T.unitLength p) C (T.model p))
    (hw : 0 < w) (hl : sizes w L) (samples' : samples L S) :
    chartBound S win (fun n => specific (lj b s) S n + p*w - bulk (lj b s) p) := by
  intro R ε hR hε
  obtain ⟨m,H,hm,hH,cost⟩ := finiteEstimate hc sc aP e fit R ε hR hε
  have h := Padded.sizesPad hl ((Padded.grows hw hl).const_div_atTop m)
  refine ⟨H,fun n => H * (p * ((L n + m)^3 / n - w)),?_,?_⟩
  · simpa only [sub_self,mul_zero] using ((h.sub_const w).const_mul p).const_mul H
  filter_upwards [hl.1,samples',eventually_gt_atTop 0] with n hn box pos
  have hm' := zero_lt_one.trans_le hm
  let X := Padded.tiled pos hn hm' box
  have pad : padding X m := Padded.gap pos hn hm' box
  have energy := paddedEnergy hb hs hm pad
  have bound := cost X pad
  have vol : X.volume = _ := Padded.volume pos hn hm' box
  have num : X.n = n := box.1
  rw [enthalpy,vol,num] at bound
  rw [num] at energy
  rw [event_eq]
  change frequency (X.reps.filter (fail X.reps win R ε)) n ≤ _
  apply bound.trans
  change _ ≤ H * (finiteEnergy (lj b s) X.reps / n + p*w - _) + _
  linarith only [mul_le_mul_of_nonneg_left energy hH.le]

theorem freeCell (F : Finset Point) (hne : F.Nonempty) {m : ℝ} (hm : 1 ≤ m) :
    ∃ X : Periodic, X.reps = F ∧ padding X m := by
  obtain ⟨M,hm'⟩ := (F.finite_toSet.isBounded).exists_norm_le
  have h (x : Point) (hx : x ∈ F) (i : Fin 3) : |x i| ≤ M := by
    simpa using (PiLp.norm_apply_le x i).trans (hm' x hx)
  have nn : 0 ≤ M := by
    obtain ⟨x,hx⟩ := hne
    exact (norm_nonneg x).trans (hm' x hx)
  let r := 2*M+m
  let origin : Point := WithLp.toLp 2 (fun _ => -M)
  have hr : 0 < r := by unfold r; linarith
  have inside : ∀ x ∈ F, ∀ i, ((Dilate.scale hr).symm (x-origin)) i ∈ Set.Ico 0 1 := by
    intro x hx i
    change r⁻¹ * (x i - -M) ∈ Set.Ico (0:ℝ) 1
    obtain ⟨lo,hi⟩ := abs_le.mp (h x hx i)
    refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) (by linarith),?_⟩
    rw [inv_mul_lt_iff₀ hr,mul_one]
    unfold r
    linarith
  let X : Periodic := ⟨origin,Dilate.scale hr,F,hne,inside⟩
  refine ⟨X,rfl,?_⟩
  intro x hx y hy hy'
  obtain ⟨z,hz,j,rfl⟩ := hy
  have hj : j ≠ 0 := by
    rintro rfl
    have eq : X.shift 0 = 0 := by
      simp [Periodic.shift]
      rfl
    exact hy' (by rwa [eq,add_zero])
  obtain ⟨i,hi⟩ := Padded.normShift hj
  apply le_trans _ (PiLp.dist_apply_le x (z + X.shift j) i)
  rw [Real.dist_eq]
  change m ≤ |x i - (z i + r * (j i : ℝ))|
  obtain ⟨lx,ux⟩ := abs_le.mp (h x hx i)
  obtain ⟨lz,uz⟩ := abs_le.mp (h z hz i)
  rcases le_abs.mp hi with pos | neg
  · apply le_trans _ (neg_le_abs _)
    have hh := mul_le_mul_of_nonneg_left pos hr.le
    change r * 1 ≤ r * (j i : ℝ) at hh
    linarith only [hh,ux,lz,show r = 2*M+m from rfl]
  · apply le_trans _ (le_abs_self _)
    have hh := mul_le_mul_of_nonneg_left neg hr.le
    linarith only [hh,lx,uz,show r = 2*M+m from rfl]

theorem free (hb : 1 < b) (hs : 3 < s) (hc : C.valid) (sc : Scales c d B p₀)
    (aP : AtPressure b s 0 D T C) (e : Estimates C c d B p₀ (T.model 0))
    (fit : fixedFit win (T.unitLength 0) C (T.model 0))
    (card : ∀ᶠ n in atTop, (S n).card = n) :
    chartBound S win (fun n => specific (lj b s) S n - bulk (lj b s) 0) := by
  intro R ε hR hε
  obtain ⟨m,H,hm,hH,cost⟩ := finiteEstimate hc sc aP e fit R ε hR hε
  refine ⟨H,fun _ => 0,tendsto_const_nhds,?_⟩
  filter_upwards [card,eventually_gt_atTop 0] with n hn hp
  obtain ⟨X,he,pad⟩ := freeCell (S n) (Finset.card_pos.mp (hn.trans_gt hp)) hm
  have energy := paddedEnergy hb hs hm pad
  have bound := cost X pad
  have num : X.n = n := (congrArg Finset.card he).trans hn
  rw [num,he] at energy
  rw [enthalpy,zero_mul,add_zero,num,he] at bound
  rw [add_zero,event_eq]
  exact bound.trans (mul_le_mul_of_nonneg_left (sub_le_sub energy le_rfl) hH.le)

end Defects

end Crystal
