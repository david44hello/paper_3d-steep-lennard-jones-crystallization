-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- A trial energy formed from at most two crystal slabs and possible vacuum. -/
def trial (W : Potential) (w e : ℝ) : Prop :=
  ∃ (X Y : Periodic) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    t * X.volume + (1-t) * Y.volume ≤ w ∧
    e = t * X.energy W + (1-t) * Y.energy W

theorem trial.single (W : Potential) {w e : ℝ} (X : Periodic)
    (hv : X.volume ≤ w) (he : X.energy W = e) : trial W w e := by
  refine ⟨X, X, 1, zero_le_one, le_rfl, ?_, ?_⟩
  · simpa using hv
  · simp [he]

/-- A supporting line bounds the padded configuration from below.
The slab construction makes the same value attainable in the limit. -/
theorem trial.limit {W : Potential} {w e p : ℝ}
    (h : trial W w e) (bd : BoundaryEstimates W w)
    (support : ∀ X, e + p*w ≤ enthalpy W p X) : inCubes W w e := by
  intro L hL
  have least : ∀ᶠ n in atTop, IsLeast (boxValues W n (L n)) (boxMin W L n) := by
    filter_upwards [bd.attain L hL] with n hmin
    obtain ⟨u, hu⟩ := hmin
    unfold boxMin
    rwa [hu.csInf_eq]
  refine ⟨least.mono (fun _ hu => hu.1), ?_⟩
  obtain ⟨Z, δ, hv, hδ, hpad⟩ := bd.pad L hL
  obtain ⟨X, Y, t, ht, ht', hvol, henergy⟩ := h
  obtain ⟨err, herr, hup⟩ := bd.slabs L hL X Y t ht ht' hvol
  have lo : Tendsto (fun n => e + p*w - p*(Z n).volume - δ n) atTop (𝓝 e) := by
    simpa using ((tendsto_const_nhds (x := e + p*w)).sub (hv.const_mul p)).sub hδ
  have hi : Tendsto (fun n => e + err n) atTop (𝓝 e) := by
    simpa using herr.const_add e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [hpad] with n hn
    have hz := support (Z n)
    unfold enthalpy at hz
    linarith
  · filter_upwards [hup, least] with n hn hm
    obtain ⟨u, hu, hu'⟩ := hn
    rw [henergy]
    exact (hm.2 hu).trans hu'

variable {W : Potential} {D : Branches} {w p : ℝ}

theorem trial.dual (h : trial W w (bulk W p - p*w))
    (branch : BranchInputs W D) (hp : 0 ≤ p) :
    dualEnergy W w = bulk W p - p*w := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨X, Y, t, ht, ht', hv, he⟩ := h
  have left := mul_le_mul_of_nonneg_left (branch.lower q hq X) ht
  have right := mul_le_mul_of_nonneg_left (branch.lower q hq Y) (sub_nonneg.mpr ht')
  have volume := mul_le_mul_of_nonneg_left hv hq
  unfold enthalpy at left right
  linarith only [left, right, he, volume]

theorem trial.branchLimit (h : trial W w (bulk W p - p*w))
    (u : ClusterInputs W D) (hw : 0 < w) (hp : 0 ≤ p) :
    inCubes W w (bulk W p - p*w) := by
  apply h.limit (p := p) (u.boundary w hw)
  intro X
  rw [sub_add_cancel]
  exact u.branch.lower p hp X

theorem branchTrial {v : ℝ} {T : Set Point} (h : realized W p v T)
    (hv : v ≤ w) (fill : v = w ∨ p = 0) : trial W w (bulk W p - p*w) := by
  obtain ⟨X, _, hx, he⟩ := h
  apply trial.single W X (hx.le.trans hv)
  unfold enthalpy at he
  rw [← he, hx]
  rcases fill with rfl | rfl <;> ring

theorem coexistenceTrial (b : BranchInputs W D)
    (hw : w ∈ Set.Icc (D.vF D.pStar) (D.vH D.pStar)) :
    trial W w (bulk W D.pStar - D.pStar*w) := by
  obtain ⟨X, _, hvx, hex⟩ := b.onF _ le_rfl
  obtain ⟨Y, _, hvy, hey⟩ := b.onH _ b.positive.le le_rfl
  have hd := sub_pos.mpr b.jump
  have ht : 0 ≤ lever D w := div_nonneg (sub_nonneg.mpr hw.2) hd.le
  have ht' : lever D w ≤ 1 := (div_le_iff₀ hd).mpr (by linarith [hw.1])
  have hv : lever D w * X.volume + (1 - lever D w) * Y.volume = w := by
    rw [hvx, hvy]
    unfold lever
    field_simp
    ring
  refine ⟨X, Y, _, ht, ht', hv.le, ?_⟩
  unfold enthalpy at hex hey
  rw [show X.energy W = _ from eq_sub_of_add_eq hex,
      show Y.energy W = _ from eq_sub_of_add_eq hey]
  linarith only [congrArg (fun v : ℝ => D.pStar * v) hv]

theorem vacuumTrial (b : BranchInputs W D) (hw : D.vH 0 ≤ w) :
    trial W w (bulk W 0 - 0*w) :=
  branchTrial (b.onH 0 le_rfl b.positive.le) hw (.inr rfl)

/-- Continuous pure branches cover the complement of the coexistence interval,
except for the zero-pressure plateau, which permits vacuum. -/
theorem coveringTrial (b : BranchInputs W D) (hw : 0 < w) :
    ∃ p : ℝ, 0 ≤ p ∧ trial W w (bulk W p - p*w) := by
  rcases le_total w (D.vF D.pStar) with low | lo
  · obtain ⟨q, hq, hv⟩ := ((eventually_ge_atTop D.pStar).and
      (b.decay.eventually_le_const hw)).exists
    obtain ⟨p, hp, hpw⟩ := intermediate_value_Icc' hq
      (b.contF.mono Set.Icc_subset_Ici_self) (show w ∈ _ from ⟨hv, low⟩)
    exact ⟨p, b.positive.le.trans hp.1, branchTrial (b.onF p hp.1) hpw.le (.inl hpw)⟩
  rcases le_total w (D.vH D.pStar) with mid | hi
  · exact ⟨D.pStar, b.positive.le, coexistenceTrial b ⟨lo, mid⟩⟩
  rcases le_total w (D.vH 0) with high | vac
  · obtain ⟨p, hp, hpw⟩ := intermediate_value_Icc' b.positive.le b.contH
      (show w ∈ _ from ⟨hi, high⟩)
    exact ⟨p, hp.1, branchTrial (b.onH p hp.1 hp.2) hpw.le (.inl hpw)⟩
  exact ⟨0, le_rfl, vacuumTrial b vac⟩

theorem cube_dual_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w : ℝ, 0 < w →
      inCubes (lj b s) w (dualEnergy (lj b s) w) := by
  filter_upwards [data] with s u
  intro w hw
  obtain ⟨p, hp, tr⟩ := coveringTrial u.branch hw
  rw [tr.dual u.branch hp]
  exact tr.branchLimit u hw hp

theorem cube_segment_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar),
      inCubes (lj b s) w (bulk (lj b s) (D s).pStar - (D s).pStar * w) := by
  filter_upwards [data] with s u
  intro w hw
  exact (coexistenceTrial u.branch hw).branchLimit u
    (u.branch.posF.trans_le hw.1) u.branch.positive.le

theorem cube_plateau_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ w : ℝ, (D s).vH 0 ≤ w →
      inCubes (lj b s) w (bulk (lj b s) 0) := by
  filter_upwards [data] with s u
  intro w hw
  have hpos := (u.branch.posF.trans u.branch.jump).trans_le (u.branch.decrease.trans hw)
  simpa using (vacuumTrial u.branch hw).branchLimit u hpos le_rfl

end Crystal
