-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Surface
public import Crystal.Proofs.BoxSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Typical

variable {W : Potential} {D : Branches} {L : ℕ → ℝ}
  {S : ℕ → Finset Point} {w p : ℝ}

theorem order {win : Set Point → Prop} {gap : ℕ → ℝ}
    (h : chartBound S win gap) (hgap : Tendsto gap atTop (𝓝 0)) :
    localOrder S win := by
  intro R ε hR hε
  obtain ⟨C, err, herr, hu⟩ := h R ε hR hε
  have upper : Tendsto (fun n => C * gap n + err n) atTop (𝓝 0) := by
    simpa using (hgap.const_mul C).add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper _ hu
  exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem approach {f g : ℕ → ℝ} {e : ℝ}
    (diff : Tendsto (fun n => f n - g n) atTop (𝓝 0))
    (lim : Tendsto g atTop (𝓝 e)) : Tendsto f atTop (𝓝 e) := by
  simpa using diff.add lim

theorem boxed (h : ClusterInputs W D) (hw : 0 < w) (hl : sizes w L)
    (hs : samples L S) (hp : 0 ≤ p)
    (he : Tendsto (specific W S) atTop (𝓝 (bulk W p - p*w))) :
    localOrder S (winning D p) := by
  apply order (h.charts.boxed w L S hw hl hs p hp)
  simpa using (he.add_const (p*w)).sub_const (bulk W p)

/-- The two one-sided estimates on typical volumes and energies squeeze
the mixed volume. Positive coexistence pressure supplies the lower side. -/
theorem mixedVolume {f err : ℕ → ℝ} (hp : 0 < D.pStar)
    (he : Tendsto (specific W S) atTop (𝓝 (bulk W D.pStar - D.pStar*w)))
    (herr : Tendsto err atTop (𝓝 0))
    (bounds : ∀ᶠ n in atTop, mixV D (f n) ≤ w + err n ∧
      mixE W D (f n) ≤ specific W S n + err n) :
    Tendsto (fun n => mixV D (f n)) atTop (𝓝 w) := by
  have upper : Tendsto (fun n => w + err n) atTop (𝓝 w) := by
    simpa using herr.const_add w
  have lower : Tendsto
      (fun n => (bulk W D.pStar - (specific W S n + err n)) / D.pStar) atTop (𝓝 w) := by
    have h := ((he.add herr).const_sub (bulk W D.pStar)).div_const D.pStar
    simpa [hp.ne'] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ (bounds.mono fun _ h => h.1)
  filter_upwards [bounds] with n hn
  apply (div_le_iff₀ hp).mpr
  have h := hn.2
  unfold mixE at h
  unfold mixV
  linarith only [h]

theorem ratio {f : ℕ → ℝ} (hj : D.vF D.pStar < D.vH D.pStar)
    (h : Tendsto (fun n => mixV D (f n)) atTop (𝓝 w)) :
    Tendsto f atTop (𝓝 (lever D w)) := by
  have hd := sub_pos.mpr hj
  apply ((h.const_sub (D.vH D.pStar)).div_const (D.vH D.pStar - D.vF D.pStar)).congr'
  apply Eventually.of_forall
  intro n
  unfold mixV
  field_simp
  ring

theorem complement {F : ℕ → Finset Point} {r : ℝ} (hs : samples L S)
    (hf : ∀ n, F n ⊆ S n)
    (h : Tendsto (fun n => frequency (F n) n) atTop (𝓝 r)) :
    Tendsto (fun n => frequency (S n \ F n) n) atTop (𝓝 (1-r)) := by
  apply (h.const_sub 1).congr'
  filter_upwards [hs, eventually_gt_atTop 0] with n hsn hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold frequency
  rw [Finset.card_sdiff_of_subset (hf n), Nat.cast_sub (Finset.card_le_card (hf n)),
      hsn.1, sub_div, div_self hp.ne']

end Typical

theorem cube_local_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
      0 < w → sizes w L → samples L S →
      Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
      ∃ p : ℝ, 0 ≤ p ∧ dualEnergy (lj b s) w = bulk (lj b s) p - p*w ∧
        localOrder S (winning (D s) p) := by
  filter_upwards [data] with s u
  intro w L S hw hl hs hdiff
  obtain ⟨p, hp, tr⟩ := coveringTrial u.branch hw
  refine ⟨p, hp, tr.dual u.branch hp, Typical.boxed u hw hl hs hp ?_⟩
  exact Typical.approach hdiff ((tr.branchLimit u hw hp) L hl).2

theorem free_local_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ S : ℕ → Finset Point,
      (∀ᶠ n in atTop, (S n).card = n) →
      Tendsto (fun n => specific (lj b s) S n - freeMin (lj b s) n / n) atTop (𝓝 0) →
      localOrder S (fun T => T = (D s).H 0) := by
  filter_upwards [data] with s u
  intro S hs hdiff
  apply Typical.order (u.charts.free S hs)
  have h := Typical.approach hdiff (Surface.perParticle (Surface.bound u.surface))
  simpa using h.sub_const (bulk (lj b s) 0)

theorem cube_lever_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches)
    (data : clusterData b D) :
    ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
      w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar) →
      sizes w L → samples L S →
      Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
      ∃ F, classified (D s) S F ∧
        Tendsto (fun n => frequency (F n) n) atTop (𝓝 (lever (D s) w)) ∧
        Tendsto (fun n => frequency (S n \ F n) n) atTop (𝓝 (1 - lever (D s) w)) := by
  filter_upwards [data] with s u
  intro w L S hw hl hs hdiff
  have hw' := u.branch.posF.trans_le hw.1
  have hp := u.branch.positive
  have hbox := (coexistenceTrial u.branch hw).branchLimit u hw' hp.le
  have he := Typical.approach hdiff (hbox L hl).2
  have ho := Typical.boxed u hw' hl hs hp.le he
  obtain ⟨F, hf, err, herr, hh⟩ := u.charts.typical w L S hw' hl hs ho
  have hv := Typical.mixedVolume (f := fun n => frequency (F n) n) hp he herr hh
  have hF := Typical.ratio u.branch.jump hv
  exact ⟨F, hf, hF, Typical.complement hs hf.1 hF⟩

end Crystal
