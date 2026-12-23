-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.Branches
public import Crystal.Main.ExactFit
public import Crystal.Main.NearFit
public import Crystal.Main.RepulsiveBranch
public import Crystal.Cut.Main
public import Crystal.Limits.Shares

/-!
# The periodic, cluster and repulsive data from the published facts
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Filter Topology Deductions Defect
open scoped Classical

/-- One pair of branch families carries the periodic comparison, the scaling limits and the
cluster comparison. -/
theorem exists_data (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    ∃ (D : ℝ → Branches) (T : ℝ → PathData),
      phaseData b D T ∧ ScaleLimits b D T ∧ clusterData b D := by
  obtain ⟨box₀, hbox₀, branches⟩ := exists_branches hb
  obtain ⟨ε₁, hε₁, s₁, exactFit⟩ := exists_finiteFit
  obtain ⟨ε₂, hε₂, nearFit⟩ := exists_fixedFit hb
  obtain ⟨C, c, d, B, p₀, hc, hbox, hε, sc, est⟩ :=
    small_estimates score contact hb hbox₀ (lt_min hε₁ hε₂)
  have boxpos : 0 < C.box := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨D, T, err, small, all⟩ := branches C.box boxpos hbox
  have at_point : ∀ᶠ s : ℝ in atTop, ∀ p, 0 ≤ p →
      AtPressure b s p (D s) (T s) C ∧ Estimates C c d B p₀ ((T s).model p) := by
    filter_upwards [all, est, eventually_ge_atTop s₁] with s h he hs p hp
    have n := h.2.2 p hp
    have fit := exactFit C hc (hε.trans (min_le_left _ _)) _ n.allowed
      (n.exponent.symm ▸ hs) n.relaxed
    have u : Physical.Units b s p (D s) (T s) C := ⟨n.ratio, n.exponent, n.family, n.allowed,
      n.relaxed, n.unit_pos, n.weight, n.pressure, n.spacings,
      (Patches.both hc n.allowed n.relaxed fit).1⟩
    exact ⟨u.atPressure hc, he _ n.ratio n.exponent n.allowed n.relaxed⟩
  have crit : Tendsto (ScaleTerms.critical b) atTop (𝓝 0) :=
    ScaleTerms.vanishes ScaleTerms.gt_one (sub_pos.mpr hb)
  have phase : phaseData b D T := by
    refine ⟨C, c, d, B, p₀, hc, sc, ?_⟩
    filter_upwards [all, at_point, eventually_gt_atTop (4:ℝ),
      small.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
      small.eventually_lt_const (div_pos (sub_pos.mpr hb) (by norm_num : (0:ℝ) < 10)),
      crit.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with s h hp hs tiny rel short
    exact ⟨atExponent hb hs hc (fun p hp' => (hp p hp').1) h.1 h.2.1 tiny rel short, hp⟩
  refine ⟨D, T, phase, ScaleTerms.fromShells hb phase small (all.mono fun _ h => h.2.1), ?_⟩
  have charts : Defects.charts b D T := by
    refine ⟨C, c, d, B, p₀, hc, sc, ?_⟩
    have phase' := phase
    filter_upwards [all, at_point, eventually_gt_atTop (4:ℝ),
      small.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
      small.eventually_lt_const (div_pos (sub_pos.mpr hb) (by norm_num : (0:ℝ) < 10)),
      crit.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
      nearFit C hc (hε.trans (min_le_right _ _)) D T c d B p₀ sc]
      with s h hp hs tiny rel short near
    have br := atExponent hb hs hc (fun p hp' => (hp p hp').1) h.1 h.2.1 tiny rel short
    exact ⟨br, fun p hp' => ⟨(hp p hp').1, (hp p hp').2, near br hp p hp'⟩⟩
  exact Defects.allClusters hb charts (volumesFromPhase hb phase)
    (Limits.comparisons_of_phase hb phase)

/-- The repulsive families from the published facts. -/
theorem exists_family (score : ScoreFacts) (contact : ContactFacts) (gaussian : Bool) :
    Repulsive.family gaussian := by
  obtain ⟨box₀, hbox₀, branches⟩ := exists_repulsive gaussian
  obtain ⟨ε₁, hε₁, s₁, exactFit⟩ := exists_finiteFit
  obtain ⟨C, c, d, B, p₀, hc, hbox, hε, sc, est⟩ :=
    small_estimates score contact one_lt_two hbox₀ hε₁
  have boxpos : 0 < C.box := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨s₀, M, large, cont, all⟩ := branches C.box boxpos hbox
  obtain ⟨s₂, est⟩ := eventually_atTop.mp est
  refine ⟨C, c, d, B, p₀, max s₀ (max s₁ s₂), M, hc, sc, large.trans_le (le_max_left _ _),
    fun h => (cont h).mono (Set.Ici_subset_Ici.mpr (le_max_left _ _)), fun s hs => ?_⟩
  obtain ⟨ratio, exp, fam, weight, allowed, relaxed, gap, save⟩ :=
    all s ((le_max_left _ _).trans hs)
  have h₁ : s₁ ≤ (M s).s := exp.symm ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have fit := exactFit C hc hε _ allowed h₁ relaxed
  exact ⟨⟨ratio, exp, fam, weight, relaxed, gap, save, (Patches.both hc allowed relaxed fit).2⟩,
    est s (((le_max_right _ _).trans (le_max_right _ _)).trans hs) _ ratio exp allowed relaxed⟩

end Crystal.Main
