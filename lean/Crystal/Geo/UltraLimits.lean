-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Limits of separated sets along an ultrafilter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Geo

/-- All limits along an ultrafilter of sequences of points in the given sets. -/
def ulim (𝒰 : Ultrafilter ℕ) (X : ℕ → Set E3) : Set E3 :=
  {y | ∃ z : ℕ → E3, (∀ᶠ n in (𝒰 : Filter ℕ), z n ∈ X n) ∧ Tendsto z 𝒰 (𝓝 y)}

variable {𝒰 : Ultrafilter ℕ} {X : ℕ → Set E3} {δ : ℕ → ℝ} {R τ : ℝ}

theorem ulim_zero (h0 : ∀ n, 0 ∈ X n) : 0 ∈ ulim 𝒰 X :=
  ⟨fun _ => 0, Eventually.of_forall h0, tendsto_const_nhds⟩

theorem ulim_gap (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => 1 - δ n) 𝒰 (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.mono_left h𝒰)

/-- Limits of points of asymptotically separated sets have mutual distances at least one. -/
theorem ulim_separated (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n, (X n).Pairwise fun a b => 1 - δ n ≤ dist a b) :
    (ulim 𝒰 X).Pairwise fun a b => 1 ≤ dist a b := by
  rintro y ⟨z, hz, hzy⟩ y' ⟨z', hz', hzy'⟩ hne
  have hd : Tendsto (fun n => dist (z n) (z' n)) 𝒰 (𝓝 (dist y y')) := hzy.dist hzy'
  refine le_of_tendsto_of_tendsto (ulim_gap h𝒰 hδ) hd ?_
  filter_upwards [hz, hz', hd.eventually (lt_mem_nhds (dist_pos.mpr hne))] with n h2 h3 h4
  exact hs n h2 h3 (dist_pos.mp h4)

/-- A bounded sequence of points converges along the ultrafilter to a point of the limit set. -/
theorem ulim_exists {z : ℕ → E3} (hz : ∀ᶠ n in (𝒰 : Filter ℕ), z n ∈ X n)
    (hR : ∀ᶠ n in (𝒰 : Filter ℕ), ‖z n‖ ≤ R) :
    ∃ y ∈ ulim 𝒰 X ∩ closedBall 0 R, Tendsto z 𝒰 (𝓝 y) := by
  obtain ⟨y, hy, hle⟩ := (isCompact_closedBall (0 : E3) R).ultrafilter_le_nhds (𝒰.map z) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hR] with n hn
    simpa using hn)
  exact ⟨y, ⟨⟨z, hz, hle⟩, hy⟩, hle⟩

/-- A set with mutual distances at least one has finitely many points in a ball. -/
theorem separated_finite {Y : Set E3} (hY : Y.Pairwise fun a b => 1 ≤ dist a b) (x : E3) (R : ℝ) :
    (Y ∩ closedBall x R).Finite := by
  have : DiscreteTopology Y := DiscreteTopology.of_forall_le_dist one_pos fun a b hab =>
    hY a.2 b.2 fun h => hab (Subtype.ext h)
  rw [inter_comm]
  exact Metric.finite_isBounded_inter_isClosed ⟨this⟩ isBounded_closedBall
    (Metric.isClosed_of_pairwise_le_dist one_pos hY)

/-- Along the ultrafilter the sets agree in a fixed ball with the limit set, up to a small
displacement of each point. -/
theorem ulim_match (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n, (X n).Pairwise fun a b => 1 - δ n ≤ dist a b) (h0 : ∀ n, 0 ∈ X n) (hτ : 0 < τ) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∃ w : E3 → E3, w 0 = 0 ∧ InjOn w (ulim 𝒰 X ∩ closedBall 0 R) ∧
      (∀ y ∈ ulim 𝒰 X ∩ closedBall 0 R, w y ∈ X n ∧ dist (w y) y ≤ τ) ∧
      X n ∩ closedBall 0 R ⊆ w '' (ulim 𝒰 X ∩ closedBall 0 R) := by
  have hsep := ulim_separated h𝒰 hδ hs
  have hfin := separated_finite hsep 0 R
  have hone := ulim_gap h𝒰 hδ
  have hlim : ∀ y ∈ ulim 𝒰 X, ∃ z : ℕ → E3, (∀ᶠ n in (𝒰 : Filter ℕ), z n ∈ X n) ∧
    Tendsto z 𝒰 (𝓝 y) := fun y hy => hy
  choose! z hz hzt using hlim
  have hτ' : 0 < min τ (1/4) := lt_min hτ (by norm_num)
  have e1 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ ulim 𝒰 X ∩ closedBall 0 R,
      z y n ∈ X n ∧ dist (z y n) y < min τ (1/4) := by
    rw [hfin.eventually_all]
    exact fun y hy => (hz y hy.1).and ((hzt y hy.1).eventually (ball_mem_nhds y hτ'))
  have e2 : ∀ᶠ n in (𝒰 : Filter ℕ), z 0 n = 0 := by
    have h1 := ulim_zero (𝒰 := 𝒰) h0
    filter_upwards [hz 0 h1, (hzt 0 h1).eventually (ball_mem_nhds 0 (half_pos one_pos)),
      hone.eventually (lt_mem_nhds one_half_lt_one)] with n h2 h3 h4
    by_contra hne
    exact absurd (hs n h2 (h0 n) hne) (not_le.mpr ((mem_ball.mp h3).trans h4))
  have e3 : ∀ᶠ n in (𝒰 : Filter ℕ),
      X n ∩ closedBall 0 R ⊆ (fun y => z y n) '' (ulim 𝒰 X ∩ closedBall 0 R) := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have h1 : ∀ n, ∃ v, ¬ X n ∩ closedBall 0 R ⊆ (fun y => z y n) '' (ulim 𝒰 X ∩ closedBall 0 R) →
        v ∈ X n ∩ closedBall 0 R ∧ v ∉ (fun y => z y n) '' (ulim 𝒰 X ∩ closedBall 0 R) := fun n => by
      by_cases h : X n ∩ closedBall 0 R ⊆ (fun y => z y n) '' (ulim 𝒰 X ∩ closedBall 0 R)
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨v, hv⟩ := not_subset.mp h
        exact ⟨v, fun _ => hv⟩
    choose v hv using h1
    obtain ⟨y, hy, hyt⟩ := ulim_exists (z := v) (R := R) (hcon.mono fun n hn => (hv n hn).1.1)
      (hcon.mono fun n hn => mem_closedBall_zero_iff.mp (hv n hn).1.2)
    have hd : Tendsto (fun n => dist (v n) (z y n)) 𝒰 (𝓝 0) := by
      simpa using hyt.dist (hzt y hy.1)
    refine absurd (le_of_tendsto_of_tendsto hone hd ?_) (not_le.mpr one_pos)
    filter_upwards [hcon, hz y hy.1] with n h2 h3
    exact hs n (hv n h2).1.1 h3 fun he => (hv n h2).2 ⟨y, hy, he.symm⟩
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  refine ⟨fun y => z y n, h2, fun y hy y' hy' he => ?_,
    fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.le.trans (min_le_left _ _)⟩, h3⟩
  by_contra hne
  have h4 : 1 ≤ dist y y' := hsep hy.1 hy'.1 hne
  have h5 := (h1 y hy).2.trans_le (min_le_right _ _)
  have h6 := (h1 y' hy').2.trans_le (min_le_right _ _)
  rw [show z y n = z y' n from he] at h5
  linarith [dist_triangle_left y y' (z y' n)]

end Crystal.Geo
