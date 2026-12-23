-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.UltraLimits
public import Crystal.Geo.AllLayers
public import Crystal.Defs.All

/-! Charts of fixed radius and tolerance exist where all nearby sites have twelve contacts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Crystal.Geo

variable {𝒰 : Ultrafilter ℕ} {X : ℕ → Set E3} {δ : ℕ → ℝ}

/-! ### Contacts in the limit -/

theorem norm_le_add_dist (a b : E3) : ‖a‖ ≤ ‖b‖ + dist a b := by
  have := dist_triangle a b 0
  rw [dist_zero_right, dist_zero_right] at this
  linarith

/-- By the kissing number, a point of a packing has at most twelve contacts. -/
theorem contacts_le (hK : Kiss12) {Y : Set E3} (hY : Y.Pairwise fun a b => 1 ≤ dist a b) (y : E3) :
    {y' ∈ Y | dist y y' = 1}.Finite ∧ {y' ∈ Y | dist y y' = 1}.ncard ≤ 12 := by
  have hfin : {y' ∈ Y | dist y y' = 1}.Finite := (separated_finite hY y 1).subset fun y' h =>
    ⟨h.1, by rw [mem_closedBall, dist_comm]; exact h.2.le⟩
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card _ hfin,
    ← Finset.card_image_of_injective _ (sub_left_injective (b := y))]
  refine hK _ (fun v hv => ?_) ?_
  · obtain ⟨y', h, rfl⟩ := Finset.mem_image.mp hv
    rw [← dist_eq_norm, dist_comm]
    exact (hfin.mem_toFinset.mp h).2
  · intro v hv w hw hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    have : 1 ≤ dist a b := hY (hfin.mem_toFinset.mp ha).1 (hfin.mem_toFinset.mp hb).1
      fun h => hne (by rw [h])
    rwa [dist_sub_right]

/-- If the points of the sets have twelve near neighbours on growing balls, every limit point has
exactly twelve contacts. -/
theorem ulim_contacts (hK : Kiss12) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n, (X n).Pairwise fun a b => 1 - δ n ≤ dist a b) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop)
    (h12 : ∀ n, ∀ y ∈ X n, ‖y‖ ≤ L n → 12 ≤ {z ∈ X n | z ≠ y ∧ dist z y ≤ 1 + δ n}.encard)
    {y : E3} (hy : y ∈ ulim 𝒰 X) : {y' ∈ ulim 𝒰 X | dist y y' = 1}.ncard = 12 := by
  have hsep := ulim_separated h𝒰 hδ hs
  have hlow := ulim_gap h𝒰 hδ
  have hupp : Tendsto (fun n => 1 + δ n) 𝒰 (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hδ.mono_left h𝒰)
  obtain ⟨z, hz, hzy⟩ := hy
  have b1 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖z n‖ < ‖y‖ + 1 :=
    hzy.norm.eventually (gt_mem_nhds (lt_add_one _))
  have b2 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖y‖ + 1 ≤ L n := (hL.eventually_ge_atTop _).filter_mono h𝒰
  have b3 : ∀ᶠ n in (𝒰 : Filter ℕ), 1 + δ n < 2 := hupp.eventually (gt_mem_nhds one_lt_two)
  have pick : ∀ n, ∃ u : Fin 12 → E3, z n ∈ X n ∧ ‖z n‖ ≤ L n →
      (∀ k, u k ∈ X n ∧ u k ≠ z n ∧ dist (u k) (z n) ≤ 1 + δ n) ∧ Function.Injective u := fun n => by
    by_cases h : z n ∈ X n ∧ ‖z n‖ ≤ L n
    · obtain ⟨u, hu⟩ := (le_encard_iff_exists_fin_injective _ 12).mp (h12 n _ h.1 h.2)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose u hu using pick
  have good : ∀ᶠ n in (𝒰 : Filter ℕ),
      (∀ k, u n k ∈ X n ∧ u n k ≠ z n ∧ dist (u n k) (z n) ≤ 1 + δ n) ∧
        Function.Injective (u n) := by
    filter_upwards [hz, b1, b2] with n h1 h2 h3
    exact hu n ⟨h1, h2.le.trans h3⟩
  have lim : ∀ k, ∃ v ∈ ulim 𝒰 X ∩ closedBall 0 (‖y‖ + 3),
      Tendsto (fun n => u n k) 𝒰 (𝓝 v) := fun k => by
    refine ulim_exists (good.mono fun n h => (h.1 k).1) ?_
    filter_upwards [good, b1, b3] with n h1 h2 h3
    linarith [norm_le_add_dist (u n k) (z n), (h1.1 k).2.2]
  choose v hv hvt using lim
  have hone : ∀ k, dist y (v k) = 1 := fun k => by
    have hd : Tendsto (fun n => dist (z n) (u n k)) 𝒰 (𝓝 (dist y (v k))) := hzy.dist (hvt k)
    refine le_antisymm (le_of_tendsto_of_tendsto hd hupp ?_) (le_of_tendsto_of_tendsto hlow hd ?_)
    · filter_upwards [good] with n h1
      rw [dist_comm]
      exact (h1.1 k).2.2
    · filter_upwards [good, hz] with n h1 h2
      exact hs n h2 (h1.1 k).1 (h1.1 k).2.1.symm
  have hinj : Function.Injective v := fun k l he => by
    by_contra hkl
    have hd : Tendsto (fun n => dist (u n k) (u n l)) 𝒰 (𝓝 0) := by
      have := (hvt k).dist (hvt l)
      rwa [he, dist_self] at this
    refine absurd (le_of_tendsto_of_tendsto hlow hd ?_) (not_le.mpr one_pos)
    filter_upwards [good] with n h1
    exact hs n (h1.1 k).1 (h1.1 l).1 fun h => hkl (h1.2 h)
  obtain ⟨hfin, hle⟩ := contacts_le hK hsep y
  refine le_antisymm hle ?_
  have h1 : ((12 : ℕ) : ℕ∞) ≤ {y' ∈ ulim 𝒰 X | dist y y' = 1}.encard :=
    (le_encard_iff_exists_fin_injective _ 12).mpr ⟨v, fun k => ⟨(hv k).1, hone k⟩, hinj⟩
  rw [← hfin.cast_ncard_eq] at h1
  exact_mod_cast h1

/-! ### From a match with layers to a chart -/

/-- A small displacement of a packing of layers in a ball gives a chart. -/
theorem chart_of_match {S Y : Set E3} {x : E3} {r ε : ℝ} (hr : 0 < r) {σ : ℤ → ZMod 3} (hσ : Adj σ)
    {g : E3 ≃ₗᵢ[ℝ] E3} (hB : g '' Y = Bar σ) {w : E3 → E3} (hw0 : w 0 = 0) (h0 : 0 ∈ Y)
    (hinj : InjOn w (Y ∩ closedBall 0 (r + 1/2)))
    (hw : ∀ y ∈ Y ∩ closedBall 0 (r + 1/2), x + w y ∈ S ∧ dist (w y) y ≤ min ε (1/4))
    (hcov : ∀ s ∈ S, dist s x ≤ r → s - x ∈ w '' (Y ∩ closedBall 0 (r + 1/2))) :
    ∃ A f, IsChart S x r ε σ g A f := by
  set D : Set E3 := Y ∩ closedBall 0 (r + 1/2) with hD
  have h0D : 0 ∈ D := ⟨h0, by simp; linarith⟩
  let f : E3 → E3 := fun a => g (Function.invFunOn w D (a - x))
  have key : ∀ y ∈ D, f (x + w y) = g y := fun y hy => by
    change g (Function.invFunOn w D (x + w y - x)) = g y
    rw [add_sub_cancel_left, hinj.leftInvOn_invFunOn hy]
  have hn : ∀ y ∈ D, ‖y‖ ≤ r + 1/2 := fun y hy => mem_closedBall_zero_iff.mp hy.2
  refine ⟨(fun y => x + w y) '' D, f, hσ, ?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨0, h0D, by simp [hw0]⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hw y hy
    refine ⟨h1, ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith [norm_le_add_dist (w y) y, hn y hy, h2.trans (min_le_right _ _)]
  · rintro s ⟨hs, hd⟩
    obtain ⟨y, hy, he⟩ := hcov s hs (mem_closedBall.mp hd)
    exact ⟨y, hy, by simp only [he, add_sub_cancel]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [key y hy]
    refine ⟨hB ▸ ⟨y, hy.1, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, g.norm_map]
    linarith [hn y hy]
  · rintro b ⟨hb, hd⟩
    rw [← hB] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    rw [mem_closedBall_zero_iff, g.norm_map] at hd
    have hyD : y ∈ D := ⟨hy, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact ⟨_, ⟨y, hyD, rfl⟩, key y hyD⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ he
    rw [key y hy, key y' hy'] at he
    rw [g.injective he]
  · rintro _ ⟨y, hy, rfl⟩
    rw [key y hy, add_sub_cancel_left, g.dist_map]
    exact (hw y hy).2.trans (min_le_left _ _)
  · have := key 0 h0D
    rwa [hw0, add_zero, map_zero] at this

/-! ### Existence of charts -/

/-- For every radius and tolerance there are a distance `L` and a slack `δ` with the following
property. If the points of a set have mutual distances at least `1 - δ`, and all points up to
distance `L` from `x` have twelve neighbours up to distance `1 + δ`, then there is a chart at
`x`. -/
theorem fixed_charts_near (hH : Hales12) (hK : Kiss12) {r ε : ℝ} (hr : 0 < r) (h0 : 0 < ε) :
    ∃ L > r + 2, ∃ δ > 0, ∀ (S : Set E3), ∀ x ∈ S, S.Pairwise (fun a b => 1 - δ ≤ dist a b) →
      (∀ y ∈ S, dist y x ≤ L → 12 ≤ {z ∈ S | z ≠ y ∧ dist z y ≤ 1 + δ}.encard) →
      ∃ σ g A f, IsChart S x r ε σ g A f := by
  by_contra hcon
  have bad : ∀ n : ℕ, ∃ (S : Set E3) (x : E3), x ∈ S ∧
      S.Pairwise (fun a b => 1 - 1/((n : ℝ) + 1) ≤ dist a b) ∧
      (∀ y ∈ S, dist y x ≤ r + 3 + n →
        12 ≤ {z ∈ S | z ≠ y ∧ dist z y ≤ 1 + 1/((n : ℝ) + 1)}.encard) ∧
      ¬ ∃ σ g A f, IsChart S x r ε σ g A f := fun n => by
    by_contra h
    refine hcon ⟨r + 3 + n, ?_, 1/((n : ℝ) + 1), by positivity, fun S x hx h1 h2 => ?_⟩
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · by_contra h3
      exact h ⟨S, x, hx, h1, h2, h3⟩
  choose S x hx hsep h12 hno using bad
  have hδ : Tendsto (fun n : ℕ => 1/((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL : Tendsto (fun n : ℕ => r + 3 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  let X : ℕ → Set E3 := fun n => (fun y => y - x n) '' S n
  have hX0 : ∀ n, 0 ∈ X n := fun n => ⟨x n, hx n, sub_self _⟩
  have hXs : ∀ n, (X n).Pairwise fun a b => 1 - 1/((n : ℝ) + 1) ≤ dist a b := fun n => by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have : 1 - 1/((n : ℝ) + 1) ≤ dist a b := hsep n ha hb fun h => hne (by rw [h])
    rwa [dist_sub_right]
  have hX12 : ∀ n, ∀ y ∈ X n, ‖y‖ ≤ r + 3 + n →
      12 ≤ {z ∈ X n | z ≠ y ∧ dist z y ≤ 1 + 1/((n : ℝ) + 1)}.encard := fun n => by
    rintro _ ⟨y, hy, rfl⟩ hn
    refine (h12 n y hy (by rwa [dist_eq_norm])).trans ?_
    rw [← (sub_left_injective (b := x n)).encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨z, ⟨hz, hne, hd⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h => hne (sub_left_injective h), by rwa [dist_sub_right]⟩
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hY := ulim_separated h𝒰 hδ hXs
  have hY0 : 0 ∈ ulim 𝒰 X := ulim_zero hX0
  have hst := hH (ulim 𝒰 X) ⟨0, hY0⟩ hY fun y hy => ulim_contacts hK h𝒰 hδ hXs hL hX12 hy
  obtain ⟨σ, g, hσ, -, hB⟩ := barlow_of_stars hY hst hY0
  simp only [sub_zero] at hB
  obtain ⟨n, w, hw0, hinj, hw, hcov⟩ := (ulim_match (R := r + 1/2) h𝒰 hδ hXs hX0
    (lt_min h0 (by norm_num : (0 : ℝ) < 1/4))).exists
  obtain ⟨A, f, hc⟩ := chart_of_match (S := S n) (x := x n) (ε := ε) hr hσ hB hw0 hY0 hinj
    (fun y hy => by
      obtain ⟨⟨s, hs, he⟩, hd⟩ := hw y hy
      refine ⟨?_, hd⟩
      rw [← he]
      simpa using hs)
    (fun s hs hd => hcov ⟨⟨s, hs, rfl⟩, by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]; linarith⟩)
  exact hno n ⟨σ, g, A, f, hc⟩

/-- Existence of charts. If all sites near `x` have twelve near neighbours, there is a chart at `x`
with prescribed radius and tolerance. -/
theorem fixed_charts (twelve : Hales12) (kiss : Kiss12) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) : ∃ L δ₀ : ℝ, r + 2 < L ∧ 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S : Set Point,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → ∀ x ∈ S,
        (∀ y ∈ S, dist y x ≤ L → 12 ≤ {z | z ∈ S ∧ z ≠ y ∧ dist y z ≤ 1 + δ}.ncard) →
          ∃ σ g A f, IsChart S x r ε σ g A f := by
  obtain ⟨L, hL, δ₀, hδ₀, h⟩ := fixed_charts_near twelve kiss hr hε
  refine ⟨L, δ₀, hL, hδ₀, fun δ _ hδ S hS x hx h12 => h S x hx ?_ fun y hy hd => ?_⟩
  · intro a ha b hb hne
    have := hS a ha b hb hne
    linarith
  · have h1 : ((12 : ℕ) : ℕ∞) ≤ {z | z ∈ S ∧ z ≠ y ∧ dist y z ≤ 1 + δ}.encard :=
      (Nat.cast_le.mpr (h12 y hy hd)).trans (ncard_le_encard _)
    refine h1.trans (encard_le_encard ?_)
    rintro z ⟨h2, h3, h4⟩
    exact ⟨h2, h3, by rw [dist_comm]; linarith⟩

end Crystal.Geo
