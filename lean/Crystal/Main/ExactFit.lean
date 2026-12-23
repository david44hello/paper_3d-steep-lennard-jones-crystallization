-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.ExactFitTypes
public import Crystal.Main.ExactFitWalk
public import Crystal.Paths.Inputs
public import Crystal.Branch.PeriodicCrystals

/-!
# Patches without strain are patches of the relaxed crystal

All sites near `x` have one type, so each of them is the centre of a chart without strain onto the
relaxed crystal of this type, and these charts fit together.
-/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Main
open Filter Topology
open Crystal.Branch (Ix Cr hcpH pt off range_pt_H range_pt_F)
open Crystal.Regular (q3)
open Crystal.Paths (dsq3 Step)

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model} {x : Point}

/-- Sites joined to `x` by contacts that approach it have the type of `x`. -/
theorem same_type (hc : C.valid) (h : K.valid C U) (hs : ∀ q, Step q (1,1)) {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ K.Z.sites) (good : ∀ y ∈ K.Z.sites, dist y x ≤ R + 2 → y ∈ K.G ∧
      ∀ w ∈ K.nbr y, K.cubic w = K.cubic y) (N : ℕ) :
    ∀ y ∈ K.Z.sites, dist y x ≤ R → dist y x < 1 + N * (2/25) → K.cubic y = K.cubic x := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  have pure : ∀ y ∈ K.Z.sites, dist y x ≤ R → ∃ a φ, Regular.Chart K.Z.sites y C.collar C.ε a φ ∧
      (∀ j, |j| ≤ 2 → a j = off (kind (K.cubic y)) j) ∧
      ∀ w, w ∈ K.nbr y ↔ Regular.Ct K.Z.sites y w := by
    intro y hy hd
    have hG := good y hy (by linarith)
    obtain ⟨a, φ, c, ha⟩ := pure_word hc h hG.1 fun w hw => by
      obtain ⟨h1, -, h3⟩ := (h.2.2.2.2.2.2.2.2.1 y hy w).mp hw
      refine ⟨(good w h1 ?_).1, hG.2 w hw⟩
      have h4 := hc.2.1
      have h5 := hc.2.2.1
      have : dist y w ≤ 2 := by
        by_contra hn
        push Not at hn
        nlinarith
      linarith [dist_triangle_left w x y]
    exact ⟨a, φ, c, ha, nbr_iff hc h hG.1 c (by linarith) (by linarith)⟩
  have base : ∀ y ∈ K.Z.sites, dist y x < 1.05 → K.cubic y = K.cubic x := by
    intro y hy hd
    by_cases e : y = x
    · rw [e]
    · obtain ⟨-, -, -, -, hn⟩ := pure x hx (by rw [dist_self]; exact hR)
      refine (good x hx (by rw [dist_self]; linarith)).2 y ((hn y).mpr ⟨hx, hy, Ne.symm e, ?_⟩)
      rw [dist_comm]
      linarith
  induction N with
  | zero => exact fun y hy _ hd => base y hy (by norm_num at hd ⊢; linarith)
  | succ N ih =>
    intro y hy hR' hd
    rcases lt_or_ge (dist y x) 1.05 with h1 | h1
    · exact base y hy h1
    obtain ⟨a, φ, c, ha, hn⟩ := pure y hy hR'
    obtain ⟨g, hg⟩ := c.near
    have a0 : a ((0 : Ix).2.2) = off (kind (K.cubic y)) ((0 : Ix).2.2) := ha 0 (by norm_num)
    have d0 := hg 0 (by rw [Regular.q3_self]; push_cast; positivity)
    rw [c.base, bar_eq_pt _ a0] at d0
    have t0 := dist_triangle (g x) (pt (kind (K.cubic y)) (1,1) 0) (g y)
    have t1 := dist_triangle (g x) (g y) (pt (kind (K.cubic y)) (1,1) 0)
    rw [g.dist_eq, dist_comm x y] at t0 t1
    rw [dist_comm _ (g y)] at t0
    obtain ⟨k, hk, hkd⟩ := hs (kind (K.cubic y)) 0 (g x) (by linarith)
    have hk3 : dsq3 (kind (K.cubic y)) 0 k = 3 := by
      rcases Paths.mem_star_iff.mp hk with e | e
      · rw [e] at hkd; linarith
      · exact e
    have hak := ha _ (layer_le_two (hk3.le.trans (by norm_num)))
    have hq : q3 a 0 k = 3 := by rw [q3_eq_dsq3 a0 hak]; exact hk3
    have hdom : (q3 a 0 k : ℝ) ≤ 3*C.collar^2 := by rw [hq]; push_cast; nlinarith
    have dk := hg k hdom
    rw [bar_eq_pt _ hak] at dk
    have t2 := dist_triangle_right (g x) (g (φ k)) (pt (kind (K.cubic y)) (1,1) k)
    rw [g.dist_eq, dist_comm x] at t2
    have hct := (c.contacts_bijOn (by linarith) (by linarith) (i := 0)
      (by rw [Regular.q3_self]; push_cast; positivity)).mapsTo hq
    rw [c.base] at hct
    push_cast at hd
    rw [← (good y hy (by linarith)).2 _ ((hn _).mpr hct)]
    exact ih _ hct.2.1 (by linarith) (by linarith)

/-- The sites of the relaxed crystals near the origin are close to those of the unit crystals. -/
theorem pt_near {t : ℝ} (ht : 0 < t) : ∃ κ > 0, ∀ (q : Cr) (z : ℝ × ℝ), |z.1 - 1| ≤ κ →
    |z.2 - 1| ≤ κ → ∀ k, dsq3 q 0 k ≤ 12 → dist (pt q (1,1) k) (pt q z k) ≤ t := by
  have key : ∀ q : Cr, ∀ᶠ z : ℝ × ℝ in 𝓝 (1,1),
      ∀ k ∈ Finset.Icc (-4:ℤ) 4 ×ˢ Finset.Icc (-4:ℤ) 4 ×ˢ Finset.Icc (-2:ℤ) 2,
        dist (pt q z k) (pt q (1,1) k) < t := by
    intro q
    rw [Finset.eventually_all]
    intro k _
    have cont : Continuous fun z : ℝ × ℝ => pt q z k := by
      unfold pt hcpH
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact Metric.tendsto_nhds.mp cont.continuousAt t ht
  obtain ⟨κ, hκ, near⟩ := Metric.eventually_nhds_iff.mp ((key .F).and (key .H))
  refine ⟨κ/2, by positivity, fun q z h1 h2 k hk => ?_⟩
  have hz : dist z (1,1) < κ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have hbox : k ∈ Finset.Icc (-4:ℤ) 4 ×ˢ Finset.Icc (-4:ℤ) 4 ×ˢ Finset.Icc (-2:ℤ) 2 := by
    have e1 := Paths.four_planar q 0 k
    have e2 := Paths.four_planar' q 0 k
    have e3 := Paths.off_sub_le q 0 k.2.2
    have e4 := layer_le_two hk
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at e1 e2 e3
    generalize off q k.2.2 - off q 0 = e at *
    have f1 : (3*k.1 + e)^2 ≤ 48 := by
      nlinarith [sq_nonneg (2*k.2.1 + k.1 + e), sq_nonneg k.2.2]
    have f2 : (3*k.2.1 + e)^2 ≤ 48 := by
      nlinarith [sq_nonneg (2*k.1 + k.2.1 + e), sq_nonneg k.2.2]
    have g1 : |3*k.1 + e| ≤ 6 := by
      by_contra hn
      have : 7 ≤ |3*k.1 + e| := by omega
      nlinarith [sq_abs (3*k.1 + e)]
    have g2 : |3*k.2.1 + e| ≤ 6 := by
      by_contra hn
      have : 7 ≤ |3*k.2.1 + e| := by omega
      nlinarith [sq_abs (3*k.2.1 + e)]
    have e5 := abs_le.mp (e3.trans e4)
    rw [abs_le] at g1 g2 e4
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  rw [dist_comm]
  cases q
  · exact ((near hz).1 k hbox).le
  · exact ((near hz).2 k hbox).le

/-- The relaxed crystal of a type is a rigid copy of the crystal in label form. -/
theorem basic_range (hF : 0 ≤ A.zF) (cubic : Bool) :
    ∃ f : Point ≃ᵢ Point,
      f '' Patches.basic A cubic = range (pt (kind cubic) (lengths A cubic)) := by
  cases cubic
  · refine ⟨IsometryEquiv.refl Point, ?_⟩
    change id '' hcp A.z₁ (Model.layer A.z₁ A.z₂) = range (pt .H (A.z₁, A.z₂))
    rw [image_id, range_pt_H]
    rfl
  · obtain ⟨f, hf⟩ := range_pt_F hF
    refine ⟨f.symm, ?_⟩
    change f.symm '' fcc A.zF = range (pt .F (A.zF, A.zF))
    rw [← hf, image_image]
    simp

/-- Patches without strain are patches of the relaxed crystal. -/
theorem exists_finiteFit : ∃ ε₀ > 0, ∃ s₀ : ℝ, ∀ C : Charts, C.valid → C.ε ≤ ε₀ →
    ∀ A : Model, A.allowed → s₀ ≤ A.s → A.relaxed C.box → Patches.finiteFit C A := by
  obtain ⟨τ, κ, CS, CI, hτ, hτ', hκ, hκ', hCS, -, hin, hext⟩ := Paths.inputs
  obtain ⟨κ₂, hκ₂, hnear⟩ := pt_near (half_pos hτ)
  have hm : 0 < min κ κ₂ := lt_min hκ hκ₂
  refine ⟨τ/2, half_pos hτ, 1/min κ κ₂, fun C hc hε A ha hs hr U K h x hx good => ?_⟩
  have hs0 : 0 < A.s := by linarith [ha.2.1]
  have hbox : C.box / A.s ≤ min κ κ₂ := by
    rw [div_le_iff₀ hs0]
    rw [div_le_iff₀ hm] at hs
    linarith [hc.2.2.2.2.2.2.2.2.2.1]
  have hL : 4 ≤ C.L := hc.2.2.2.2.1
  have hR := Patches.reach_pos A
  obtain ⟨hF, hz1, hz2, -, -⟩ := hr
  have adz : ∀ cubic, |(lengths A cubic).1 - 1| ≤ min κ κ₂ ∧
      |(lengths A cubic).2 - 1| ≤ min κ κ₂ := by
    intro cubic
    cases cubic
    · exact ⟨hz1.trans hbox, hz2.trans hbox⟩
    · exact ⟨hF.trans hbox, hF.trans hbox⟩
  obtain ⟨b1, b2⟩ := adz (K.cubic x)
  have hadz : Paths.Adz (kind (K.cubic x)) κ (lengths A (K.cubic x)) := by
    refine ⟨b1.trans (min_le_left _ _), b2.trans (min_le_left _ _), fun hk => ?_⟩
    cases hq : K.cubic x
    · rw [hq] at hk; exact absurd hk (by simp [kind])
    · rfl
  have hadz' : Paths.Adz (kind (K.cubic x)) (1/1000) (lengths A (K.cubic x)) :=
    ⟨hadz.1.trans hκ', hadz.2.1.trans hκ', hadz.2.2⟩
  obtain ⟨rig, -, step⟩ := hin _ _ hadz
  have ctx : Paths.Ctx (kind (K.cubic x)) (lengths A (K.cubic x)) τ CS :=
    ⟨hadz', hτ.le, hτ', hCS, rig, hext _⟩
  have bounds := Paths.adz_bounds hadz'
  have p2 : 0 ≤ (lengths A (K.cubic x)).2 := by linarith [(abs_le.mp hadz'.2.1).1]
  have types : ∀ y ∈ K.Z.sites, dist y x ≤ 8*Patches.reach A + 5 → K.cubic y = K.cubic x := by
    intro y hy hd
    obtain ⟨N, hN⟩ := exists_nat_gt (25/2 * dist y x)
    exact same_type hc h (fun q => (hin q (1,1) (Paths.adz_one q hκ.le)).2.2)
      (by positivity) hx (fun w hw hwd => by
        obtain ⟨e1, e2⟩ := good w hw (by linarith)
        exact ⟨e1, fun v hv => (e2 v hv).1.symm⟩) N y hy hd (by linarith)
  obtain ⟨g₀, hg₀⟩ := exact_patch ctx step (R := 8*Patches.reach A) (by positivity) hx
    fun y hy hd => by
      have ty := types y hy (by linarith)
      have := goodAt (A := A) (τ := τ) hc h hy hε (fun w hw hwd => by
        have hwx : dist w x ≤ 8*Patches.reach A + 5 := by linarith [dist_triangle w y x]
        obtain ⟨e1, e2⟩ := good w hw (by linarith)
        exact ⟨e1, (types w hw hwx).trans ty.symm, fun v hv => (e2 v hv).2⟩)
        (by rw [ty]; exact bounds.1.le) (by rw [ty]; exact p2)
        (by rw [ty]; exact bounds.2.1.le)
        (by rw [ty]; exact hnear _ _ (b1.trans (min_le_right _ _)) (b2.trans (min_le_right _ _)))
      rwa [ty] at this
  have hF0 : 0 ≤ A.zF := by
    have := (abs_le.mp ((adz true).1.trans ((min_le_left _ _).trans hκ'))).1
    change -(1/1000) ≤ A.zF - 1 at this
    linarith
  obtain ⟨f, hf⟩ := basic_range hF0 (K.cubic x)
  refine ⟨f.trans g₀, fun y hy => ?_⟩
  rw [← hg₀ y hy, ← hf, image_image]
  rfl

end Crystal.Main
