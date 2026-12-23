-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.EnergyPotential
public import Crystal.Patch.EnergyLinear
public import Crystal.Patch.EnergyVolume
public import Crystal.Patch.EnergySite

/-! The energies and Voronoi volumes at the regular sites are their residuals, up to the length
errors of the contacts at the boundary of the regular part. -/

@[expose] public section
noncomputable section
open Real Set Metric MeasureTheory
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-- Opposite vertices of an octahedron at a regular site have distance at least `1.3`. -/
theorem opposite_far {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) {S : Finset E3} (hS : S ∈ cellsAt Z x) (h4 : ¬ S.card = 4) {y z : E3}
    (hy : y ∈ S) (hz : z ∈ S) (hne : y ≠ z) (hc : ¬ Ct Z y z) : 1.3 ≤ dist y z := by
  obtain ⟨T, hT, h0, rfl⟩ := exists_ideal hZ h hr hε hS
  have hdom := ideal_dom h.word hr hT h0
  have hT' : idOct a T := by
    refine hT.resolve_left fun h5 => h4 ?_
    rw [h.card_image hdom, h5.1]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  rw [h.contact_iff hε (hdom i hi) (hdom k hk)] at hc
  have h6 := (((ideal_oct h.word 0).2 T hT' h0).2.2 i hi k hk (fun h7 => hne (by rw [h7])) hc).1
  have h7 := abs_le.1 (h.abs_dist_sub_le hε (hdom i hi) (hdom k hk))
  rw [dq_oct h6] at h7
  have h8 : (1.4:ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The partner energies at a regular site are small. -/
theorem dg_small {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) {W : ℝ → ℝ} {ω : ℝ} (hω : 0 ≤ ω) (hW : ∀ t ≥ (1.3:ℝ), |W t| ≤ ω)
    {S : Finset E3} (hS : S ∈ cellsAt Z x) {y : E3} (hy : y ∈ S) : |dg W Z S y| ≤ ω/2 := by
  unfold dg
  split_ifs with h4
  · rw [abs_zero]; positivity
  · have hO : isOct Z S := by
      rcases ((mem_cellsAt hZ).1 hS).1 with h5 | h5
      · exact absurd h5.1 h4
      · exact h5
    obtain ⟨o, ho, ⟨h5, h6⟩, h7⟩ := oct_partner hO hy (fun z => W (dist y z))
    unfold dd6
    rw [h7, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have := hW _ (opposite_far hZ h hr hε hS h4 hy ho h5.symm h6)
    linarith

theorem dg_sh {Λ : AddSubgroup E3} {Z : Set E3} (hI : Inv Λ Z) (W : ℝ → ℝ) {l : E3} (hl : l ∈ Λ)
    (S : Finset E3) (x : E3) : dg W Z (sh l S) (l + x) = dg W Z S x := by
  unfold dg dd6
  simp only [card_sh, sum_sh, hI.ct hl, dist_add_left, ne_eq, add_right_inj]

/-- The coefficients of the linear terms are balanced and at most the pressure, up to the slope at
the second shell. -/
theorem coef_facts {b s P ω : ℝ} {W A : ℝ → ℝ} (hW : Adm b s W A P) (hP : 0 ≤ P)
    (hω : |deriv W √2| ≤ ω) :
    deriv W 1 + 8*(√2*P/96) + 12*(√2*P/72 + √2*deriv W √2/24) = 0 ∧ |deriv W 1| ≤ P + ω ∧
      |√2*P/96| ≤ P + ω ∧ |√2*P/72 + √2*deriv W √2/24| ≤ P + ω := by
  have h1 := slope_balance hW
  have h2 : (0:ℝ) < √2 := by positivity
  have h3 : √2 < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h4 := abs_le.1 hω
  have h5 : 0 ≤ ω := (abs_nonneg _).trans hω
  have h6 : √2*P ≤ 1.5*P := mul_le_mul_of_nonneg_right h3.le hP
  have h7 : 0 ≤ √2*P := by positivity
  have h8 : √2*deriv W √2 ≤ 1.5*ω := by nlinarith
  have h9 : -(1.5*ω) ≤ √2*deriv W √2 := by nlinarith
  refine ⟨by rw [h1]; ring, ?_, ?_, ?_⟩
  · rw [h1, abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- The energies and Voronoi volumes at regular sites are the residuals, up to the contacts at the
boundary of the regular part. -/
theorem energy_identity {b : ℝ} (hb : 1 < b) :
    ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ Λ Z G D, Cfg Λ Z G D r ε →
        ∑ x ∈ D with x ∈ G, (Res W P Z x + H0 W P) - C*P*Bdry Z G 4 D
            - η*(D.filter (· ∉ G)).card
          ≤ ∑ x ∈ D with x ∈ G, (1/2*∑' y : {y // y ∈ Z ∧ y ≠ x}, W (dist x y)
              + P*volume.real (Cells.Vor Z x)) := by
  obtain ⟨C₁, hC₁, ε₁, hε₁, hε₁', hshare⟩ := chart_share
  obtain ⟨K₂, hK₂, hmix⟩ := mixed_edges
  obtain ⟨K₃, hK₃, hlin⟩ := linear_bound
  obtain ⟨K₄, hK₄, hcount⟩ := mixed_count
  obtain ⟨K₅, hK₅, hbdry⟩ := bdry_le
  refine ⟨8, by norm_num, ε₁, hε₁, K₃ + C₁*K₂, by positivity, fun η hη => ?_⟩
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = η/(K₃*K₅ + K₄) := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hωd]; positivity
  have hωη : ω*(K₃*K₅ + K₄) = η := by rw [hωd]; field_simp
  obtain ⟨s₀, hs₀, hsmall⟩ := second_shell_small hb hω
  refine ⟨s₀, by linarith, fun s hs W A P hW Λ Z G D hcfg => ?_⟩
  obtain ⟨hsl, hfar⟩ := hsmall s hs W A P hW
  have hs4 : 4 ≤ s := hs₀.le.trans hs
  have hP : 0 ≤ P := adm_pressure_nonneg (by linarith) hW
  have hZ := hcfg.sep
  have hR := hcfg.rep
  have hI : Inv Λ Z := Inv.of hR.inv
  have hG : Inv Λ G := Inv.of hcfg.inv
  have hε50 : ε₁ ≤ 1/50 := hε₁'.trans (by norm_num)
  -- the comparison at each site
  have h1 : ∑ x ∈ D with x ∈ G, (1/2*∑' y : {y // y ∈ Z ∧ y ≠ x}, W (dist x y)
        + P*volume.real (Cells.Vor Z x))
      = ∑ x ∈ D with x ∈ G, (Res W P Z x + H0 W P)
        + ∑ x ∈ D with x ∈ G, (1/2*deriv W 1*∑ y ∈ contactsAt Z x, (dist x y - 1)
          + ∑ S ∈ cellsAt Z x, kap W P S*eSum Z (· - 1) S)
        + P*∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, (sv S x - vol S/S.card)
        + ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, (dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨a, φ, hch⟩ := hcfg.cha x (Finset.mem_filter.1 hx).2
    rw [volume_vor hZ hch hε₁']
    exact site_identity hZ (hR.sub (Finset.mem_filter.1 hx).1) hb hs4 hW hch (by norm_num) hε50 _
  -- the linear terms
  obtain ⟨c1, c2, c3, c4⟩ := coef_facts hW hP hsl
  have h2 := abs_le.1 (hlin Λ Z G D 8 ε₁ hcfg (by norm_num) hε50 _ _ _ (P + ω) c1 c2 c3 c4)
  -- the volumes
  have h3 : |∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, (sv S x - vol S/S.card)|
      ≤ C₁*(K₂*Bdry Z G 4 D) := by
    -- only cells at a regular site are estimated
    have h4 := balanced (D := D) hZ hR hG (δ := fun S x => sv S x - vol S/S.card)
      (e := fun S => C₁*eSum Z (fun l => |l - 1|) S)
      (fun l _ S x => by simp only [sv_sh, vol_sh, card_sh])
      (fun S hS => by
        have h5 : (S.card : ℝ) ≠ 0 := by
          rcases hS.card with h | h <;> rw [h] <;> norm_num
        have h6 : S.Nonempty := Finset.card_pos.1 (by rcases hS.card with h | h <;> omega)
        rw [Finset.sum_sub_distrib, sum_sv h6, Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring)
      (fun S hS x hxS hxG => by
        obtain ⟨a, φ, hch⟩ := hcfg.cha x hxG
        exact hshare Z x ε₁ a φ hZ hch le_rfl S ((mem_cellsAt hZ).2 ⟨hS, hxS⟩))
    refine h4.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (hmix Λ Z G D hZ hR hG) hC₁.le
    refine le_trans (le_of_eq ?_) h7
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  -- the octahedral partners
  have h4 : |∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x,
      (dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card)| ≤ ω*(K₄*(D.filter (· ∉ G)).card) := by
    have h5 := balanced (D := D) hZ hR hG
      (δ := fun S x => dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card) (e := fun _ => ω)
      (fun l hl S x => by simp only [dg_sh hI W hl, sum_sh, card_sh])
      (fun S hS => by
        have h5 : (S.card : ℝ) ≠ 0 := by
          rcases hS.card with h | h <;> rw [h] <;> norm_num
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring)
      (fun S hS x hxS hxG => by
        obtain ⟨a, φ, hch⟩ := hcfg.cha x hxG
        have hSx : S ∈ cellsAt Z x := (mem_cellsAt hZ).2 ⟨hS, hxS⟩
        have k1 : ∀ y ∈ S, |dg W Z S y| ≤ ω/2 := fun y hy =>
          dg_small hZ hch (by norm_num) hε50 hω.le hfar hSx hy
        have k2 : (0:ℝ) < S.card := by
          rcases hS.card with h | h <;> rw [h] <;> norm_num
        have k3 : |(∑ y ∈ S, dg W Z S y)/S.card| ≤ ω/2 := by
          rw [abs_div, abs_of_pos k2, div_le_iff₀ k2]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ k1).trans ?_)
          rw [nsmul_eq_mul, mul_comm]
        have k4 := abs_le.1 (k1 x hxS)
        have k5 := abs_le.1 k3
        rw [abs_le]; constructor <;> linarith)
    refine h5.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (hcount Λ Z G D hZ hR hG) hω.le
    refine le_trans (le_of_eq ?_) h7
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  have h5 := (abs_le.1 h3).1
  have h6 := (abs_le.1 h4).1
  have h7 := hbdry Λ Z G D hZ hR hG
  have h8 := mul_le_mul_of_nonneg_left h5 hP
  have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ K₃*ω)
  have h10 : η*((D.filter (· ∉ G)).card : ℝ)
      = K₃*ω*(K₅*(D.filter (· ∉ G)).card) + ω*(K₄*(D.filter (· ∉ G)).card) := by
    rw [← hωη]; ring
  have h11 := h2.1
  rw [h1, h10]
  simp only [kap]
  have e1 : K₃*(P + ω)*Bdry Z G 4 D = K₃*P*Bdry Z G 4 D + K₃*ω*Bdry Z G 4 D := by ring
  have e2 : (K₃ + C₁*K₂)*P*Bdry Z G 4 D = K₃*P*Bdry Z G 4 D + P*(C₁*(K₂*Bdry Z G 4 D)) := by ring
  rw [e1] at h11
  rw [e2]
  linarith

end Crystal.Patch
