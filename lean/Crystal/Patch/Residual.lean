-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.Defs
public import Crystal.Patch.ResidualCharts
public import Crystal.Patch.ResidualLoss
public import Crystal.Tail.NearSum
public import Crystal.Tail.Cancel
public import Crystal.Tail.TailSum
public import Crystal.Tail.PureSiteValues
public import Crystal.Regular.StackingIdentity

/-! The lower bound for the sum of the residuals over the regular part of a configuration. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {b s r ε L₀ P zF : ℝ} {zH : ℝ × ℝ}
  {W A : ℝ → ℝ}

/-! ### Signs -/

theorem wall_nonneg (Z G : Set E3) (D : Finset E3) : 0 ≤ Mcount Z G D := by
  unfold Mcount
  positivity

theorem strain_nonneg (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (D : Finset E3) :
    0 ≤ Qct Z G L₀ zF zH D := by
  unfold Qct
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
  exact finsum_nonneg fun y => finsum_nonneg fun _ => sq_nonneg _

/-! ### The linear terms -/

/-- The coefficients assigned to a contact cancel when the total coefficients of the two pure
crystals do. -/
theorem assigned_cancel {m : ℕ → ℕ} {m₀ : ℕ} {a : ℕ → Cr → Ix → Ix → Ix → ℝ}
    {a₀ : Cr → Ix → Ix → Ix → ℝ}
    (h : ∀ q k l, dsq3 q k l = 3 →
      HasSum (fun n => alph q (m n) (a n q) k l) (-alph q m₀ (a₀ q) k l)) (y y' : E3) :
    HasSum (fun n => assigned Z G L₀ (m n) (a n) y y') (-assigned Z G L₀ m₀ a₀ y y') := by
  unfold assigned abar
  split_ifs
  · simp
  · exact h .H _ _ (by decide)
  · exact h .H _ _ (by decide)
  · exact h .F _ _ (by decide)

/-- The linear terms of the tail are minus the linear terms of the near part. -/
theorem linear_cancel {m : ℕ → ℕ} {m₀ : ℕ} {a : ℕ → Cr → Ix → Ix → Ix → ℝ}
    {a₀ : Cr → Ix → Ix → Ix → ℝ}
    (h : ∀ q k l, dsq3 q k l = 3 →
      HasSum (fun n => alph q (m n) (a n q) k l) (-alph q m₀ (a₀ q) k l)) :
    ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
        ∑' n, assigned Z G L₀ (m n) (a n) y y' * dd Z G L₀ zF zH y y' else 0)
      = -∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
        assigned Z G L₀ m₀ a₀ y y' * dd Z G L₀ zF zH y y' else 0) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← finsum_neg_distrib]
  refine finsum_congr fun y' => ?_
  split_ifs
  · rw [((assigned_cancel h y y').mul_right _).tsum_eq, neg_mul]
  · rw [neg_zero]

/-! ### One site -/

/-- The tail of the residual at a site, compared with the relaxed crystal of its type. -/
theorem site_tail_eq (hb : 1 < b) (hs : 125 ≤ s) (h : Adm b s W A P)
    (hF : ((zF,zF) : ℝ × ℝ) ∈ box b s) (hH : zH ∈ box b s)
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {x : E3} (hx : x ∈ Z) :
    ∑' n, (RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x)
      = Res W P Z x - Res0 W P Z x
        - (gType W P Z zF zH x - H0 W P - atType Z zF zH (r0 W P) x) := by
  have h1 := res_split hZ hx h hb (by linarith)
  have h2 : HasSum (fun n => atType Z zF zH (fun q z => rD W q z n) x)
      (gType W P Z zF zH x - H0 W P - atType Z zF zH (r0 W P) x) := by
    unfold atType gType H0
    split_ifs
    · exact pure_split hb hs h hH
    · exact pure_split hb hs h hF
  exact (h1.sub h2).tsum_eq

/-! ### The sum over the regular part -/

/-- The near part, the tail, the cancellation of the linear terms and the stacking identity add up
to a lower bound for the residuals. -/
theorem residual_sum {m : ℕ → ℕ} {m₀ : ℕ} {a : ℕ → Cr → Ix → Ix → Ix → ℝ}
    {a₀ : Cr → Ix → Ix → Ix → ℝ} {w : E3 → ℤ → ℤ} {near tail stack : ℝ}
    (hb : 1 < b) (hs : 125 ≤ s) (h : Adm b s W A P)
    (hF : ((zF,zF) : ℝ × ℝ) ∈ box b s) (hH : zH ∈ box b s)
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hG : G ⊆ Z)
    (canc : ∀ q k l, dsq3 q k l = 3 →
      HasSum (fun n => alph q (m n) (a n q) k l) (-alph q m₀ (a₀ q) k l))
    (hnear : ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
        assigned Z G L₀ m₀ a₀ y y' * dd Z G L₀ zF zH y y' else 0) + near
      ≤ ∑ x ∈ D with x ∈ G, (Res0 W P Z x - atType Z zF zH (r0 W P) x
          - Sid W (w x) 0 + (if isH Z x then Sid W (off .H) 0 else Sid W (off .F) 0)))
    (htail : |∑ x ∈ D with x ∈ G,
        ∑' n, (RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x)
      - ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
          ∑' n, assigned Z G L₀ (m n) (a n) y y' * dd Z G L₀ zF zH y y' else 0)| ≤ tail)
    (hstack : |∑ x ∈ D with x ∈ G, (Sid W (w x) 0 - (if isH Z x then SH W else SF W))
      + W √6*Mcount Z G D/6| ≤ stack) :
    ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - H0 W P) + near - W √6*Mcount Z G D/6
      - stack - tail ≤ ∑ x ∈ D with x ∈ G, Res W P Z x := by
  rw [linear_cancel canc, Finset.sum_congr rfl fun x hx =>
    site_tail_eq hb hs h hF hH hZ (hG (Finset.mem_filter.1 hx).2)] at htail
  rw [ideal_sum_H, ideal_sum_F] at hnear
  have e1 := (abs_le.1 htail).1
  have e2 := (abs_le.1 hstack).1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hnear e1 e2 ⊢
  linarith

/-- Proposition 4.1 before the wall term is compared with the bulk gap. The number `loss` depends
on the interaction only. -/
theorem residual_bound {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ loss ≥ 0, (W √6/6 + loss ≤ -A √6/12 ∨
            24*(W √6/6 + loss + A √6/12) ≤ |H2 .F W P (zF,zF) - H2 .H W P zH|) ∧
          ∀ Λ Z G D, Cfg Λ Z G D r ε →
            ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - H0 W P) + (1+P)*Qct Z G L₀ zF zH D
                - (W √6/6 + loss)*Mcount Z G D - C*P*Qext Z G D - η*(D.filter (· ∉ G)).card
              ≤ ∑ x ∈ D with x ∈ G, Res W P Z x := by
  obtain ⟨ε₁, hε₁, hε₁', m₀, C, hC, Hnear⟩ := near_sum hb C₀ hL
  obtain ⟨ε₂, hε₂, C₂, -, K, Htail⟩ := tail_sum hb C₀ hL
  refine ⟨6, le_rfl, min ε₁ ε₂, lt_min hε₁ hε₂, C, hC, fun η hη => ?_⟩
  have hη3 : 0 < η/3 := by positivity
  set δ : ℝ := min (1/24) (η/3) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) hη3
  have δ1 : δ ≤ 1/24 := min_le_left _ _
  have δ2 : δ ≤ η/3 := min_le_right _ _
  obtain ⟨s₁, p₁, H₁⟩ := Hnear (η/3) hη3
  obtain ⟨s₂, p₂, H₂⟩ := Htail δ δ0
  obtain ⟨s₃, p₃, H₃⟩ := cancel hb C₀
  obtain ⟨s₄, p₄, H₄⟩ := loss_paid hb C₀ hC
  obtain ⟨_, -, s₅, p₅, H₅⟩ := r0_near_S hb C₀
  obtain ⟨s₆, p₆, H₆⟩ := env_small hb (show 1 < T0 by linarith [T0_lower]) 0
    (show 0 < min 1 (η/1800) by positivity)
  refine ⟨max (max (max s₁ s₂) (max s₃ s₄)) (max (max s₅ s₆) 125), by positivity,
    fun s hs W A P h zF zH hF hH => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, ⟨k5, k6⟩, k7⟩ := hs
  have hs0 : 0 < s := by linarith
  have hP := pressure_nonneg hs0 h
  have hJ : 0 < A √6 := Crystal.Branch.env_pos h (by positivity)
  have hJB : A √6 ≤ A T0 := (abs_W_sqrt_six_le hb hs0 h).2
  have hB := H₆ s k6 W A P h
  rw [pow_zero, one_mul, le_min_iff] at hB
  have hσ := sig_nonneg A s
  obtain ⟨a₀, vF, vH, near⟩ := H₁ s k1 W A P h zF zH hF hH
  obtain ⟨a, uF, uH, tail⟩ := H₂ s k2 W A P h zF zH hF hH
  have canc : ∀ q k l, dsq3 q k l = 3 →
      HasSum (fun n => alph q ⌈C₂*dy n⌉₊ (a n q) k l) (-alph q m₀ (a₀ q) k l) := by
    intro q
    cases q with
    | F => exact H₃ s k3 W A P h .F _ hF m₀ _ (a₀ .F) _ _ (fun n => a n .F) vF uF
    | H => exact H₃ s k3 W A P h .H _ hH m₀ _ (a₀ .H) _ _ (fun n => a n .H) vH uH
  refine ⟨C*sig A s + δ*A √6, by positivity, H₄ s k4 W A P h zF zH hF hH δ δ1, ?_⟩
  intro Λ Z G D hc
  have hε : min ε₁ ε₂ ≤ 1/100 := (min_le_left _ _).trans hε₁'
  choose! w φ chart using hc.cha
  have n1 := near Λ Z G D 6 le_rfl (cfg_mono hc (by norm_num) le_rfl (min_le_left _ _)
    (by linarith)) w φ fun x hx => chart_mono (chart x hx) (by norm_num) le_rfl (min_le_left _ _)
      (by linarith)
  have n2 := tail Λ Z G D 6 le_rfl (cfg_mono hc (by norm_num) le_rfl (min_le_right _ _)
    (by linarith))
  have n3 := stacking_identity hc.sep hc.rep hc.sub hc.inv (fun x hx => chart_mono (chart x hx)
    (by norm_num) (by norm_num) (by linarith) (by linarith)) hb hs0 h
  have n4 := residual_sum (near := 2*(1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D
      - η/3*(D.filter (· ∉ G)).card - C*sig A s*Mcount Z G D) hb k7 h
    (H₅ s k5 W A P h _ _ hF).1 (H₅ s k5 W A P h _ _ hH).1 hc.sep hc.sub canc
    (by linarith) n2 n3
  refine le_trans ?_ n4
  have hQ := strain_nonneg Z G L₀ zF zH D
  have hM := wall_nonneg Z G D
  have hn : (0:ℝ) ≤ (D.filter (· ∉ G)).card := Nat.cast_nonneg _
  have hJ1 : A √6 ≤ 1 := hJB.trans hB.1
  have g1 : δ*A √6 ≤ 1 := by nlinarith
  have g2 : δ*A √6 ≤ η/3 := by nlinarith
  have g3 : δ*A √6*Qct Z G L₀ zF zH D ≤ (1+P)*Qct Z G L₀ zF zH D :=
    mul_le_mul_of_nonneg_right (by linarith) hQ
  have g4 : δ*A √6*(D.filter (· ∉ G)).card ≤ η/3*(D.filter (· ∉ G)).card :=
    mul_le_mul_of_nonneg_right g2 hn
  have g5 : 600*A T0*(D.filter (· ∉ G)).card ≤ η/3*(D.filter (· ∉ G)).card :=
    mul_le_mul_of_nonneg_right (by linarith [hB.2]) hn
  linarith

end Crystal.Patch
