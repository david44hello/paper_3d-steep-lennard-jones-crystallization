-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.Residual
public import Crystal.Patch.BridgeRelax
public import Crystal.Patch.EnergyEdge

/-! Proposition 4.1 with the wall term. Half the bulk gap of the sites of the losing type pays for
the wall contacts whenever the wall coefficient alone does not. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Tail

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {b s r ε P zF : ℝ} {zH : ℝ × ℝ}
  {W A : ℝ → ℝ}

/-! ### Wall contacts and sites of one type -/

/-- Let `p` be one of the two types. Every wall contact has exactly one end of type `p`, so there
are at most twelve wall contacts for each regular site of this type. -/
theorem wall_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Regular.Reps Λ Z D)
    (hGi : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G) (deg : ∀ x ∈ G, {y | Ct Z x y}.ncard ≤ 12)
    {p : E3 → Prop} (hp : ∀ l ∈ Λ, ∀ x, p (l + x) ↔ p x)
    (ht : ∀ x y, (isH Z x ↔ isH Z y) ↔ (p x ↔ p y)) :
    Mcount Z G D ≤ 12*(D.filter fun x => x ∈ G ∧ p x).card := by
  have hJ := invariant_of hGi
  let v : E3 → E3 → ℝ := fun x y => if (x ∈ G ∧ y ∈ G) ∧ p x ∧ ¬ p y then 1 else 0
  have e1 := contact_exchange hZ hR (u := v) fun l hl x y => by
    simp only [v, hJ l hl, hp l hl]
  have e2 : Mcount Z G D = ∑ x ∈ D, ∑ y ∈ contacts hZ x, v x y := by
    have e3 : ∑ x ∈ D, ∑ y ∈ contacts hZ x,
          (if x ∈ G ∧ y ∈ G then (if isH Z x ↔ isH Z y then 0 else 1) else (0:ℝ))
        = ∑ x ∈ D, ∑ y ∈ contacts hZ x, v x y + ∑ x ∈ D, ∑ y ∈ contacts hZ x, v y x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [ht x y, v]
      by_cases hx : x ∈ G <;> by_cases hy : y ∈ G <;> by_cases h1 : p x <;> by_cases h2 : p y <;>
        simp [hx, hy, h1, h2]
    rw [Mcount_eq hZ, e3, ← e1]
    ring
  rw [e2, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ G ∧ p x
  · have h1 : ∑ y ∈ contacts hZ x, v x y ≤ ∑ y ∈ contacts hZ x, (1:ℝ) :=
      Finset.sum_le_sum fun y _ => by simp only [v]; split_ifs <;> norm_num
    have h2 : (contacts hZ x).card ≤ 12 := by
      have h3 := deg x hx.1
      rwa [ncard_eq_toFinset_card _ (contact_count hZ x).1] at h3
    have h4 : ((contacts hZ x).card : ℝ) ≤ 12 := by exact_mod_cast h2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    simp only [hx, and_self, ite_true, mul_one]
    exact h1.trans h4
  · have h1 : ∑ y ∈ contacts hZ x, v x y = 0 := Finset.sum_eq_zero fun y _ => by
      simp only [v]
      exact ite_eq_right fun h => hx ⟨h.1.1, h.2.1⟩
    rw [h1]
    positivity

/-- The bulk gap times the number of wall contacts is at most twelve times the total excess of the
regular sites of the losing type. -/
theorem gap_wall_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Regular.Reps Λ Z D)
    (hGi : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G) (deg : ∀ x ∈ G, {y | Ct Z x y}.ncard ≤ 12) :
    |H2 .F W P (zF,zF) - H2 .H W P zH| * Mcount Z G D ≤ 12*∑ x ∈ D with x ∈ G,
      (gType W P Z zF zH x - min (H2 .F W P (zF,zF)) (H2 .H W P zH)) := by
  have hI := invariant_of hR.inv
  have total : ∀ (p : E3 → Prop) (d : ℝ), ∑ x ∈ D with x ∈ G, (if p x then d else 0)
      = d*(D.filter fun x => x ∈ G ∧ p x).card := fun p d => by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases le_total (H2 .F W P (zF,zF)) (H2 .H W P zH) with h | h
  · have h1 := wall_le hZ hR hGi deg (p := isH Z) (fun l hl x => hI.isH hl x) fun _ _ => Iff.rfl
    have h2 : ∑ x ∈ D with x ∈ G,
        (gType W P Z zF zH x - min (H2 .F W P (zF,zF)) (H2 .H W P zH))
        = (H2 .H W P zH - H2 .F W P (zF,zF))*(D.filter fun x => x ∈ G ∧ isH Z x).card := by
      rw [← total, min_eq_left h]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold gType
      split_ifs <;> ring
    rw [h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)]
  · have h1 := wall_le hZ hR hGi deg (p := fun x => ¬ isH Z x)
      (fun l hl x => not_congr (hI.isH hl x)) fun _ _ => not_iff_not.symm
    have h2 : ∑ x ∈ D with x ∈ G,
        (gType W P Z zF zH x - min (H2 .F W P (zF,zF)) (H2 .H W P zH)) = _ :=
      (Finset.sum_congr rfl fun x _ => by
        by_cases hx : isH Z x <;> simp [gType, hx, min_eq_right h]).trans
        (total (fun x => ¬ isH Z x) (H2 .F W P (zF,zF) - H2 .H W P zH))
    rw [h2, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)]

/-! ### The minimizers in the box -/

/-- For a small box and large `s`, every minimizer of an enthalpy in the box is a relaxed crystal.
The constant depends on `b` only. -/
theorem relaxed_of_min {b : ℝ} (hb : 1 < b) : ∃ c₁ > 0, ∃ C₀ > 0, ∀ c, 0 < c → c ≤ c₁ →
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      (∀ zF ∈ closedBall (1:ℝ) (c/s), IsMinOn (fun x => H2 .F W P (x,x)) (closedBall 1 (c/s)) zF →
        Relx s W A P C₀ .F (zF,zF)) ∧
      ∀ zH ∈ closedBall ((1,1) : ℝ × ℝ) (c/s), IsMinOn (H2 .H W P) (closedBall (1,1) (c/s)) zH →
        Relx s W A P C₀ .H zH := by
  obtain ⟨c₁, hc₁, C, hC, hmain⟩ := box_minimizer hb
  have hcb : 0 < cb b := by
    have : 0 < b := by linarith
    unfold cb
    positivity
  refine ⟨min c₁ (cb b/2), by positivity, C, hC, fun c hc hc' => ?_⟩
  have hc1 : c ≤ cb b/2 := hc'.trans (min_le_right _ _)
  obtain ⟨s₀, h5, hs₀⟩ := hmain c hc (hc'.trans (min_le_left _ _))
  refine ⟨s₀, by linarith, fun s hs W A P adm => ?_⟩
  obtain ⟨⟨z, hz, g1, g2⟩, z', hz', g3⟩ := hs₀ s hs W A P adm
  have hs5 : 5 ≤ s := h5.trans hs
  have hs0 : 0 < s := by linarith
  have hk : 0 < kap b*s^2 := by
    have := kap_pos hb
    positivity
  have hcs : 0 ≤ c/s := by positivity
  have hsub := closedBall_subset_box hb hs0 hc1
  constructor
  · intro zF hF hmin
    have uF : zF = z' := hz'.unique hk hF (hmin (ball_subset_closedBall hz'.1))
    rw [uF]
    refine ⟨?_, fun _ => rfl, ?_, fun h => (by cases h), fun _ => ?_⟩
    · rw [dist_diag]
      exact hz'.2.1
    · have h1 := hz'.le_center hcs hk.le
      have h2 := hz'.2.2.1
      rw [abs_le]
      constructor <;> linarith
    · have h1 := (diag_deriv hb hs5 adm .F (hsub (diag_mem (ball_subset_closedBall hz'.1)))).1
      rwa [g3] at h1
  · intro zH hH hmin
    have uH : zH = z := hz.unique hk hH (hmin (ball_subset_closedBall hz.1))
    rw [uH]
    refine ⟨hz.2.1, fun h => (by cases h), ?_, fun _ => ?_, fun h => (by cases h)⟩
    · have h1 := hz.le_center hcs hk.le
      have h2 := hz.2.2.1
      rw [abs_le]
      constructor <;> linarith
    · have h1 := (H2_C2 hb hs5 adm (hsub (ball_subset_closedBall hz.1)) .H).1
      have h2 : lin (0:ℝ) 0 = 0 := by
        ext <;> simp [lin]
      rwa [g1, g2, h2] at h1

/-! ### Proposition 4.1 -/

/-- Proposition 4.1 for all relaxed crystals, with the wall coefficient `J/12`. -/
theorem residual_wall_bound {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∀ Λ Z G D, Cfg Λ Z G D r ε →
          (D.filter (· ∈ G)).card*(min (H2 .F W P (zF,zF)) (H2 .H W P zH) - H0 W P)
              + 1/2*∑ x ∈ D with x ∈ G,
                  (gType W P Z zF zH x - min (H2 .F W P (zF,zF)) (H2 .H W P zH))
              + 1/12*A √6*Mcount Z G D + (1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D
              - η*(D.filter (· ∉ G)).card
            ≤ ∑ x ∈ D with x ∈ G, Res W P Z x := by
  obtain ⟨r, hr, ε, hε, C, hC, main⟩ := residual_bound hb C₀ hL
  refine ⟨r, hr, min ε (1/50), by positivity, C, hC, fun η hη => ?_⟩
  obtain ⟨s₀, hs₀, H⟩ := main η hη
  refine ⟨s₀, hs₀, fun s hs W A P adm zF zH hF hH Λ Z G D hc => ?_⟩
  obtain ⟨loss, -, split, bound⟩ := H s hs W A P adm zF zH hF hH
  choose! w φ chart using hc.cha
  have hc' : Cfg Λ Z G D r ε := ⟨hc.sep, hc.rep, hc.sub, hc.inv, fun x hx =>
    ⟨w x, φ x, chart_mono (chart x hx) (by linarith) le_rfl (min_le_left _ _)
      (by linarith [min_le_right ε (1/50)])⟩⟩
  have h1 := bound Λ Z G D hc'
  have deg : ∀ x ∈ G, {y | Ct Z x y}.ncard ≤ 12 := fun x hx =>
    (chart_counts (chart x hx) (by linarith) (min_le_right _ _)).1.le
  have h2 := gap_wall_le (W := W) (P := P) (zF := zF) (zH := zH) hc.sep hc.rep hc.inv deg
  have hM := wall_nonneg Z G D
  set g := min (H2 .F W P (zF,zF)) (H2 .H W P zH) with hg
  have h3 : 0 ≤ ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - g) := by
    refine Finset.sum_nonneg fun x _ => sub_nonneg.2 ?_
    unfold gType
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have h4 : ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - H0 W P)
      = ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - g) + (D.filter (· ∈ G)).card*(g - H0 W P) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have wall : (W √6/6 + loss + A √6/12)*Mcount Z G D
      ≤ 1/2*∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - g) := by
    rcases split with sp | sp
    · have := mul_nonpos_of_nonpos_of_nonneg (show W √6/6 + loss + A √6/12 ≤ 0 by linarith) hM
      linarith
    · have := mul_le_mul_of_nonneg_right sp hM
      linarith
  rw [h4] at h1
  linarith

/-- Proposition 4.1 for the minimizers in the relaxation box. The constants depend only on `b` and
on the collar `L₀` of the reference lengths. -/
theorem residual_wall_min {b : ℝ} (hb : 1 < b) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ c₁ > 0, ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ c, 0 < c → c ≤ c₁ → ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀,
      ∀ W A P, Adm b s W A P →
        ∀ zF ∈ closedBall (1:ℝ) (c/s), IsMinOn (fun x => H2 .F W P (x,x)) (closedBall 1 (c/s)) zF →
        ∀ zH ∈ closedBall ((1,1) : ℝ × ℝ) (c/s), IsMinOn (H2 .H W P) (closedBall (1,1) (c/s)) zH →
        ∀ Λ Z G D, Cfg Λ Z G D r ε →
          (D.filter (· ∈ G)).card*(min (H2 .F W P (zF,zF)) (H2 .H W P zH) - H0 W P)
              + 1/2*∑ x ∈ D with x ∈ G,
                  (gType W P Z zF zH x - min (H2 .F W P (zF,zF)) (H2 .H W P zH))
              + 1/12*A √6*Mcount Z G D + (1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D
              - η*(D.filter (· ∉ G)).card
            ≤ ∑ x ∈ D with x ∈ G, Res W P Z x := by
  obtain ⟨c₁, hc₁, C₀, -, small⟩ := relaxed_of_min hb
  obtain ⟨r, hr, ε, hε, C, hC, main⟩ := residual_wall_bound hb C₀ hL
  refine ⟨c₁, hc₁, r, hr, ε, hε, C, hC, fun c hc hc' η hη => ?_⟩
  obtain ⟨s₁, p₁, H₁⟩ := small c hc hc'
  obtain ⟨s₂, p₂, H₂⟩ := main η hη
  refine ⟨max s₁ s₂, by positivity, fun s hs W A P adm zF mF hF zH mH hH => ?_⟩
  obtain ⟨k1, k2⟩ := max_le_iff.1 hs
  obtain ⟨u1, u2⟩ := H₁ s k1 W A P adm
  exact H₂ s k2 W A P adm zF zH (u1 zF mF hF) (u2 zH mH hH)

end Crystal.Patch
