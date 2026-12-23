-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.PureSiteValues
public import Crystal.Tail.IndexTransport
public import Crystal.Patch.ResidualDefs

/-! At a relaxed crystal the total coefficients of the near part and of the dyadic pieces of the
tail cancel on every contact. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular Crystal.Patch

variable {b s P C₀ : ℝ} {W A : ℝ → ℝ} {q : Cr} {z ζ : ℝ × ℝ}

theorem hasDerivAt_line (z ζ : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => z + t • ζ) ζ t := by
  simpa using ((hasDerivAt_id t).smul_const ζ).const_add z

/-- At a relaxed crystal the enthalpy is stationary for every homogeneous change of the
spacings. -/
theorem relaxed_stationary (h : Relx s W A P C₀ q z) (hζ : q = .F → ζ.1 = ζ.2) :
    HasDerivAt (fun t : ℝ => H2 q W P (z + t • ζ)) 0 0 := by
  cases q with
  | H =>
    have h1 : HasFDerivAt (H2 .H W P) (0 : ℝ × ℝ →L[ℝ] ℝ) (z + (0:ℝ) • ζ) := by
      simpa using h.statH rfl
    have h2 := h1.comp_hasDerivAt (0:ℝ) (hasDerivAt_line z ζ 0)
    rwa [zero_apply] at h2
  | F =>
    have h1 : HasDerivAt (fun x => H2 .F W P (x, x)) 0 (z.1 + (0:ℝ) * ζ.1) := by
      simpa using h.statF rfl
    have h2 : HasDerivAt (fun t : ℝ => z.1 + t * ζ.1) ζ.1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const ζ.1).const_add z.1
    have h3 := h1.comp (0:ℝ) h2
    rw [zero_mul] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have h4 : z + t • ζ = (z.1 + t * ζ.1, z.1 + t * ζ.1) := by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [h.diag rfl, hζ rfl]
    simp only [Function.comp_apply, h4]

/-- Along every homogeneous change of the spacings the first variations of the near part and of the
dyadic pieces add up to zero. -/
theorem homogeneous_cancel (hb : 1 < b) (C₀ : ℝ) : ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
    Adm b s W A P → ∀ q z, Relx s W A P C₀ q z → ∀ ζ : ℝ × ℝ, (q = .F → ζ.1 = ζ.2) →
      ∀ (S₀ : ℝ) (S : ℕ → ℝ), HasDerivAt (fun t : ℝ => r0 W P q (z + t • ζ)) S₀ 0 →
        (∀ n, HasDerivAt (fun t : ℝ => rD W q (z + t • ζ) n) (S n) 0) → HasSum S (-S₀) := by
  obtain ⟨_, -, s₁, hs₁, H₁⟩ := r0_near_S hb C₀
  obtain ⟨C, hC, H₂⟩ := rD_bounds hb
  obtain ⟨s₃, hs₃, H₃⟩ := tail_small hb 4 one_pos
  refine ⟨max 125 (max s₁ s₃), by positivity, fun s hs W A P h q z hR ζ hζ S₀ S h0 hS => ?_⟩
  have k0 : 125 ≤ s := (le_max_left _ _).trans hs
  have k1 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have k3 : s₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hz := (H₁ s k1 W A P h q z hR).1
  -- an interval of parameters inside the box
  have hopen : IsOpen {t : ℝ | z + t • ζ ∈ box b s} :=
    isOpen_ball.preimage (by fun_prop : Continuous fun t : ℝ => z + t • ζ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hz)
  have h00 : (0:ℝ) ∈ ball (0:ℝ) δ := mem_ball_self hδ
  have hD : ∀ n t, t ∈ ball (0:ℝ) δ → HasDerivAt (fun t : ℝ => rD W q (z + t • ζ) n)
      (fderiv ℝ (fun y => rD W q y n) (z + t • ζ) ζ) t ∧
      ‖fderiv ℝ (fun y => rD W q y n) (z + t • ζ) ζ‖ ≤ C*‖ζ‖*(dy n^4*mD A s n) :=
    fun n t ht => by
      obtain ⟨-, h1, h2⟩ := H₂ s (by linarith) W A P h q n _ (box_near hb k0 (hball ht))
      have h3 := HasFDerivAt.comp_hasDerivAt (l := fun y => rD W q y n) t h1.hasFDerivAt
        (hasDerivAt_line z ζ t)
      refine ⟨h3, ?_⟩
      calc _ ≤ ‖fderiv ℝ (fun y => rD W q y n) (z + t • ζ)‖*‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C*dy n^4*mD A s n*‖ζ‖ := by gcongr
        _ = _ := by ring
  have hsum := (H₃ s k3 W A P h).1.mul_left (C*‖ζ‖)
  have hE : ∀ n, fderiv ℝ (fun y => rD W q y n) (z + (0:ℝ) • ζ) ζ = S n := fun n =>
    (hD n 0 h00).1.unique (hS n)
  -- the series of the derivatives
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n (t : ℝ) => rD W q (z + t • ζ) n) hsum
    isOpen_ball (convex_ball (0:ℝ) δ).isPreconnected (fun n t ht => (hD n t ht).1)
    (fun n t ht => (hD n t ht).2) h00 (pure_split hb k0 h (hball h00)).summable h00
  simp only [hE] at hd
  -- the sum of the series
  have hv : HasDerivAt (fun t : ℝ => H2 q W P (z + t • ζ) - (6*W 1 + 3*W √2 + P/√2)
      - r0 W P q (z + t • ζ)) (0 - S₀) 0 := ((relaxed_stationary hR hζ).sub_const _).sub h0
  have he : (fun t : ℝ => ∑' n, rD W q (z + t • ζ) n) =ᶠ[𝓝 0] fun t : ℝ =>
      H2 q W P (z + t • ζ) - (6*W 1 + 3*W √2 + P/√2) - r0 W P q (z + t • ζ) := by
    filter_upwards [isOpen_ball.mem_nhds h00] with t ht
    exact (pure_split hb k0 h (hball ht)).tsum_eq
  have hval := hd.unique (hv.congr_of_eventuallyEq he)
  have hs' : Summable S := Summable.of_norm_bounded hsum fun n => by
    rw [← hE n]; exact (hD n 0 h00).2
  rw [zero_sub] at hval
  rw [← hval]
  exact hs'.hasSum

/-- At a relaxed crystal the total coefficients of the near part and of the dyadic pieces of the
tail cancel on every contact. This holds for all coefficients of the first variations, whatever
their supports and bounds are. -/
theorem cancel {b : ℝ} (hb : 1 < b) (C₀ : ℝ) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      ∀ (m₀ : ℕ) (K₀ : ℝ) (a₀ : Ix → Ix → Ix → ℝ) (m : ℕ → ℕ) (K : ℕ → ℝ)
        (a : ℕ → Ix → Ix → Ix → ℝ),
        Variation q z m₀ K₀ (r0 W P q) a₀ →
        (∀ n, Variation q z (m n) (K n) (fun y => rD W q y n) (a n)) →
        ∀ k l, dsq3 q k l = 3 →
          HasSum (fun n => alph q (m n) (a n) k l) (-alph q m₀ a₀ k l) := by
  obtain ⟨s₀, hs₀, H⟩ := homogeneous_cancel hb C₀
  refine ⟨s₀, hs₀, fun s hs W A P h q z hR m₀ K₀ a₀ m K a h0 hn k l hkl => ?_⟩
  cases q with
  | F =>
    have h1 := H s hs W A P h .F z hR (1,1) (fun _ => rfl) _ _ (h0.hom (1,1) fun _ => rfl)
      fun n => (hn n).hom (1,1) fun _ => rfl
    have h2 : ∀ k l : Ix, lengthChange (1,1) k l = 1 := fun k l => by
      unfold lengthChange; split_ifs <;> rfl
    simp only [h2, mul_one, h0.coef.sum_cubic hkl, fun n => (hn n).coef.sum_cubic hkl] at h1
    have h3 := h1.mul_left (1/12)
    refine (by ring : -alph .F m₀ a₀ k l = 1/12*-(12*alph .F m₀ a₀ k l)) ▸ ?_
    refine h3.congr_fun fun n => ?_
    ring
  | H =>
    by_cases hl : k.2.2 = l.2.2
    · have h1 := H s hs W A P h .H z hR (1,0) (fun h => by cases h) _ _
        (h0.hom (1,0) fun h => by cases h) fun n => (hn n).hom (1,0) fun h => by cases h
      have h2 : dsq3 .H 0 (0,0,1) = 3 := by decide
      simp only [lengthChange, h0.coef.sum_hex (1,0) hkl hl h2 (by decide),
        fun n => (hn n).coef.sum_hex (1,0) hkl hl h2 (by decide), mul_one, mul_zero, add_zero] at h1
      have h3 := h1.mul_left (1/6)
      refine (by ring : -alph .H m₀ a₀ k l = 1/6*-(6*alph .H m₀ a₀ k l)) ▸ ?_
      refine h3.congr_fun fun n => ?_
      ring
    · have h1 := H s hs W A P h .H z hR (0,1) (fun h => by cases h) _ _
        (h0.hom (0,1) fun h => by cases h) fun n => (hn n).hom (0,1) fun h => by cases h
      have h2 : dsq3 .H 0 (1,0,0) = 3 := by decide
      simp only [lengthChange, h0.coef.sum_hex (0,1) h2 rfl hkl hl,
        fun n => (hn n).coef.sum_hex (0,1) h2 rfl hkl hl, mul_one, mul_zero, zero_add] at h1
      have h3 := h1.mul_left (1/6)
      refine (by ring : -alph .H m₀ a₀ k l = 1/6*-(6*alph .H m₀ a₀ k l)) ▸ ?_
      refine h3.congr_fun fun n => ?_
      ring

end Crystal.Tail
