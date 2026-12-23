-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Relaxation

/-!
# Continuity of the relaxed Gaussian spacing

A minimizer with quadratic growth in a box that shrinks with the parameter depends continuously on
the parameter. For the Gaussian the cubic enthalpy is jointly continuous in the exponent and the
spacing, because a change of the exponent is a change of the unit of length.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set Filter Topology Metric

/-- Minimizers with quadratic growth in the box of radius `c / s`, which stay in the inner half of
the box, are continuous in `s`. -/
theorem argmin_continuous {f : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {s₀ c k : ℝ} (_ : 0 < s₀) (hc : 0 < c)
    (hc' : c ≤ s₀/4) (hk : 0 < k)
    (hf : ContinuousOn (Function.uncurry f) (Ici s₀ ×ˢ Icc (3/4) (5/4)))
    (near : ∀ s ≥ s₀, |z s - 1| ≤ c/(2*s))
    (low : ∀ s ≥ s₀, ∀ x, |x-1| ≤ c/s → f s (z s) + k*s^2*(x - z s)^2 ≤ f s x) :
    ContinuousOn z (Ici s₀) := by
  intro s₁ hs₁
  have hs₁' : s₀ ≤ s₁ := hs₁
  have p1 : 0 < s₁ := by linarith
  have inside (s : ℝ) (hs : s₀ ≤ s) : z s ∈ Icc (3/4:ℝ) (5/4) := by
    have q1 : 0 < s := by linarith
    have q2 : c/(2*s) ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have q3 := abs_le.1 ((near s hs).trans q2)
    constructor <;> linarith [q3.1, q3.2]
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hη : 0 < k*s₁^2*ε^2/2 := by positivity
  obtain ⟨v, hv, close⟩ := isCompact_Icc.mem_uniformity_of_prod hf hs₁ (dist_mem_uniformity hη)
  have e1 : ∀ᶠ s in 𝓝[Ici s₀] s₁, s ∈ Ioo (s₁/2) (2*s₁) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hv, e1, self_mem_nhdsWithin] with s h1 h2 h3
  have h3' : s₀ ≤ s := h3
  have p2 : 0 < s := by linarith
  have a1 : |z s - 1| ≤ c/s₁ := by
    refine (near s h3').trans ?_
    rw [div_le_div_iff_of_pos_left hc (by positivity) p1]
    linarith [h2.1]
  have a2 : |z s₁ - 1| ≤ c/s := by
    refine (near s₁ hs₁').trans ?_
    rw [div_le_div_iff_of_pos_left hc (by positivity) p2]
    linarith [h2.2]
  have b1 := low s₁ hs₁' (z s) a1
  have b2 := low s h3' (z s₁) a2
  have b3 : 0 ≤ k*s^2*(z s₁ - z s)^2 := by positivity
  have d1 : dist (f s (z s)) (f s₁ (z s)) < k*s₁^2*ε^2/2 := close s h1 _ (inside s h3')
  have d2 : dist (f s (z s₁)) (f s₁ (z s₁)) < k*s₁^2*ε^2/2 := close s h1 _ (inside s₁ hs₁')
  rw [Real.dist_eq, abs_lt] at d1 d2
  have b4 : k*s₁^2*(z s - z s₁)^2 < k*s₁^2*ε^2 := by linarith [d1.1, d2.2]
  have b5 : (z s - z s₁)^2 < ε^2 := lt_of_mul_lt_mul_left b4 (by positivity)
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq b5 hε.le

/-! ### The repulsive models -/

/-- The normalized model without attraction, with exponent ratio two. -/
def repulsive (gaussian : Bool) (s zF z₁ z₂ : ℝ) : Model where
  b := 2
  s := s
  u := 0
  gaussian := gaussian
  zF := zF
  z₁ := z₁
  z₂ := z₂

theorem repulsive_allowed (g : Bool) {s : ℝ} (hs : 4 < s) (zF z₁ z₂ : ℝ) :
    (repulsive g s zF z₁ z₂).allowed := by
  refine ⟨show (1:ℝ) < 2 by norm_num, hs, fun _ => ⟨le_rfl, ?_⟩⟩
  simp only [repulsive]
  positivity

/-- A change of the exponent of the Gaussian is a change of the unit of length. -/
theorem gaussian_site {s z : ℝ} (hs : 0 < s) (zF z₁ z₂ : ℝ) :
    siteEnergy (repulsive true s zF z₁ z₂).W (fcc z) =
      Real.exp (s-5)*siteEnergy (repulsive true 5 1 1 1).W (fcc (√(s/5)*z)) := by
  have rel : Dilate.relates (repulsive true s zF z₁ z₂).W (repulsive true 5 1 1 1).W (√(s/5))
      (Real.exp (5-s)) := by
    intro r _
    simp only [Model.W, repulsive, ite_true]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_add]
    congr 1
    ring
  rw [Dilate.fcc_site (by positivity) rel, ← mul_assoc, ← Real.exp_add,
    show s-5+(5-s) = 0 by ring, Real.exp_zero, one_mul]

/-- The cubic site sum of the Gaussian is continuous in the spacing. -/
theorem gaussian_continuous :
    ContinuousOn (fun z => siteEnergy (repulsive true 5 1 1 1).W (fcc z)) (Ici (1/2)) := by
  have value := Series.continuous (repulsive_allowed true (s := 5) (by norm_num) 1 1 1)
    (show (0:ℝ) < 1/2 by norm_num) (Cubic.sites zero_lt_one) (D := Ici (1/2:ℝ))
    (f := fun z x => z*‖x‖) (fun _ => continuousOn_id.mul continuousOn_const)
    (fun _ hz y => mul_le_mul_of_nonneg_right hz (norm_nonneg y))
  exact value.congr fun z hz => Series.fccValue _ (lt_of_lt_of_le (by norm_num) hz)

/-- The cubic enthalpy of the Gaussian is jointly continuous in the exponent and the spacing. -/
theorem gaussian_enthalpy_continuous :
    ContinuousOn (Function.uncurry fun s z => (repulsive true s 1 1 1).HF z)
      (Ici 5 ×ˢ Icc (3/4) (5/4)) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => Real.exp (x.1-5)*
      siteEnergy (repulsive true 5 1 1 1).W (fcc (√(x.1/5)*x.2))) (Ici 5 ×ˢ Icc (3/4) (5/4)) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine gaussian_continuous.comp (f := fun x : ℝ × ℝ => √(x.1/5)*x.2) (by fun_prop) ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have h2 : (5:ℝ) ≤ s := hs
    have h3 : 1 ≤ √(s/5) := by
      rw [Real.one_le_sqrt]
      linarith
    change 1/2 ≤ √(s/5)*z
    nlinarith [hz.1]
  have h2 : ContinuousOn (fun x : ℝ × ℝ => (repulsive true x.1 1 1 1).P*(x.2^3/√2))
      (Ici 5 ×ˢ Icc (3/4) (5/4)) := by
    simp only [Model.P, repulsive, ite_true]
    fun_prop
  refine (h1.add h2).congr ?_
  rintro ⟨s, z⟩ ⟨hs, -⟩
  have h3 : (5:ℝ) ≤ s := hs
  change (repulsive true s 1 1 1).HF z = _
  rw [Model.HF, gaussian_site (by linarith)]
  rfl

end Crystal.Main
