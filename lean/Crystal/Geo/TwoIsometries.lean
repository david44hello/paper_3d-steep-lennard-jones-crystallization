-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Affine maps and isometries that are controlled on a nearly regular tetrahedron. -/

@[expose] public section
noncomputable section
namespace Crystal.Geo
open scoped InnerProductSpace

/-- The four points are pairwise at distance within `1/100` of `1`. -/
def NearTet (v : Fin 4 → E3) : Prop := ∀ a b, a ≠ b → |‖v a - v b‖ - 1| ≤ 1 / 100

/-- Three vectors whose lengths and mutual distances are within `1/100` of `1` satisfy a
quadratic lower bound. -/
theorem quad_lower {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w₁ w₂ w₃ : V}
    (h1 : |‖w₁‖ - 1| ≤ 1 / 100) (h2 : |‖w₂‖ - 1| ≤ 1 / 100) (h3 : |‖w₃‖ - 1| ≤ 1 / 100)
    (h12 : |‖w₁ - w₂‖ - 1| ≤ 1 / 100) (h13 : |‖w₁ - w₃‖ - 1| ≤ 1 / 100)
    (h23 : |‖w₂ - w₃‖ - 1| ≤ 1 / 100) (r s t : ℝ) :
    2 / 5 * (r ^ 2 + s ^ 2 + t ^ 2) ≤ ‖r • w₁ + s • w₂ + t • w₃‖ ^ 2 := by
  have sqb : ∀ x : ℝ, |x - 1| ≤ 1 / 100 → |x ^ 2 - 1| ≤ 201 / 10000 := fun x hx => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith
  have inb : ∀ x y : V, |‖x‖ - 1| ≤ 1 / 100 → |‖y‖ - 1| ≤ 1 / 100 → |‖x - y‖ - 1| ≤ 1 / 100 →
      |⟪x, y⟫_ℝ - 1 / 2| ≤ 302 / 10000 := fun x y hx hy hxy => by
    have e := norm_sub_sq_real x y
    have a1 := abs_le.mp (sqb _ hx)
    have a2 := abs_le.mp (sqb _ hy)
    have a3 := abs_le.mp (sqb _ hxy)
    rw [abs_le]
    constructor <;> linarith
  have mixed : ∀ a b c : ℝ, |c - 1 / 2| ≤ 302 / 10000 →
      a * b - 302 / 10000 * (a ^ 2 + b ^ 2) ≤ 2 * (a * b * c) := fun a b c hc => by
    have h := abs_le.mp hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (a - b)),
      mul_nonneg (by linarith [h.1] : (0 : ℝ) ≤ c - 1 / 2 + 302 / 10000) (sq_nonneg (a + b))]
  have diag : ∀ a c : ℝ, |c - 1| ≤ 201 / 10000 → 9799 / 10000 * a ^ 2 ≤ a ^ 2 * c :=
    fun a c hc => by
      have h := abs_le.mp hc
      nlinarith [sq_nonneg a]
  have expand : ‖r • w₁ + s • w₂ + t • w₃‖ ^ 2 = r ^ 2 * ‖w₁‖ ^ 2 + s ^ 2 * ‖w₂‖ ^ 2
      + t ^ 2 * ‖w₃‖ ^ 2 + 2 * (r * s * ⟪w₁, w₂⟫_ℝ) + 2 * (r * t * ⟪w₁, w₃⟫_ℝ)
      + 2 * (s * t * ⟪w₂, w₃⟫_ℝ) := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [expand]
  nlinarith [diag r _ (sqb _ h1), diag s _ (sqb _ h2), diag t _ (sqb _ h3),
    mixed r s _ (inb _ _ h1 h2 h12), mixed r t _ (inb _ _ h1 h3 h13),
    mixed s t _ (inb _ _ h2 h3 h23), sq_nonneg (r + s + t), sq_nonneg r, sq_nonneg s, sq_nonneg t]

/-- Every point has coordinates with respect to a nearly regular tetrahedron whose absolute sum is
at most three times its distance from the first vertex. -/
theorem tet_coordinates {v : Fin 4 → E3} (hv : NearTet v) (p : E3) :
    ∃ l : Fin 3 → ℝ, p - v 0 = ∑ k, l k • (v k.succ - v 0) ∧ ∑ k, |l k| ≤ 3 * ‖p - v 0‖ := by
  have hq : ∀ l : Fin 3 → ℝ, 2 / 5 * (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2)
      ≤ ‖∑ k, l k • (v k.succ - v 0)‖ ^ 2 := fun l => by
    rw [Fin.sum_univ_three]
    refine quad_lower (hv _ _ (by decide)) (hv _ _ (by decide)) (hv _ _ (by decide)) ?_ ?_ ?_ _ _ _
    all_goals
      rw [sub_sub_sub_cancel_right]
      exact hv _ _ (by decide)
  have hli : LinearIndependent ℝ fun k : Fin 3 => v k.succ - v 0 := by
    rw [Fintype.linearIndependent_iff]
    intro l hl
    have h := hq l
    rw [hl, norm_zero] at h
    intro i
    have : l i ^ 2 ≤ 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (l 0), sq_nonneg (l 1), sq_nonneg (l 2)]
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hrep : p - v 0 = ∑ k, bas.repr (p - v 0) k • (v k.succ - v 0) := by
    conv_lhs => rw [← bas.sum_repr (p - v 0)]
    simp [bas]
  refine ⟨fun k => bas.repr (p - v 0) k, hrep, ?_⟩
  have h := hq fun k => bas.repr (p - v 0) k
  rw [← hrep] at h
  set l : Fin 3 → ℝ := fun k => bas.repr (p - v 0) k
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Fin.sum_univ_three]
  nlinarith [sq_abs (l 0), sq_abs (l 1), sq_abs (l 2), sq_nonneg (|l 0| - |l 1|),
    sq_nonneg (|l 0| - |l 2|), sq_nonneg (|l 1| - |l 2|), sq_nonneg ‖p - v 0‖]

/-- An affine map that is small at the vertices of a nearly regular tetrahedron grows at most
linearly with the distance from it. -/
theorem affine_small {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] {v : Fin 4 → E3}
    (hv : NearTet v) (f : E3 →ᵃ[ℝ] W) {δ : ℝ} (hf : ∀ a, ‖f (v a)‖ ≤ δ) (p : E3) :
    ‖f p‖ ≤ 6 * δ * (1 + ‖p - v 0‖) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf 0)
  obtain ⟨l, hl, hs⟩ := tet_coordinates hv p
  have hlin : ∀ q : E3, f.linear (q - v 0) = f q - f (v 0) := fun q => by
    simpa using f.linear_apply_vsub q (v 0)
  have hfp : f p = f (v 0) + ∑ k, l k • (f (v k.succ) - f (v 0)) := by
    have h1 := hlin p
    rw [hl, map_sum] at h1
    simp only [map_smul, hlin] at h1
    rw [h1]
    abel
  have hterm : ∀ k, ‖l k • (f (v k.succ) - f (v 0))‖ ≤ |l k| * (2 * δ) := fun k => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith [norm_sub_le (f (v k.succ)) (f (v 0)), hf k.succ, hf 0]
  have hsum : ‖∑ k, l k • (f (v k.succ) - f (v 0))‖ ≤ (∑ k, |l k|) * (2 * δ) := by
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun k _ => hterm k
  have h2 : (∑ k, |l k|) * (2 * δ) ≤ 3 * ‖p - v 0‖ * (2 * δ) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  rw [hfp]
  linarith [norm_add_le (f (v 0)) (∑ k, l k • (f (v k.succ) - f (v 0))), hf 0]

/-- Two isometries that are within `δ` of each other at the vertices of a nearly regular
tetrahedron differ at `p` by at most `6 δ (1 + ‖p - v 0‖)`. -/
theorem isometry_close {v : Fin 4 → E3} (hv : NearTet v) (g g' : E3 ≃ᵢ E3) {δ : ℝ}
    (h : ∀ a, dist (g (v a)) (g' (v a)) ≤ δ) (p : E3) :
    dist (g p) (g' p) ≤ 6 * δ * (1 + dist p (v 0)) := by
  let f : E3 →ᵃ[ℝ] E3 := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    - g'.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hf : ∀ q, f q = g q - g' q := fun q => by simp [f]
  have := affine_small hv f (δ := δ) (fun a => by rw [hf, ← dist_eq_norm]; exact h a) p
  rwa [hf, ← dist_eq_norm, ← dist_eq_norm] at this

/-- Two isometries that agree at the vertices of a nearly regular tetrahedron are equal. -/
theorem isometry_ext4 {v : Fin 4 → E3} (hv : NearTet v) (g g' : E3 ≃ᵢ E3)
    (h : ∀ a, g (v a) = g' (v a)) : g = g' := by
  ext1 p
  have := isometry_close hv g g' (δ := 0) (fun a => by rw [h a, dist_self]) p
  rw [mul_zero, zero_mul] at this
  exact dist_le_zero.mp this

/-- Linear bounds for successive differences add up along a chain of centres. -/
theorem telescope {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {F F' F₀ : V → W} {K ρ : ℝ} {n : ℕ} {a a' : V} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (ha : ‖a' - a‖ ≤ ρ) (h1 : ∀ p, ‖F' p - F p‖ ≤ K * (1 + ‖p - a'‖))
    (h2 : ∀ p, ‖F p - F₀ p‖ ≤ K * n * (1 + ‖p - a‖ + ρ * n)) (p : V) :
    ‖F' p - F₀ p‖ ≤ K * (n + 1) * (1 + ‖p - a'‖ + ρ * (n + 1)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h3 : ‖p - a‖ ≤ ‖p - a'‖ + ρ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub p a' a]
  have h4 : ‖F' p - F₀ p‖ ≤ ‖F' p - F p‖ + ‖F p - F₀ p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h5 : K * n * (1 + ‖p - a‖ + ρ * n) ≤ K * n * (1 + (‖p - a'‖ + ρ) + ρ * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hn)
  have h6 : 0 ≤ K * (ρ * (n + 1)) := by positivity
  nlinarith [h1 p, h2 p]

end Crystal.Geo
