-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Exposed
public import Crystal.Defs.Contacts
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Projection

theorem rounded (t d u : ℝ) (hd : 0 < d) :
    ∃ m : ℤ, dist t (d * (m + u)) ≤ d / 2 := by
  let z := t / d - u
  refine ⟨round z, ?_⟩
  have he : t - d * ((round z : ℝ) + u) = d * (z - (round z : ℝ)) := by
    unfold z
    field_simp
    ring
  rw [Real.dist_eq, he, abs_mul, abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round z) hd.le).trans (by linarith)

/-- Round height, row, then column. Each rounding costs at most half a step;
the resulting distance is at most sqrt(29/48), independent of the word. -/
theorem nearBarlow (σ : ℤ → Fin 3) (x : Point) :
    ∃ y ∈ barlow σ, dist x y ≤ 4/5 := by
  let d := Real.sqrt (2/3)
  let h := Real.sqrt 3 / 2
  obtain ⟨k, hk⟩ := rounded (x 2) d 0 (by unfold d; positivity)
  let v : ℝ := (σ k).val
  obtain ⟨j,hj⟩ := rounded (x 1) h (v/3) (by unfold h; positivity)
  obtain ⟨i,hi⟩ := rounded (x 0) 1 ((j : ℝ)/2 + v/2) zero_lt_one
  let y : Point := WithLp.toLp 2 ![(i : ℝ) + j/2 + v/2, h * (j + v/3), (k : ℝ)*d]
  refine ⟨y, ⟨i,j,k,rfl,rfl,rfl⟩, ?_⟩
  rw [one_mul, ← add_assoc] at hi
  rw [add_zero, mul_comm d] at hk
  have ha : dist (x 0) (y 0) ≤ 1/2 := hi
  have hb : dist (x 1) (y 1) ≤ h/2 := hj
  have hc : dist (x 2) (y 2) ≤ d/2 := hk
  have hh : h^2 = 3/4 := by
    unfold h
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hd : d^2 = 2/3 := Real.sq_sqrt (by norm_num)
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4/5)).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  linarith only [hh, hd, pow_le_pow_left₀ dist_nonneg ha 2,
    pow_le_pow_left₀ dist_nonneg hb 2, pow_le_pow_left₀ dist_nonneg hc 2]

theorem openCover {C : Charts} {U : Set Point} {x : Point} {q : Bool}
    (hc : C.valid) (h : chartAt C U x q) (z : Point) (hz : dist z x ≤ 1) :
    ∃ y ∈ U, dist z y < 1 := by
  obtain ⟨σ,f,V,φ,_,_,_,hf,_,hV,_,_,_,hb,he⟩ := h
  obtain ⟨u,hu,hd⟩ := nearBarlow σ (f z)
  have hr := hc.2.2.2.2.1
  have hl := hc.2.2.2.2.2.1
  have ht := hc.2.2.2.2.2.2.2.1
  have hball : u ∈ Metric.closedBall (0 : Point) C.collar := by
    rw [Metric.mem_closedBall, ← hf]
    apply (dist_triangle u (f z) (f x)).trans
    rw [f.dist_eq, dist_comm u]
    linarith
  obtain ⟨y,hy,heq⟩ := hb ⟨hu,hball⟩
  have err := he y hy
  rw [heq, dist_comm] at err
  refine ⟨y,hV hy,?_⟩
  rw [← f.dist_eq]
  exact (dist_triangle _ u _).trans_lt (by linarith)

theorem countCopy {C : Charts} {U : Set Point} {S I : Finset Point}
    (hc : C.valid) (sep : CompactPairs.spaced S (1/2))
    (isolated : ∀ x ∈ S, ∀ y ∈ U, dist x y < 2 → y ∈ S)
    (regular : ∀ x ∈ S, x ∉ I → ∃ q, chartAt C U x q) :
    areaScale S.card ≤ 121 * I.card := by
  apply exposedCount sep
  intro x hx hi z hz
  obtain ⟨q,hq⟩ := regular x hx hi
  obtain ⟨y,hy,hd⟩ := openCover hc hq z hz
  refine ⟨y,isolated x hx y hy ?_,hd⟩
  exact (dist_triangle x z y).trans_lt (by rw [dist_comm x]; linarith)

end Projection
end Crystal
