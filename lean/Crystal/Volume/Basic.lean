-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Gap
public import Crystal.Hales.Regions
import Mathlib

/-! # Elementary properties of the cells and simplices of a packing -/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The ordinary closed Voronoi cell. -/
def ordinary (Λ : Set Point) (i : Point) : Set Point := {x | ∀ j ∈ Λ, dist x i ≤ dist x j}

/-- The modified cell in the units of the paper. -/
def modified (Λ : Set Point) (i : Point) : Set Point :=
  {x | (2 : ℝ) • x ∈ (index (double Λ)).cell id ((2 : ℝ) • i)}

/-- The simplices of the Q-system at `i`, as sets of vertices of the doubled packing. -/
def simplices (Λ : Set Point) (i : Point) : Set (Finset Point) :=
  {S | QSystem (double Λ) S ∧ (2 : ℝ) • i ∈ S}

/-- The volume of the ordinary cell of `i` that is assigned to `h`. -/
def reassigned (Λ : Set Point) (i h : Point) : ℝ := volume.real (ordinary Λ i ∩ modified Λ h)

/-- The numbers b_{ih} of Lemma 5.2. -/
def flux (Λ : Set Point) (i h : Point) : ℝ :=
  if i = h then 0 else
    reassigned Λ h i - reassigned Λ i h +
      (∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)) / 4

theorem flux_antisymm (Λ : Set Point) (i h : Point) : flux Λ i h = -flux Λ h i := by
  unfold flux
  by_cases eq : i = h
  · simp [eq]
  · have neg : (∑ᶠ S ∈ simplices Λ h ∩ simplices Λ i, (share Λ S h - share Λ S i)) =
        -∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h) := by
      rw [Set.inter_comm, ← finsum_neg_distrib]
      refine finsum_congr fun S => ?_
      rw [← finsum_neg_distrib]
      refine finsum_congr fun _ => ?_
      ring
    rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), neg]
    ring

theorem modified_volume (Λ : Set Point) (i : Point) :
    volume.real (modified Λ i) = cellVolume Λ i := by
  have : modified Λ i = (fun x : Point => (2:ℝ) • x) ⁻¹'
      (index (double Λ)).cell id ((2 : ℝ) • i) := rfl
  rw [this, measureReal_def, Measure.addHaar_preimage_smul _ (two_ne_zero' ℝ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin]
  unfold cellVolume
  rw [abs_of_pos (by positivity)]
  ring

theorem two_t₀_lt : 2 * t₀ < Real.sqrt 8 := by
  unfold t₀
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem QuarterAlong.dist_le {Λ : Set Point} {a b : Point} {S : Finset Point}
    (h : QuarterAlong Λ a b S) {v w : Point} (hv : v ∈ S) (hw : w ∈ S) :
    dist v w ≤ Real.sqrt 8 := by
  obtain ⟨-, -, ha, hb, long, short⟩ := h
  by_cases eq : ({v, w} : Finset Point) = {a, b}
  · have ha' : a ∈ ({v, w} : Finset Point) := by simp [eq]
    have hb' : b ∈ ({v, w} : Finset Point) := by simp [eq]
    have hv' : v ∈ ({a, b} : Finset Point) := by simp [← eq]
    have hw' : w ∈ ({a, b} : Finset Point) := by simp [← eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hv' hw'
    have bound := long.2.le
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · rw [dist_self]; positivity
    · exact bound
    · rwa [dist_comm]
    · rw [dist_self]; positivity
  · exact (short v hv w hw eq).trans two_t₀_lt.le

/-- Simplices of the Q-system have four vertices in the packing and edges at most √8. -/
theorem QSystem.basic {Λ : Set Point} {S : Finset Point} (h : QSystem Λ S) :
    ↑S ⊆ Λ ∧ S.card = 4 ∧ ∀ v ∈ S, ∀ w ∈ S, dist v w ≤ Real.sqrt 8 := by
  have quarter {a b : Point} (h : QuarterAlong Λ a b S) :
      ↑S ⊆ Λ ∧ S.card = 4 ∧ ∀ v ∈ S, ∀ w ∈ S, dist v w ≤ Real.sqrt 8 :=
    ⟨h.1, h.2.1, fun _ hv _ hw => QuarterAlong.dist_le h hv hw⟩
  cases h with
  | tetrahedron _ card h => exact ⟨h.1, card, fun v hv w hw => (h.2 v hv w hw).trans two_t₀_lt.le⟩
  | free a b _ h _ => exact quarter h
  | many a b _ h _ _ => exact quarter h
  | octahedron a b O F h _ _ mem => exact quarter (h.2.2.1 S mem)
  | three v₁ v₂ v₃ v₄ v₅ _ h => exact quarter h

theorem simplices_finite {Λ : Set Point} (sat : Saturated (double Λ)) (i : Point) :
    (simplices Λ i).Finite := by
  have fin := sat.1.finite ((2:ℝ) • i) (Real.sqrt 8)
  apply (fin.toFinset.powerset.finite_toSet).subset
  intro S hS
  have b := QSystem.basic hS.1
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro v hv
  rw [Set.Finite.mem_toFinset]
  exact ⟨b.1 hv, b.2.2 v hv _ hS.2⟩

theorem modified_bounded (Λ : Set Point) (i : Point) :
    modified Λ i ⊆ Metric.closedBall i (Real.sqrt 3) := by
  intro x hx
  have sub : {y | (index (double Λ)).assigned id y ((2:ℝ) • i)} ⊆
      Metric.closedBall ((2:ℝ) • i) (2 * Real.sqrt 3) := by
    rintro y ⟨-, h | h⟩
    · have cube := h.1.2.1
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq,
        show 2 * Real.sqrt 3 = Real.sqrt 12 by
          rw [show (12:ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_three]
      have (k : Fin 3) : dist (y k) (((2:ℝ) • i) k) ^ 2 ≤ 4 := by
        have := cube k
        rw [Real.dist_eq]
        simp only [id] at this
        nlinarith only [this, abs_nonneg (y k - ((2:ℝ) • i) k)]
      linarith only [this 0, this 1, this 2]
    · exact h.2.2.1
  have mem := closure_minimal sub Metric.isClosed_closedBall hx
  rw [Metric.mem_closedBall, dist_smul₀, Real.norm_ofNat] at mem
  rw [Metric.mem_closedBall]
  linarith only [mem]

/-- Transfers vanish beyond distance three. -/
theorem flux_range {Λ : Set Point} (sat : Saturated (double Λ)) {i h : Point}
    (far : 3 < dist i h) : flux Λ i h = 0 := by
  have root : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have radius (j : Point) : ordinary Λ j ⊆ Metric.closedBall j 1 := by
    intro x hx
    obtain ⟨_, ⟨k, hk, rfl⟩, d⟩ := sat.2 ((2:ℝ) • x)
    rw [dist_smul₀, Real.norm_ofNat] at d
    have := hx k hk
    rw [Metric.mem_closedBall]
    linarith only [this, d]
  have zero (a b : Point) (hab : 3 < dist a b) : reassigned Λ a b = 0 := by
    have : ordinary Λ a ∩ modified Λ b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ha hb
      have h1 := Metric.mem_closedBall.mp (radius a ha)
      have h2 := Metric.mem_closedBall.mp (modified_bounded Λ b hb)
      have := dist_triangle_left a b x
      linarith only [h1, h2, this, hab, root]
    rw [reassigned, this, measureReal_empty]
  have none : simplices Λ i ∩ simplices Λ h = ∅ := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hi hh
    have := (QSystem.basic hi.1).2.2 _ hi.2 _ hh.2
    rw [dist_smul₀, Real.norm_ofNat] at this
    have r8 : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [this, r8, far]
  unfold flux
  rw [zero i h far, zero h i (by rwa [dist_comm]), none]
  simp

end Crystal.Volume
