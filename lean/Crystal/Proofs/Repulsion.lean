-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.BoxSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- Restriction of the supporting plane to the specified volume. -/
theorem fixedVolume {w : ℝ} {W : Potential} (h : RepulsiveInputs W w) :
    periodicFCC W w := by
  refine ⟨h.modelCrystal, ?_⟩
  obtain ⟨p, _, hsup⟩ := h.pressure
  intro X hx
  obtain ⟨lo, rigid⟩ := hsup X
  unfold enthalpy at lo rigid
  rw [hx] at lo rigid
  exact ⟨le_of_add_le_add_right lo,
    fun he => rigid (by rw [he]), h.invariant X⟩

theorem repulsiveLimit {w : ℝ} {W : Potential} (h : RepulsiveInputs W w) :
    inCubes W w (fccEnergy W w) := by
  obtain ⟨X, hv, _, he⟩ := h.modelCrystal
  obtain ⟨p, _, hsup⟩ := h.pressure
  exact (trial.single W X hv.le he).limit (p := p) h.boundary fun Y => (hsup Y).1

theorem gaussian_periodic_proof (α : ℝ) (_hα : 0 < α) (data : gaussianData α) :
    ∀ᶠ w : ℝ in atTop, 0 < w ∧ periodicFCC (gauss α) w := by
  filter_upwards [data, eventually_gt_atTop (0 : ℝ)] with w hw hw'
  exact ⟨hw', fixedVolume hw⟩

theorem gaussian_cubes_proof (α : ℝ) (_hα : 0 < α) (data : gaussianData α) :
    ∀ᶠ w : ℝ in atTop, 0 < w ∧ inCubes (gauss α) w (fccEnergy (gauss α) w) := by
  filter_upwards [data, eventually_gt_atTop (0 : ℝ)] with w hw hw'
  exact ⟨hw', repulsiveLimit hw⟩

theorem inverse_periodic_proof (data : powerData) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → periodicFCC (power k) w := by
  filter_upwards [data] with k hk
  exact fun w hw => fixedVolume (hk w hw)

theorem inverse_cubes_proof (data : powerData) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w →
      inCubes (power k) w (fccEnergy (power k) w) := by
  filter_upwards [data] with k hk
  exact fun w hw => repulsiveLimit (hk w hw)

end Crystal
