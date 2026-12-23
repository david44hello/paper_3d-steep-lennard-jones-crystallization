-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs
public import Crystal.Defs.Contacts
import Mathlib.Tactic

/-!
# Two forms of a chart

The layers in integer coordinates are the Barlow packing of the main statement with the same
letters, so a chart in one form is a chart in the other form.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

namespace ChartForm

/-- An integer with a given residue modulo three. -/
theorem residue {p : ℤ} {t : ZMod 3} (h : (p : ZMod 3) = t) : ∃ i : ℤ, p = 3 * i + (t.val : ℤ) := by
  have h' : ((p - (t.val : ℤ) : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h'
  exact ⟨i, by push_cast at hi; linarith only [hi]⟩

theorem residue_cast (i : ℤ) (t : ZMod 3) : ((3 * i + (t.val : ℤ) : ℤ) : ZMod 3) = t := by
  push_cast
  rw [ZMod.natCast_zmod_val, show (3 : ZMod 3) = 0 from rfl, zero_mul, zero_add]

/-- The two descriptions of the layers agree. -/
theorem layers (σ : ℤ → ZMod 3) : Geo.Bar σ = barlow (fun k => (σ k : Fin 3)) := by
  ext x
  constructor
  · rintro ⟨⟨p, q, k⟩, ⟨hp, hq⟩, rfl⟩
    obtain ⟨i, rfl⟩ := residue (show (p : ZMod 3) = σ k from hp)
    obtain ⟨j, rfl⟩ := residue (show (q : ZMod 3) = σ k from hq)
    refine ⟨i, j, k, ?_, ?_, ?_⟩
    · change (((3 * i + ((σ k).val : ℤ) : ℤ) : ℝ) + ((3 * j + ((σ k).val : ℤ) : ℤ) : ℝ) / 2) / 3 =
        (i : ℝ) + (j : ℝ) / 2 + ((σ k).val : ℝ) / 2
      push_cast
      ring
    · change √3 / 6 * ((3 * j + ((σ k).val : ℤ) : ℤ) : ℝ) =
        √3 / 2 * ((j : ℝ) + ((σ k).val : ℝ) / 3)
      push_cast
      ring
    · change √(2 / 3) * (k : ℝ) = (k : ℝ) * √(2 / 3)
      ring
  · rintro ⟨i, j, k, h₀, h₁, h₂⟩
    refine ⟨(3 * i + ((σ k).val : ℤ), 3 * j + ((σ k).val : ℤ), k),
      ⟨residue_cast i _, residue_cast j _⟩, ?_⟩
    ext a
    fin_cases a
    · change (((3 * i + ((σ k).val : ℤ) : ℤ) : ℝ) + ((3 * j + ((σ k).val : ℤ) : ℤ) : ℝ) / 2) / 3 =
        x 0
      rw [h₀]
      push_cast
      change _ = (i : ℝ) + (j : ℝ) / 2 + ((σ k).val : ℝ) / 2
      ring
    · change √3 / 6 * ((3 * j + ((σ k).val : ℤ) : ℤ) : ℝ) = x 1
      rw [h₁]
      push_cast
      change _ = √3 / 2 * ((j : ℝ) + ((σ k).val : ℝ) / 3)
      ring
    · change √(2 / 3) * (k : ℝ) = x 2
      rw [h₂]
      ring

/-- If the origin is a site, the letter of layer zero is zero. -/
theorem letter_zero {σ : ℤ → ZMod 3} (h : (0 : Geo.E3) ∈ Geo.Bar σ) : σ 0 = 0 := by
  obtain ⟨⟨p, q, k⟩, ⟨-, hq⟩, e⟩ := h
  have e₁ : √3 / 6 * (q : ℝ) = 0 := congrArg (fun z : Geo.E3 => z 1) e
  have e₂ : √(2 / 3) * (k : ℝ) = 0 := congrArg (fun z : Geo.E3 => z 2) e
  have q₀ : q = 0 := by
    have := (mul_eq_zero.mp e₁).resolve_left (by positivity)
    exact_mod_cast this
  have k₀ : k = 0 := by
    have := (mul_eq_zero.mp e₂).resolve_left (by positivity)
    exact_mod_cast this
  subst q₀ k₀
  simpa using hq.symm

/-- The rigid motion of a chart. -/
def motion (g : Geo.E3 ≃ₗᵢ[ℝ] Geo.E3) (x : Point) : Point ≃ᵢ Point :=
  (IsometryEquiv.subRight x).trans g.toIsometryEquiv

theorem motion_apply (g : Geo.E3 ≃ₗᵢ[ℝ] Geo.E3) (x y : Point) : motion g x y = g (y - x) := rfl

end ChartForm

/-- A chart in integer coordinates with radius `C.collar` and tolerance `C.ε` is a chart of the form
used in the main statement. -/
theorem chart_form_exact (C : Charts) {S : Set Point} {x : Point}
    (h : ∃ σ g A f, Geo.IsChart S x C.collar C.ε σ g A f) :
    ∃ cubic : Bool, chartAt C S x cubic := by
  obtain ⟨σ, g, A, f, chart⟩ := h
  have bar := ChartForm.layers σ
  have origin : (0 : Geo.E3) ∈ Geo.Bar σ := by
    rw [← chart.root.2]
    exact (chart.cod ⟨x, chart.root.1, rfl⟩).1
  refine ⟨decide ((σ (-1) : Fin 3) ≠ σ 1), fun k => (σ k : Fin 3), ChartForm.motion g x, A, f,
    ChartForm.letter_zero origin, chart.adj, decide_eq_true_iff, ?_, chart.root.2,
    fun a ha => (chart.dom ha).1, chart.full, chart.inj, ?_, ?_, fun y hy => ?_⟩
  · rw [ChartForm.motion_apply, sub_self, map_zero]
  · rw [← bar]
    exact fun b hb => (chart.cod hb).1
  · rw [← bar]
    exact chart.onto
  · rw [ChartForm.motion_apply]
    exact chart.disp y hy

/-- A chart in integer coordinates gives a chart of the form used in the main statement. -/
theorem chart_form (C : Charts) (valid : C.valid) :
    ∃ r ε : ℝ, 0 < ε ∧ ∀ (S : Set Point) (x : Point), x ∈ S →
      (∃ σ g A f, Geo.IsChart S x r ε σ g A f) → ∃ cubic : Bool, chartAt C S x cubic := by
  exact ⟨C.collar, C.ε, valid.2.2.2.2.2.2.1, fun _ _ _ h => chart_form_exact C h⟩

end Crystal.Defect
