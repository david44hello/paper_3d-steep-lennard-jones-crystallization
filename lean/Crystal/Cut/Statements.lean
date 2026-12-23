-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.FixedCharts
public import Crystal.Cut.Prune
public import Crystal.Cut.Scalars
public import Crystal.Cut.Saturate
public import Crystal.Cut.Degree
public import Crystal.Cut.ChartForm
public import Crystal.Cut.Fillers
public import Crystal.Proofs.CutSelection
public import Crystal.Hales.Weights

/-!
# Preparation of the cut in Theorem 6.1

Charts away from deficient sites. Pruning, the scalar conditions, saturation and the
position of added sites are in the imported files.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical

/-- Lemma 2.1, existence of charts. If all sites near `x` have twelve near neighbours, there is
a chart at `x` with prescribed radius and tolerance. -/
theorem fixed_charts (twelve : Geo.Hales12) (kiss : Geo.Kiss12) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) : ∃ L δ₀ : ℝ, r + 2 < L ∧ 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S : Set Point,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) → ∀ x ∈ S,
        (∀ y ∈ S, dist y x ≤ L → 12 ≤ {z | z ∈ S ∧ z ≠ y ∧ dist y z ≤ 1 + δ}.ncard) →
          ∃ σ g A f, Geo.IsChart S x r ε σ g A f :=
  Geo.fixed_charts twelve kiss hr hε

end Crystal.Defect
