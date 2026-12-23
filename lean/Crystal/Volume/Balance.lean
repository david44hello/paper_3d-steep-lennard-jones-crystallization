-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.Flux
public import Crystal.Volume.FluxBounds
public import Crystal.Volume.Translation
public import Crystal.Volume.Compression
public import Crystal.Volume.QuarterShares
public import Crystal.Volume.Radial
public import Crystal.Volume.Reassigned

/-!
# Volume balance for a saturated packing

Estimates of Section 5.1 and Lemma 5.2 of the paper for an actual unit-separated packing `Λ`,
saturated in the sense that every point of space has distance less than one from `Λ`. The
modified cells and transfers are those of the packing with doubled lengths. The partition, the
balance, uniform bounds and translation invariance are in the imported files.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-! ### Estimates on accurate patches -/

/-- Item (1) before Lemma 5.2: transfers inside simplices. -/
theorem share_bound (ang : SolidAngle) (bal : TransferBalance) (quarter : QuarterBound) :
    ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ S ∈ simplices Λ i, |share Λ S i| ≤ C * excess Λ i r :=
  share_bound_of_quarters ang bal (quarter_shares ang bal quarter)

end Crystal.Volume
