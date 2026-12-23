-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Contacts

/-! Pruned periodic sets, and cuts whose regular part has a collar of full stars. -/

@[expose] public section
noncomputable section
namespace Crystal.Defect

/-- All sites near a regular site have twelve neighbours, also the exceptional ones. -/
def Collared (K : Cut) (C : Charts) : Prop :=
  ∀ x ∈ K.G, ∀ y ∈ K.Z.sites, dist x y ≤ C.L + 2 → (K.nbr y).card = 12

/-- `Z` is obtained from `X` by enlarging the period and removing sites. -/
structure Pruned (X Y Z : Periodic) (η R : ℝ) : Prop where
  sites : Y.sites = X.sites
  period : ∀ j, ∃ i, Y.shift j = X.shift i
  frame : Y.frame = Z.frame
  origin : Y.origin = Z.origin
  reps : Z.reps ⊆ Y.reps
  large : ∀ j, j ≠ 0 → R ≤ ‖Y.shift j‖
  separated : ∀ x ∈ Z.sites, ∀ y ∈ Z.sites, x ≠ y → 1 / (1 + η) ≤ dist x y
  maximal : ∀ y ∈ Y.sites, ∃ z ∈ Z.sites, dist y z < 1 / (1 + η) ∨ y = z

end Crystal.Defect
