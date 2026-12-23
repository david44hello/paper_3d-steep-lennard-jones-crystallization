-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Neighborhood

/-!
# Sites of small price

If all representatives near a site have a small price, then no site near it is deleted or
exceptional, neighbours have the same type, and every contact length is close to the length in the
relaxed crystal of this type.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Crystal.Main

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model} {x y v z : Point} {r δ : ℝ}

/-! ### Periods -/

/-- A period moves sites to sites. -/
theorem shift_site (hv : v ∈ Tiling.L K.Z) (hx : x ∈ K.Z.sites) : x + v ∈ K.Z.sites :=
  Tiling.add_shift hx (⟨v, hv⟩ : Tiling.L K.Z)

/-- A period keeps regular sites and their types. -/
theorem shift_good (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (x : Point) :
    (x + v ∈ K.G ↔ x ∈ K.G) ∧ K.cubic (x + v) = K.cubic x := by
  obtain ⟨j, rfl⟩ := (Tiling.shifts _ _).mp hv
  exact h.2.2.2.2.2.2.2.1 x j

/-- A period keeps pairs of different types. -/
theorem shift_unlike (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (x y : Point) :
    K.unlike (x + v) (y + v) ↔ K.unlike x y := by
  unfold Cut.unlike
  rw [(shift_good h hv x).1, (shift_good h hv y).1, (shift_good h hv x).2, (shift_good h hv y).2]

/-- A period moves border sites to border sites. -/
theorem shift_border (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (hx : K.border x) :
    K.border (x + v) := by
  obtain ⟨hs, hb⟩ := hx
  refine ⟨shift_site hv hs, hb.imp (fun hn hG => hn ((shift_good h hv x).1.mp hG)) ?_⟩
  rintro ⟨w, hw, hu⟩
  exact ⟨w + v, (Patches.contacts h hs w v hv).mpr hw, (shift_unlike h hv x w).mpr hu⟩

/-- A period keeps the distance to the border sites. -/
theorem shift_near (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (x : Point) :
    K.near C (x + v) ↔ K.near C x := by
  constructor
  · rintro ⟨w, hw, hd⟩
    refine ⟨w + -v, shift_border h (neg_mem hv) hw, ?_⟩
    rw [← dist_add_right _ _ v, neg_add_cancel_right]
    exact hd
  · rintro ⟨w, hw, hd⟩
    exact ⟨w + v, shift_border h hv hw, by rwa [dist_add_right]⟩

/-- A period keeps basal neighbours. -/
theorem shift_basal (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (hx : x ∈ K.Z.sites) (y : Point) :
    K.basal (x + v) (y + v) ↔ K.basal x y := by
  constructor
  · rintro ⟨w, hw, hd⟩
    refine ⟨w - v, ?_, ?_⟩
    · rwa [← Patches.contacts h hx _ v hv, sub_add_cancel]
    · rwa [← dist_add_right y _ v, sub_add_cancel]
  · rintro ⟨w, hw, hd⟩
    exact ⟨w + v, (Patches.contacts h hx w v hv).mpr hw, by rwa [dist_add_right]⟩

/-- A period keeps the reference lengths. -/
theorem shift_reference (h : K.valid C U) (hv : v ∈ Tiling.L K.Z) (hx : x ∈ K.Z.sites)
    (y : Point) : K.reference C A (x + v) (y + v) = K.reference C A x y := by
  unfold Cut.reference
  simp only [shift_near h hv, shift_basal h hv hx, (shift_good h hv x).2]

/-! ### Small prices -/

/-- The costs of a site in one summary: a site near which every representative has a price below
`δ` is retained and regular, its type costs less than `δ`, and its neighbours have its type and
nearly the reference distance. -/
theorem cheap (h : K.valid C U) (hδ : δ ≤ 1)
    (low : ∀ y ∈ K.Y.reps, Defects.near K.Y z y r → Defects.price K A C y < δ)
    (hy : y ∈ K.Y.sites) (hd : dist y z ≤ r) : y ∈ K.Z.sites ∧ y ∈ K.G ∧
      (if K.cubic y then A.gF else A.gH) - A.best < δ ∧
      ∀ w ∈ K.nbr y, ¬ K.unlike y w ∧ (dist y w - K.reference C A y w)^2 < δ := by
  obtain ⟨y₀, hy₀, j, rfl⟩ := hy
  have hv : K.Y.shift j ∈ Tiling.L K.Z :=
    (Tiling.shifts _ _).mpr ⟨j, by rw [Periodic.shift, Periodic.shift, h.2.2.1]⟩
  have price := low y₀ hy₀ ⟨⟨_, (Tiling.shifts _ _).mpr ⟨j, rfl⟩⟩, by rwa [dist_comm]⟩
  generalize K.Y.shift j = v at *
  have hreps : y₀ ∈ K.Z.reps := by
    by_contra hn
    rw [Defects.price, ite_eq_right hn] at price
    linarith
  have site : y₀ ∈ K.Z.sites := Copies.rep hreps
  rw [Defects.price, ite_eq_left hreps] at price
  have spokes : ∀ w ∈ K.nbr y₀, 0 ≤ Defects.spoke K A C y₀ w := fun w _ => by
    unfold Defects.spoke
    split_ifs <;> positivity
  have sum := Finset.sum_nonneg spokes
  have hG : y₀ ∈ K.G := by
    by_contra hn
    rw [ite_eq_right hn] at price
    linarith
  rw [ite_eq_left hG] at price
  have cost : 0 ≤ (if K.cubic y₀ then A.gF else A.gH) - A.best := by
    refine sub_nonneg.mpr ?_
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨shift_site hv site, (shift_good h hv y₀).1.mpr hG, ?_, fun w hw => ?_⟩
  · rw [(shift_good h hv y₀).2]
    linarith
  · have hw' : w - v ∈ K.nbr y₀ := by
      rwa [← Patches.contacts h site _ v hv, sub_add_cancel]
    have one := Finset.single_le_sum spokes hw'
    have small : Defects.spoke K A C y₀ (w - v) < δ := by linarith
    rw [Defects.spoke, ite_eq_left (Or.inl hG)] at small
    have e : w = w - v + v := (sub_add_cancel w v).symm
    rw [e, shift_unlike h hv, shift_reference h hv site, dist_add_right]
    have sq := sq_nonneg (dist y₀ (w - v) - K.reference C A y₀ (w - v))
    refine ⟨fun hu => ?_, ?_⟩
    · rw [ite_eq_left hu] at small
      linarith
    · split_ifs at small <;> linarith

/-- Near `z` the reference length is the length in the relaxed crystal, and neighbours have the
same type. -/
theorem cheap_target (hc : C.valid) (h : K.valid C U) (hδ : δ ≤ 1)
    (low : ∀ y ∈ K.Y.reps, Defects.near K.Y z y r → Defects.price K A C y < δ) {E : ℝ}
    (hE : 0 ≤ E) (hδE : δ ≤ E^2) (hy : y ∈ K.Z.sites) (hd : dist y z ≤ r - C.L - 2) :
    y ∈ K.G ∧ ∀ w ∈ K.nbr y, K.cubic w = K.cubic y ∧
      |dist y w - Patches.target K A y w| ≤ E := by
  have incl : ∀ w ∈ K.Z.sites, w ∈ K.Y.sites := by
    rintro _ ⟨w, hw, j, rfl⟩
    exact ⟨w, h.2.2.2.2.1 hw, j, by rw [Periodic.shift, Periodic.shift, h.2.2.1]⟩
  have hL : 4 ≤ C.L := hc.2.2.2.2.1
  have free : ∀ w, dist w z ≤ r - C.L → ¬ K.near C w := by
    rintro w hw ⟨u, ⟨hu, hb⟩, hd'⟩
    obtain ⟨-, hG, -, hn⟩ := cheap h hδ low (incl u hu)
      (by linarith [dist_triangle_left u z w])
    rcases hb with hb | ⟨t, ht, hb⟩
    · exact hb hG
    · exact (hn t ht).1 hb
  obtain ⟨-, hG, -, hn⟩ := cheap h hδ low (incl y hy) (by linarith)
  refine ⟨hG, fun w hw => ?_⟩
  obtain ⟨hws, -, hlen⟩ := (h.2.2.2.2.2.2.2.2.1 y hy w).mp hw
  have hyw : dist y w ≤ 2 := by
    have h4 := hc.2.1
    have h5 := hc.2.2.1
    by_contra hn
    push Not at hn
    nlinarith
  have hwz := dist_triangle_left w z y
  obtain ⟨hu, hq⟩ := hn w hw
  have hwG := (cheap h hδ low (incl w hws) (by linarith)).2.1
  constructor
  · by_contra ne
    exact hu ⟨hG, hwG, fun e => ne e.symm⟩
  · rw [Cut.reference, ite_eq_right
      (not_or.mpr ⟨free y (by linarith), free w (by linarith)⟩)] at hq
    exact abs_le_of_sq_le_sq (hq.le.trans hδE) hE

end Crystal.Main
