-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Facts
import Mathlib.Tactic

/-!
# The score is invariant under translations

All functions that enter the score of a labelled star depend only on differences of positions.
-/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open MeasureTheory
open scoped Classical RealInnerProductSpace

section Shift
variable (u : Point)

/-- The translation by `-u`. -/
def shift : Point ≃ᵃⁱ[ℝ] Point := AffineIsometryEquiv.constVAdd ℝ Point (-u)

theorem shift_apply (x : Point) : shift u x = x - u := by
  simp [shift, sub_eq_neg_add]

theorem shift_coe : ⇑(shift u) = fun x : Point => x - u := funext (shift_apply u)

theorem mem_shift {A : Set Point} {x : Point} : x ∈ (fun y => y - u) '' A ↔ x + u ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [sub_add_cancel]
  · intro h
    exact ⟨_, h, add_sub_cancel_right _ _⟩

theorem dist_shift (x y : Point) : dist x (y - u) = dist (x + u) y := by
  rw [← dist_sub_right (x + u) y u, add_sub_cancel_right]

theorem convexHull_shift (A : Set Point) :
    convexHull ℝ ((fun y => y - u) '' A) = (fun y => y - u) '' convexHull ℝ A := by
  have := (shift u).toAffineEquiv.toAffineMap.image_convexHull A
  simpa [shift_coe] using this.symm

theorem intrinsicInterior_shift (A : Set Point) :
    intrinsicInterior ℝ ((fun y => y - u) '' A) = (fun y => y - u) '' intrinsicInterior ℝ A := by
  have := (shift u).toAffineIsometry.intrinsicInterior_image A
  simpa [shift_coe] using this

theorem mem_segment_shift {x y z : Point} :
    z ∈ segment ℝ x (y - u) ↔ z + u ∈ segment ℝ (x + u) y := by
  have := image_segment ℝ (shift u).toAffineEquiv.toAffineMap (x + u) y
  have eq : (fun y => y - u) '' segment ℝ (x + u) y = segment ℝ x (y - u) := by
    simpa [shift_coe, shift_apply] using this
  rw [← eq, mem_shift]

theorem volume_shift {A B : Set Point} (h : ∀ x, x ∈ A ↔ x + u ∈ B) :
    (volume : Measure Point) A = volume B := by
  have : A = (fun x => x + u) ⁻¹' B := Set.ext h
  rw [this, measure_preimage_add_right]

theorem dih_shift (a b v w : Point) : dih (a - u) (b - u) (v - u) (w - u) = dih a b v w := by
  simp only [dih, sub_sub_sub_cancel_right]

theorem rogers_shift (v p q r : Point) :
    rogers (v - u) (p - u) (q - u) (r - u) = rogers v p q r := by
  simp only [rogers, dist_sub_right]

theorem circum_shift (S : Finset Point) : circum (S.image fun x => x - u) = circum S := by
  unfold circum
  congr 1
  ext R
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c + u, fun v hv => ?_⟩
    rw [← dist_shift]
    exact hc (v - u) (Finset.mem_image_of_mem _ hv)
  · rintro ⟨c, hc⟩
    refine ⟨c - u, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    simpa only [dist_sub_right] using hc w hw

theorem sol_shift (A : Set Point) (v : Point) :
    sol ((fun y => y - u) '' A) (v - u) = sol A v := by
  have eq : {e : Metric.sphere (0 : Point) 1 | ∃ x ∈ (fun y => y - u) '' A, x ≠ v - u ∧
        e.val = ‖x - (v - u)‖⁻¹ • (x - (v - u))} =
      {e : Metric.sphere (0 : Point) 1 | ∃ x ∈ A, x ≠ v ∧ e.val = ‖x - v‖⁻¹ • (x - v)} := by
    ext e
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hne, he⟩
      refine ⟨x, hx, fun h => hne (by rw [h]), ?_⟩
      simpa only [sub_sub_sub_cancel_right] using he
    · rintro ⟨x, hx, hne, he⟩
      refine ⟨x - u, ⟨x, hx, rfl⟩, fun h => hne (sub_left_injective h), ?_⟩
      simpa only [sub_sub_sub_cancel_right] using he
  unfold sol
  rw [eq]

theorem cap_shift (v p : Point) (t : ℝ) : cap (v - u) (p - u) t = cap v p t := by
  unfold cap
  rw [volume_shift u (B := {x : Point | dist x v ≤ t ∧ dist x p < dist x v})]
  intro x
  simp only [Set.mem_ofPred_eq, dist_shift]

theorem sum_shift (S : Finset Point) (h : Point → ℝ) :
    ∑ p ∈ S.image (fun x => x - u), h p = ∑ p ∈ S, h (p - u) :=
  Finset.sum_image fun _ _ _ _ eq => sub_left_injective eq

theorem orderings_shift (S : Finset Point) (v : Point) (g : Point → Point → Point → ℝ) :
    orderings (S.image fun x => x - u) (v - u) g =
      orderings S v fun p q r => g (p - u) (q - u) (r - u) := by
  have er (R : Finset Point) (w : Point) :
      (R.image fun x => x - u).erase (w - u) = (R.erase w).image fun x => x - u :=
    (Finset.image_erase sub_left_injective R w).symm
  simp only [orderings, er, sum_shift]

theorem hull_shift (S : Finset Point) :
    convexHull ℝ ((S.image fun x => x - u : Finset Point) : Set Point) =
      (fun y => y - u) '' convexHull ℝ (S : Set Point) := by
  rw [Finset.coe_image, convexHull_shift]

theorem volAnalytic_shift (S : Finset Point) (v : Point) :
    volAnalytic (S.image fun x => x - u) (v - u) = volAnalytic S v := by
  simp only [volAnalytic, orderings_shift, rogers_shift]

theorem volTruncated_shift (S : Finset Point) (v : Point) (t : ℝ) :
    volTruncated (S.image fun x => x - u) (v - u) t = volTruncated S v t := by
  have three (p q : Point) : circum {v - u, p - u, q - u} = circum {v, p, q} := by
    rw [← circum_shift u {v, p, q}]
    simp only [Finset.image_insert, Finset.image_singleton]
  simp only [volTruncated, orderings_shift, hull_shift, sol_shift, dih_shift, cap_shift,
    dist_sub_right, three]

theorem sVor_shift (S : Finset Point) (v : Point) :
    sVor (S.image fun x => x - u) (v - u) = sVor S v := by
  simp only [sVor, volAnalytic_shift, hull_shift, sol_shift]

theorem sVor₀_shift (S : Finset Point) (v : Point) :
    sVor₀ (S.image fun x => x - u) (v - u) = sVor₀ S v := by
  simp only [sVor₀, volTruncated_shift, hull_shift, sol_shift]

theorem compression_shift (S : Finset Point) :
    compression (S.image fun x => x - u) = compression S := by
  simp only [compression, sum_shift, sVor_shift]

namespace Index
variable {ι : Type*} (t : Index ι) (g : ι → Point)

theorem image_shift (S : Set ι) :
    (fun i => g i - u) '' S = (fun y => y - u) '' (g '' S) := by
  rw [Set.image_image]

theorem simplexScore_shift (S : Finset ι) (i : ι) :
    t.simplexScore (fun j => g j - u) S i = t.simplexScore g S i := by
  have im : S.image (fun j => g j - u) = (S.image g).image fun x => x - u := by
    rw [Finset.image_image]
    rfl
  simp only [simplexScore, im, compression_shift, sVor_shift, sVor₀_shift]

theorem mem_simplexCell_shift (S : Finset ι) (i : ι) (x : Point) :
    x ∈ simplexCell (fun j => g j - u) S i ↔ x + u ∈ simplexCell g S i := by
  unfold simplexCell
  rw [image_shift, convexHull_shift]
  simp only [Set.mem_ofPred_eq, mem_shift, dist_shift]

theorem transfer_shift (S : Finset ι) (i : ι) :
    t.transfer (fun j => g j - u) S i = t.transfer g S i := by
  unfold transfer
  rw [volume_shift u (mem_simplexCell_shift u g S i), simplexScore_shift, image_shift,
    convexHull_shift, sol_shift]

theorem obstructed_shift (x y : Point) :
    t.obstructed (fun j => g j - u) x (y - u) ↔ t.obstructed g (x + u) y := by
  unfold obstructed
  refine exists_congr fun T => and_congr_right fun _ => ?_
  rw [image_shift, convexHull_shift, intrinsicInterior_shift]
  constructor
  · rintro ⟨z, seg, int⟩
    exact ⟨z + u, (mem_segment_shift u).mp seg, (mem_shift u).mp int⟩
  · rintro ⟨z, seg, int⟩
    refine ⟨z - u, (mem_segment_shift u).mpr ?_, ⟨z, int, rfl⟩⟩
    rwa [sub_add_cancel]

theorem visible_shift (x : Point) :
    t.visible (fun j => g j - u) x = t.visible g (x + u) := by
  have coord (i : ι) (k : Fin 3) : x k - (g i - u) k = (x + u) k - g i k := by
    simp only [PiLp.sub_apply, PiLp.add_apply]
    ring
  ext i
  simp only [visible, Set.mem_ofPred_eq, obstructed_shift, coord]

theorem assigned_shift (x : Point) (i : ι) :
    t.assigned (fun j => g j - u) x i ↔ t.assigned g (x + u) i := by
  simp only [assigned, generic, visible_shift, dist_shift]

theorem mem_cell_shift (i : ι) (x : Point) :
    x ∈ t.cell (fun j => g j - u) i ↔ x + u ∈ t.cell g i := by
  have eq : {x | t.assigned (fun j => g j - u) x i} =
      Homeomorph.addRight u ⁻¹' {x | t.assigned g x i} := by
    ext z
    exact assigned_shift u t g z i
  unfold cell
  rw [eq, ← (Homeomorph.addRight u).preimage_closure]
  rfl

/-- The Voronoi cell cancels in the score. -/
theorem score_eq (i : ι) :
    t.score g i = -4 * δoct * ((volume (t.cell g i)).toReal +
      ∑ᶠ S ∈ {S : Finset ι | S ∈ t.system ∧ i ∈ S}, t.transfer g S i) + 16 * Real.pi / 3 := by
  unfold score correction
  ring

/-- The score does not change when all vertices are translated. -/
theorem score_shift (i : ι) : t.score (fun j => g j - u) i = t.score g i := by
  simp only [score_eq, transfer_shift, volume_shift u (mem_cell_shift u t g i)]

end Index
end Shift
end Crystal.Hales
