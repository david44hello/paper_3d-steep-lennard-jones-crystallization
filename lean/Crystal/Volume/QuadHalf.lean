-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.QuadFace
import Mathlib

/-!
# Faces lie in open half-spheres

The sum of the determinants with all oriented sides of a face is a linear functional that is
positive on the closed face.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open Hales Module
open scoped Classical

section
variable {g : Point ≃ₗᵢ[ℝ] Point} {w : Geo.Z3 → Point} {I : Finset Geo.Z3}
  {S : Finset (Geo.Z3 × Geo.Z3)}

/-- The determinant with a fixed side is linear in the third vector. -/
theorem vol_add (a b : Geo.Z3) (x z : Point) :
    vol g w a b (x + z) = vol g w a b x + vol g w a b z := by
  have := vol_comb g w a b 1 1 x z
  rwa [one_smul, one_smul, one_mul, one_mul] at this

variable (g w S)

/-- The sum of the determinants with the oriented sides `S`. -/
def sideSum : Point →ₗ[ℝ] ℝ where
  toFun x := ∑ s ∈ S, vol g w s.1 s.2 x
  map_add' x z := by simp only [vol_add, Finset.sum_add_distrib]
  map_smul' α x := by simp only [vol_smul, Finset.mul_sum, RingHom.id_apply, smul_eq_mul]

variable {g w S}

/-- Only the center lies in the planes of all sides of a face. -/
theorem Face.eq_zero (face : Face g w I S) (signed : Signed g w I) {x : Point}
    (zero : ∀ s ∈ S, vol g w s.1 s.2 x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := face.nonempty
  obtain ⟨c, hc, sign⟩ := face.next s hs
  obtain ⟨d, hd, sign'⟩ := face.next _ hc
  obtain ⟨m₁, m₂⟩ := face.mem s hs
  have mc := (face.mem _ hc).2
  have md := (face.mem _ hd).2
  have pos := signed.pos m₁ m₂ mc sign
  have pos' := signed.pos m₂ mc md sign'
  -- the point is a multiple of the second vertex of the side
  have rule := cramer g w s.1 s.2 c x
  rw [zero _ hc, zero _ hs, zero_smul, zero_smul, zero_add, add_zero] at rule
  have next := congrArg (vol g w c d) rule
  rw [vol_smul, vol_smul, zero _ hd, mul_zero, vol_cycle] at next
  have coefficient : vol g w c s.1 x = 0 :=
    (mul_eq_zero.mp next.symm).resolve_right pos'.ne'
  rw [coefficient, zero_smul] at rule
  exact (smul_eq_zero.mp rule).resolve_left pos.ne'

/-- A closed face lies in an open half-sphere. -/
theorem Face.half_sphere (face : Face g w I S) (signed : Signed g w I) :
    ∃ u : Point, ∀ x ∈ closedFace g w S, 0 < inner ℝ u x.val := by
  refine ⟨(InnerProductSpace.toDual ℝ Point).symm (sideSum g w S).toContinuousLinearMap,
    fun x hx => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change 0 < ∑ s ∈ S, vol g w s.1 s.2 x.val
  refine (Finset.sum_nonneg hx).lt_of_ne' fun sum => ?_
  have origin := face.eq_zero signed ((Finset.sum_eq_zero_iff_of_nonneg hx).mp sum)
  have one : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [origin, norm_zero] at one
  exact zero_ne_one one

end

end Crystal.Volume
