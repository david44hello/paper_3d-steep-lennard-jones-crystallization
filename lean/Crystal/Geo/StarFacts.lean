-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Defs

/-! Finite facts about the two stars: common contacts and hexagons. -/

@[expose] public section
noncomputable section
open Finset
namespace Crystal.Geo

/-- The common contacts of two indices inside a star. -/
def common (ε ε' : ℤ) (a b : Z3) : Finset Z3 :=
  (Star ε ε').filter fun c => B a c = 9 ∧ B b c = 9

/-- Contacts in the cubic star have exactly one common contact. -/
theorem common_F : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Star ε (-ε), ∀ b ∈ Star ε (-ε),
    B a b = 9 → (common ε (-ε) a b).card = 1 := by decide +kernel

/-- Contacts in the hexagonal star that are not both basal have exactly one common contact. -/
theorem common_H : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Star ε ε, ∀ b ∈ Star ε ε,
    B a b = 9 → ¬ (a ∈ Hex ∧ b ∈ Hex) → (common ε ε a b).card = 1 := by decide +kernel

/-- Basal contacts over a triangle that carries a cap have two common contacts, one above
and one below. -/
theorem common_basal : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Hex, ∀ b ∈ Hex, B a b = 9 →
    a + b ∈ ({(3*ε, 3*ε, 0), (3*ε, -6*ε, 0), (-6*ε, 3*ε, 0)} : Finset Z3) →
    common ε ε a b = {((a + b).1/3, (a + b).2.1/3, 1), ((a + b).1/3, (a + b).2.1/3, -1)} ∧
    3 ∣ (a + b).1 ∧ 3 ∣ (a + b).2.1 ∧ (common ε ε a b).card = 2 := by decide +kernel

/-- The other basal contacts have no common contact. -/
theorem common_basal_empty : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Hex, ∀ b ∈ Hex, B a b = 9 →
    a + b ∉ ({(3*ε, 3*ε, 0), (3*ε, -6*ε, 0), (-6*ε, 3*ε, 0)} : Finset Z3) →
    common ε ε a b = ∅ := by decide +kernel

/-- Two common contacts occur only for basal contacts in the hexagonal star. -/
theorem double_cap : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    ∀ a ∈ Star ε ε', ∀ b ∈ Star ε ε', B a b = 9 →
    1 < ((Star ε ε').filter fun c => B a c = 9 ∧ B b c = 9).card →
    ε' = ε ∧ a ∈ Hex ∧ b ∈ Hex := by decide +kernel

/-- Each basal vector of the hexagonal star has exactly one basal partner with two common
contacts. -/
theorem basal_partner : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Hex,
    (Hex.filter fun b => B a b = 9 ∧ (common ε ε a b).card = 2).card = 1 := by decide +kernel

theorem exists_basal_partner : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ a ∈ Hex, ∃ b ∈ Hex, B a b = 9 ∧
    (a + b).1/3*3 = (a + b).1 ∧ (a + b).2.1/3*3 = (a + b).2.1 ∧
    ((a + b).1/3, (a + b).2.1/3, 1) ∈ Star ε ε ∧
    ((a + b).1/3, (a + b).2.1/3, -1) ∈ Star ε ε := by decide +kernel

/-- Two basal contacts generate the hexagon. -/
theorem hex_eq : ∀ a ∈ Hex, ∀ b ∈ Hex, B a b = 9 → Hex = {a, -a, b, -b, a - b, b - a} := by
  decide +kernel

theorem hex_partner : ∀ h ∈ Hex, ∃ h₁ ∈ Hex, B h h₁ = 9 ∧ h - h₁ ∈ Hex ∧ B h (h - h₁) = 9 := by
  decide +kernel

theorem hex_neg : ∀ h ∈ Hex, -h ∈ Hex := by decide +kernel

/-! ### The cubic model of the star -/

/-- The signed permutations of `(1, 1, 0)`. -/
def cuboct : Finset Z3 := ((Icc (-1) 1) ×ˢ (Icc (-1) 1) ×ˢ (Icc (-1) 1)).filter fun c =>
  c.1^2 + c.2.1^2 + c.2.2^2 = 2

/-- The dot product of integer triples. -/
def dotz (a b : Z3) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

theorem cuboct_card : cuboct.card = 12 := by decide +kernel

theorem cuboct_contacts : cuboct.filter (fun c => dotz c (1, 1, 0) = 1) =
    {(1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)} := by decide +kernel

/-- The four contacts of a vertex give the corners of a rectangle with squared sides 8 and 16. -/
theorem cuboct_rectangle :
    (cuboct.filter fun c => dotz c (1, 1, 0) = 1).image (fun c => 2 • c - (1, 1, 0)) =
      {(1, -1, 2), (1, -1, -2), (-1, 1, 2), (-1, 1, -2)} ∧
    dotz ((1, -1, 2) - (-1, 1, 2)) ((1, -1, 2) - (-1, 1, 2)) = 8 ∧
    dotz ((1, -1, 2) - (1, -1, -2)) ((1, -1, 2) - (1, -1, -2)) = 16 ∧
    dotz ((1, -1, 2) - (-1, 1, 2)) ((1, -1, 2) - (1, -1, -2)) = 0 ∧
    ((1, -1, 2) : Z3) - (1, -1, -2) = (-1, 1, 2) - (-1, 1, -2) := by decide +kernel

/-- The two reflections of the rectangle preserve the star and fix the vertex. -/
theorem cuboct_reflections :
    cuboct.image (fun c => (c.2.1, c.1, c.2.2)) = cuboct ∧
    cuboct.image (fun c => (c.1, c.2.1, -c.2.2)) = cuboct ∧
    (fun c : Z3 => (c.2.1, c.1, c.2.2)) (1, 1, 0) = (1, 1, 0) ∧
    (fun c : Z3 => (c.1, c.2.1, -c.2.2)) (1, 1, 0) = (1, 1, 0) ∧
    (fun c : Z3 => (c.2.1, c.1, c.2.2)) (1, -1, 2) = (-1, 1, 2) ∧
    (fun c : Z3 => (c.2.1, c.1, c.2.2)) (1, -1, -2) = (-1, 1, -2) ∧
    (fun c : Z3 => (c.1, c.2.1, -c.2.2)) (1, -1, 2) = (1, -1, -2) ∧
    (fun c : Z3 => (c.1, c.2.1, -c.2.2)) (-1, 1, 2) = (-1, 1, -2) := by decide +kernel

end Crystal.Geo
