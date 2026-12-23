-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Crystallization for steep Lennard-Jones potentials: the statements

This file states Theorems 1.1, 1.2, 1.3 and 6.1 with every definition they need. It imports only
Mathlib. The hypotheses are published theorems of others:

* `ScoreFacts`: facts about the packing score in T. C. Hales, A proof of the Kepler conjecture,
  Ann. of Math. 162 (2005), 1065-1185. Its definition uses formulas from T. C. Hales,
  Sphere packings I, Discrete Comput. Geom. 17 (1997), 1-51 (pages from arXiv:math/9811073);
* `ContactFacts`: T. C. Hales, A proof of Fejes Tóth's conjecture on sphere packings with kissing
  number twelve, arXiv:1209.6043, and the kissing number in dimension three;
* `RieszTransfer`: S. V. Borodachov, D. P. Hardin and E. B. Saff, Asymptotics for discrete weighted
  minimal Riesz energy problems on rectifiable sets, Trans. Amer. Math. Soc. 360 (2008), 1559-1580
  (pages from arXiv:math-ph/0602025).
-/

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped MeasureTheory NNReal Classical

/-! ## Periodic sets, energies and the two crystals -/

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Potential := ℝ → ℝ
/-- The Lennard-Jones potential with exponents `b s` and `s`, the Gaussian, the inverse power. -/
def lj (b s r : ℝ) := r ^ (-(b*s)) - b * r ^ (-s)
def gauss (α r : ℝ) := Real.exp (-α * r^2)
def power (k r : ℝ) := r ^ (-k)

/-- A periodic set: a nonempty finite set of representatives in a half-open cell. The period and
the number of representatives are arbitrary. -/
structure Periodic where
  origin : Point
  frame : Point ≃ₗ[ℝ] Point
  reps : Finset Point
  inhabitedCell : reps.Nonempty
  inCell : ∀ x ∈ reps, ∀ i, (frame.symm (x - origin)) i ∈ Set.Ico (0 : ℝ) 1

def Periodic.shift (X : Periodic) (j : Fin 3 → ℤ) : Point :=
  X.frame (WithLp.toLp 2 fun i => (j i : ℝ))
def Periodic.sites (X : Periodic) : Set Point :=
  {x | ∃ y ∈ X.reps, ∃ j, x = y + X.shift j}
def Periodic.n (X : Periodic) := X.reps.card
def Periodic.cellVolume (X : Periodic) : ℝ := |LinearMap.det X.frame.toLinearMap|
/-- The volume per particle. -/
def Periodic.volume (X : Periodic) : ℝ := X.cellVolume / X.n
/-- Half the sum of the interactions of `x` with the other points of `S`. -/
def pointedEnergy (W : Potential) (S : Set Point) (x : Point) : ℝ :=
  (∑' y : {y // y ∈ S ∧ y ≠ x}, W (dist x y.val)) / 2
def siteEnergy (W : Potential) (S : Set Point) : ℝ := pointedEnergy W S 0
def Periodic.total (X : Periodic) (W : Potential) : ℝ :=
  ∑ x ∈ X.reps, pointedEnergy W X.sites x
/-- The energy per particle. -/
def Periodic.energy (X : Periodic) (W : Potential) : ℝ := X.total W / X.n
/-- The enthalpy per particle at pressure `p`, and its infimum over all periodic sets. -/
def enthalpy (W : Potential) (p : ℝ) (X : Periodic) := X.energy W + p * X.volume
def bulk (W : Potential) (p : ℝ) := ⨅ X : Periodic, enthalpy W p X
/-- Congruence by a rigid motion. Reflections are allowed. -/
def congruent (A B : Set Point) : Prop := ∃ f : Point ≃ᵢ Point, f '' A = B

/-- The face-centered cubic lattice with nearest neighbors at distance `z`. -/
def fcc (z : ℝ) : Set Point :=
  {x | ∃ j : Fin 3 → ℤ, Even (j 0 + j 1 + j 2) ∧
    ∀ i, x i = z * (j i : ℝ) / Real.sqrt 2}
/-- The hexagonal close packing with basal spacing `a` and layer separation `d`. -/
def hcp (a d : ℝ) : Set Point :=
  {x | ∃ i j k : ℤ, ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
    x 0 = a * ((i : ℝ) + (j : ℝ)/2 + t/2) ∧
    x 1 = a * (Real.sqrt 3 / 2) * ((j : ℝ) + t/3) ∧
    x 2 = d * (2 * (k : ℝ) + t)}

/-- The transition pressure `pStar`, the pressure `pAx` of the ideal axial ratio, and as functions
of the pressure the FCC spacing `f` and the HCP spacings `a`, `d`. -/
structure Branches where
  (pStar pAx : ℝ)
  (f a d : ℝ → ℝ)
/-- The two crystals at pressure `p`, their volumes per particle and the HCP axial ratio. -/
def Branches.F (D : Branches) (p : ℝ) := fcc (D.f p)
def Branches.H (D : Branches) (p : ℝ) := hcp (D.a p) (D.d p)
def Branches.vF (D : Branches) (p : ℝ) : ℝ := (D.f p)^3 / Real.sqrt 2
def Branches.vH (D : Branches) (p : ℝ) : ℝ := Real.sqrt 3 / 2 * (D.a p)^2 * D.d p
def Branches.axis (D : Branches) (p : ℝ) : ℝ := 2 * D.d p / D.a p

/-! ## Normalized models, charts and cuts -/

/-- The ideal axial ratio, and the volume per particle of close packings with contact length one. -/
def ideal := Real.sqrt (8/3 : ℝ)
def vCell := 1 / Real.sqrt 2
/-- A normalized interaction: `r ^ (-b s) - u r ^ (-s)`, or a Gaussian. The numbers `zF` and
`z₁`, `z₂` are contact lengths of an FCC and an HCP crystal. The condition `Model.relaxed` says that
they minimize the enthalpy among lengths near one. -/
structure Model where
  (b s u : ℝ)
  gaussian : Bool
  (zF z₁ z₂ : ℝ)

namespace Model
def W (A : Model) (r : ℝ) : ℝ :=
  if A.gaussian then Real.exp (-A.s * (r^2 - 1))
  else r ^ (-(A.b*A.s)) - A.u * r ^ (-A.s)
/-- The normalized pressure. It balances the first two shells at contact length one. -/
def P (A : Model) : ℝ :=
  if A.gaussian then 4 * A.s * (1 + Real.exp (-A.s)) / vCell
  else A.s * (A.b * (2 + (Real.sqrt 2) ^ (-(A.b*A.s))) -
    A.u * (2 + (Real.sqrt 2) ^ (-A.s))) / vCell
/-- The sizes of the two terms of the interaction at distance `√6`, added, as in Section 3.1 of the paper.
For the Gaussian it is the value there. This is the unit of the interface cost. -/
def J (A : Model) : ℝ :=
  if A.gaussian then Real.exp (-A.s * ((Real.sqrt 6)^2 - 1))
  else (Real.sqrt 6) ^ (-(A.b*A.s)) + A.u * (Real.sqrt 6) ^ (-A.s)
/-- The layer separation of HCP with basal contacts `a` and sloping contacts `z`, and the
enthalpies per particle of the two crystals. -/
def layer (a z : ℝ) := Real.sqrt (z^2 - a^2/3)
def HF (A : Model) (z : ℝ) := siteEnergy A.W (fcc z) + A.P * (z^3 / Real.sqrt 2)
def HH (A : Model) (a z : ℝ) := siteEnergy A.W (hcp a (layer a z)) +
  A.P * (Real.sqrt 3 / 2 * a^2 * layer a z)
def gF (A : Model) := A.HF A.zF
def gH (A : Model) := A.HH A.z₁ A.z₂
def best (A : Model) := min A.gF A.gH
/-- The range of parameters. The upper bound on `u` says that the pressure is nonnegative. -/
def allowed (A : Model) : Prop :=
  1 < A.b ∧ 4 < A.s ∧
  (A.gaussian = false → 0 ≤ A.u ∧ A.u ≤
    A.b * (2 + (Real.sqrt 2) ^ (-(A.b*A.s))) / (2 + (Real.sqrt 2) ^ (-A.s)))
/-- The contact lengths minimize the enthalpies among all lengths within `r / s` of one. -/
def relaxed (A : Model) (r : ℝ) : Prop :=
  |A.zF - 1| ≤ r / A.s ∧ |A.z₁ - 1| ≤ r / A.s ∧ |A.z₂ - 1| ≤ r / A.s ∧
  (∀ z : ℝ, |z-1| ≤ r / A.s → A.gF ≤ A.HF z) ∧
  ∀ a z : ℝ, |a-1| ≤ r / A.s → |z-1| ≤ r / A.s → A.gH ≤ A.HH a z
end Model

/-- Constants of a cut: contact tolerance `δ`, separation loss `η`, distance `L` to the border,
radius `collar` and accuracy `ε` of the charts, relaxation box, multiplicity `count`. -/
structure Charts where
  (δ η L collar ε box count : ℝ)
def Charts.valid (C : Charts) : Prop :=
  0 < C.δ ∧ C.δ < 1/100 ∧ 0 < C.η ∧ C.η < C.δ/4 ∧
  4 ≤ C.L ∧ C.L + 5 ≤ C.collar ∧ 0 < C.ε ∧ C.ε ≤ 1/100 ∧
  0 < C.box ∧ C.box < 1 ∧ 0 < C.count

/-- The close-packed layers with contact length one, stacked by the layer word `σ`. This is a Barlow
packing if neighbouring letters of `σ` are different, as `chartAt` demands. -/
def barlow (σ : ℤ → Fin 3) : Set Point :=
  {x | ∃ i j k : ℤ, x 0 = (i : ℝ) + (j : ℝ)/2 + (σ k).val / (2 : ℝ) ∧
    x 1 = Real.sqrt 3 / 2 * ((j : ℝ) + (σ k).val / (3 : ℝ)) ∧
    x 2 = (k : ℝ) * Real.sqrt (2/3)}
/-- Near `x` the set `S` is matched to a Barlow packing with error at most `C.ε`. The point `x` goes to
the point 0 of the packing, whose star is cubic or hexagonal as `cubic` says. -/
def chartAt (C : Charts) (S : Set Point) (x : Point) (cubic : Bool) : Prop :=
  ∃ (σ : ℤ → Fin 3) (f : Point ≃ᵢ Point) (U : Set Point) (φ : Point → Point),
    σ 0 = 0 ∧ (∀ k, σ k ≠ σ (k+1)) ∧ (cubic = true ↔ σ (-1) ≠ σ 1) ∧
    f x = 0 ∧ φ x = 0 ∧ U ⊆ S ∧ S ∩ Metric.closedBall x C.collar ⊆ U ∧
    Set.InjOn φ U ∧ φ '' U ⊆ barlow σ ∧
    barlow σ ∩ Metric.closedBall 0 C.collar ⊆ φ '' U ∧
    ∀ y ∈ U, dist (f y) (φ y) ≤ C.ε

/-- The data of a cut of a periodic set: `Y` is the set in an enlarged cell, `Z` keeps some of its
points, `G` is the regular part of `Z` with types `cubic`, and `nbr` lists the contacts. The
condition `Cut.valid` says that the data have these meanings. -/
structure Cut where
  (Y Z : Periodic)
  G : Set Point
  cubic : Point → Bool
  nbr : Point → Finset Point

namespace Cut
/-- The regular, the exceptional and the deficient points of `Z` in one cell. The numbers `m` and
`bad` count the deleted and the exceptional points. -/
def regular (K : Cut) := K.Z.reps.filter (· ∈ K.G)
def exceptional (K : Cut) := K.Z.reps.filter (· ∉ K.G)
def deficient (K : Cut) := K.Z.reps.filter fun x => (K.nbr x).card < 12
def m (K : Cut) : ℝ := K.Y.n - (K.Z.n : ℝ)
def bad (K : Cut) : ℝ := K.exceptional.card
/-- Regular points of different type. The border consists of the exceptional points and of the
regular points with a contact of different type. -/
def unlike (K : Cut) (x y : Point) : Prop := x ∈ K.G ∧ y ∈ K.G ∧ K.cubic x ≠ K.cubic y
def border (K : Cut) (x : Point) : Prop :=
  x ∈ K.Z.sites ∧ (x ∉ K.G ∨ ∃ y ∈ K.nbr x, K.unlike x y)
def near (K : Cut) (C : Charts) (x : Point) : Prop :=
  ∃ y, K.border y ∧ dist x y ≤ C.L
/-- The basal contacts of a hexagonal star are those with a nearly antipodal contact. -/
def basal (K : Cut) (x y : Point) : Prop := ∃ z ∈ K.nbr x, dist y z > 1.95
/-- The reference length of a contact: one near the border, otherwise the relaxed length. -/
def reference (K : Cut) (C : Charts) (A : Model) (x y : Point) : ℝ :=
  if K.near C x ∨ K.near C y then 1 else
  if K.cubic x then A.zF else if K.basal x y then A.z₁ else A.z₂
/-- The number of contacts between regular points of different type, per cell. -/
def M (K : Cut) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if K.unlike x y then (1 : ℝ) else 0) / 2
/-- The squared strain of the contacts that touch a regular point, per cell. -/
def Q (K : Cut) (C : Charts) (A : Model) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if x ∈ K.G ∨ y ∈ K.G then
    (dist x y - K.reference C A x y)^2 else 0) / 2
/-- The bulk cost of the regular points of the losing type, and the enthalpy of the whole set
above the better crystal, both per cell. -/
def gaps (K : Cut) (A : Model) : ℝ :=
  ∑ x ∈ K.regular, ((if K.cubic x then A.gF else A.gH) - A.best)
def excess (K : Cut) (A : Model) : ℝ :=
  K.Y.total A.W + A.P * K.Y.cellVolume - K.Y.n * A.best

/-- `K` is a cut of `X`: the kept points are separated, contacts have length at most
`(1 + δ) / (1 + η)`, every regular point has twelve contacts and a chart, and the number of
exceptional points is at most a multiple of the number of deficient ones. -/
def valid (K : Cut) (C : Charts) (X : Periodic) : Prop :=
  K.Y.sites = X.sites ∧ (∀ j, ∃ i, K.Y.shift j = X.shift i) ∧
  K.Y.frame = K.Z.frame ∧ K.Y.origin = K.Z.origin ∧ K.Z.reps ⊆ K.Y.reps ∧
  (∀ x ∈ K.Z.sites, ∀ y ∈ K.Z.sites, x ≠ y → 1 / (1 + C.η) ≤ dist x y) ∧
  K.G ⊆ K.Z.sites ∧
  (∀ x j, (x + K.Z.shift j ∈ K.G ↔ x ∈ K.G) ∧ K.cubic (x + K.Z.shift j) = K.cubic x) ∧
  (∀ x ∈ K.Z.sites, ∀ y, y ∈ K.nbr x ↔ y ∈ K.Z.sites ∧ x ≠ y ∧
    (1 + C.η) * dist x y ≤ 1 + C.δ) ∧
  (∀ x ∈ K.Z.sites, (K.nbr x).card ≤ 12) ∧
  (∀ x ∈ K.G, (K.nbr x).card = 12 ∧ chartAt C K.Z.sites x (K.cubic x)) ∧
  K.bad ≤ C.count * K.deficient.card
/-- The quantitative inequality: the excess enthalpy pays for deleted and exceptional points, for
strain, for contacts between different types and for half of the bulk cost of the losing type. -/
def bound (K : Cut) (C : Charts) (A : Model) (c : ℝ) : Prop :=
  c * (1 + A.P) * (K.m + K.bad + K.Q C A) + c * A.J * K.M + K.gaps A / 2 ≤ K.excess A

/-- One end of the pair `x`, `y` lies within `L` of `S`. -/
def closeTo (C : Charts) (S : Set Point) (x y : Point) : Prop :=
  ∃ z ∈ S, min (dist x z) (dist y z) ≤ C.L
/-- The length errors of the contacts near both the regular and the exceptional points, per period
cell. The radius `C.L` is at least four, so all edges of a tetrahedron or octahedron with vertices
of both kinds are included. -/
def boundary (K : Cut) (C : Charts) : ℝ :=
  (∑ x ∈ K.Z.reps, ∑ y ∈ K.nbr x, if closeTo C K.G x y ∧
    closeTo C (K.Z.sites \ K.G) x y then |dist x y - 1| else 0) / 2
/-- All points within distance `C.L + 2` of a regular point have twelve contacts. So no tetrahedron
or octahedron at a regular point lacks an edge in the contact graph. -/
def collared (K : Cut) (C : Charts) : Prop :=
  ∀ x ∈ K.G, ∀ y ∈ K.Z.sites, dist x y ≤ C.L + 2 → (K.nbr y).card = 12
/-- The tetrahedra and octahedra of the contact graph: four points in mutual contact, or six points
each of which is in contact with all others but one. -/
def cell (K : Cut) (S : Finset Point) : Prop :=
  (S : Set Point) ⊆ K.Z.sites ∧
    ((S.card = 4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ K.nbr x) ∨
      (S.card = 6 ∧ ∀ x ∈ S, ∃! y, y ∈ S ∧ y ≠ x ∧ y ∉ K.nbr x))
open MeasureTheory in
/-- The volume `V_x`: every cell gives equal shares of its volume to its vertices. The number
`shares` is the sum of these volumes over the regular points of one period cell. -/
def share (K : Cut) (x : Point) : ℝ :=
  ∑ᶠ S ∈ {S : Finset Point | K.cell S ∧ x ∈ S},
    (volume (convexHull ℝ (S : Set Point))).toReal / S.card
def shares (K : Cut) : ℝ := ∑ x ∈ K.regular, K.share x
/-- The localized volume bound of Proposition 5.1 with the constant `K₀` at the boundary. -/
def localized (K : Cut) (C : Charts) (c K₀ : ℝ) : Prop :=
  vCell * K.bad + K.shares + c * K.deficient.card + K₀ * K.boundary C ≤ K.Y.cellVolume
end Cut

/-- The inequalities of Theorem 6.1 with the constants `C`, `c` and `K₀`: for all large `s`, all
allowed models with the ratio `b` that are relaxed in the box `C.box`, and all periodic sets, both
inequalities hold on the same cut. -/
def cutBound (b : ℝ) (C : Charts) (c K₀ : ℝ) : Prop :=
  C.valid ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
    A.relaxed C.box → ∀ X : Periodic, ∃ K : Cut,
      K.valid C X ∧ K.collared C ∧ K.localized C c K₀ ∧ K.bound C A c
/-- The conclusion of Theorem 6.1. The contact tolerance, the constants of the charts and the box,
given by `D`, depend only on `b`. The separation loss `η`, the multiplicity `count` and `c` depend
also on the constant `K₀` of Proposition 5.1. -/
def periodicBound (b : ℝ) : Prop :=
  ∃ D : Charts, ∀ K₀ : ℝ, 0 < K₀ → ∃ η count c : ℝ,
    cutBound b {D with η := η, count := count} c K₀

/-! ## Physical pressure -/

/-- Normalized models along the physical pressure, with their units of length. The field `slopeU`
does not occur in the statements below. -/
structure PathData where
  model : ℝ → Model
  (unitLength slopeU : ℝ → ℝ)
/-- The factors that change physical into normalized energies, and normalized into physical
pressures. -/
def PathData.scale (T : PathData) (b s p : ℝ) := (T.unitLength p) ^ (b*s)
def PathData.dilation (T : PathData) (b s p : ℝ) := (T.unitLength p) ^ (-(b*s)-3)
/-- At pressure `p` the normalized model `T.model p` is the Lennard-Jones interaction in units of
length `T.unitLength p`, and the crystals of `D` are its relaxed crystals. The last field changes
units in the cut inequality and identifies the sets without any defect or strain. -/
structure AtPressure (b s p : ℝ) (D : Branches) (T : PathData) (C : Charts) : Prop where
  ratio : (T.model p).b = b
  exponent : (T.model p).s = s
  family : (T.model p).gaussian = false
  admissible : (T.model p).allowed
  relaxation : (T.model p).relaxed C.box
  unit_pos : 0 < T.unitLength p
  weight : (T.model p).u = b * (T.unitLength p) ^ ((b-1)*s)
  pressure : p = (T.model p).P * T.dilation b s p
  spacings : D.f p = T.unitLength p * (T.model p).zF ∧
    D.a p = T.unitLength p * (T.model p).z₁ ∧
    D.d p = T.unitLength p * Model.layer (T.model p).z₁ (T.model p).z₂
  positive : 0 < D.f p ∧ 0 < D.a p ∧ 0 < D.d p
  fccCell : ∃ X : Periodic, X.sites = D.F p ∧ X.volume = D.vF p
  hcpCell : ∃ X : Periodic, X.sites = D.H p ∧ X.volume = D.vH p
  fccCost : ∀ X : Periodic, congruent X.sites (D.F p) →
    T.scale b s p * enthalpy (lj b s) p X = (T.model p).gF
  hcpCost : ∀ X : Periodic, congruent X.sites (D.H p) →
    T.scale b s p * enthalpy (lj b s) p X = (T.model p).gH
  transport : ∀ X : Periodic, ∃ U : Periodic,
    U.sites = (fun x : Point => (T.unitLength p)⁻¹ • x) '' X.sites ∧
    ∀ K : Cut, K.valid C U →
      K.excess (T.model p) = K.Y.n *
        (T.scale b s p * enthalpy (lj b s) p X - (T.model p).best) ∧
      (K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C (T.model p) = 0 →
        congruent X.sites (D.H p) ∨ congruent X.sites (D.F p))

/-- The leading terms of the transition pressure and of the relative volume jump. -/
def normalizedLead (b s : ℝ) := 2*b*s/vCell
def scaleLead (b s : ℝ) := b ^ (b/(b-1)) * ideal ^ (b*s+3)
def pressureLead (b s : ℝ) := normalizedLead b s * scaleLead b s
def volumeLead (b s : ℝ) := (b-1)/(2*b^2*s) * ideal ^ (-(b*s))
/-- `X` minimizes the enthalpy per particle; `S` is a minimizer; `S` is the only minimizer up to
rigid motions. -/
def minimizes (b s p : ℝ) (X : Periodic) : Prop :=
  enthalpy (lj b s) p X = bulk (lj b s) p
def occurs (b s p : ℝ) (S : Set Point) : Prop :=
  ∃ X : Periodic, X.sites = S ∧ minimizes b s p X
def winners (b s p : ℝ) (S : Set Point) : Prop :=
  occurs b s p S ∧ ∀ X : Periodic, minimizes b s p X ↔ congruent X.sites S

/-! ## Finite clusters, cubes, local order and the Riesz energy -/

/-- The sum over ordered pairs of distinct points. The energy counts each pair once. -/
def pairSum {E : Type} [MetricSpace E] (W : Potential) (S : Finset E) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, W (dist x y)
def finiteEnergy (W : Potential) (S : Finset Point) := pairSum W S / 2
/-- Energies of `n` points in space and their infimum; `n ^ (2/3)`. -/
def freeValues (W : Potential) (n : ℕ) : Set ℝ :=
  {e | ∃ S : Finset Point, S.card = n ∧ finiteEnergy W S = e}
def freeMin (W : Potential) (n : ℕ) := sInf (freeValues W n)
def areaScale (n : ℕ) : ℝ := (n : ℝ) ^ (2/3 : ℝ)
/-- Energies per particle of `n` points in a cube and their infimum. The side lengths `L n` of the
cubes have volume `w` per particle in the limit. -/
def cube (L : ℝ) : Set Point := {x | ∀ i, x i ∈ Set.Icc 0 L}
def inBox (n : ℕ) (L : ℝ) (S : Finset Point) : Prop :=
  S.card = n ∧ (S : Set Point) ⊆ cube L
def boxValues (W : Potential) (n : ℕ) (L : ℝ) : Set ℝ :=
  {e | ∃ S : Finset Point, inBox n L S ∧ finiteEnergy W S / n = e}
def boxMin (W : Potential) (L : ℕ → ℝ) (n : ℕ) := sInf (boxValues W n (L n))
def sizes (w : ℝ) (L : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < L n) ∧ Tendsto (fun n => L n ^ 3 / (n : ℝ)) atTop (𝓝 w)
/-- The supremum of `h(p) - p w` over `p ≥ 0`, where `h` is the infimum of the enthalpy. -/
def dualEnergy (W : Potential) (w : ℝ) : ℝ :=
  sSup {e | ∃ p : ℝ, 0 ≤ p ∧ e = bulk W p - p * w}
/-- The FCC fraction at coexistence and volume `w` per particle. -/
def lever (D : Branches) (w : ℝ) :=
  (D.vH D.pStar - w) / (D.vH D.pStar - D.vF D.pStar)

/-- Around `x` the set `S` is matched on the ball of radius `R`, in both directions and with error
less than `ε`, to a congruent copy of `T`. The matching may use points just outside the ball. -/
def matchesAt (S : Finset Point) (x : Point) (T : Set Point) (R ε : ℝ) : Prop :=
  ∃ U : Set Point, congruent T U ∧ x ∈ U ∧ ∃ A B : Set Point,
    A ⊆ ↑S ∧ B ⊆ U ∧ (↑S ∩ Metric.closedBall x R : Set Point) ⊆ A ∧
    U ∩ Metric.closedBall x R ⊆ B ∧ ∃ f : Point → Point,
      Set.BijOn f A B ∧ f x = x ∧ ∀ y ∈ A, dist y (f y) < ε
def frequency (S : Finset Point) (n : ℕ) := (S.card : ℝ) / n
/-- For every `R` and `ε` the fraction of points without a match to a winning crystal tends to
zero. -/
def localOrder (S : ℕ → Finset Point) (win : Set Point → Prop) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε →
    Tendsto (fun n => frequency ((S n).filter fun x =>
      ¬ ∃ T, win T ∧ matchesAt (S n) x T R ε) n) atTop (𝓝 0)
/-- The crystals that win at pressure `p`: HCP up to `pStar`, FCC from `pStar` on. -/
def winning (D : Branches) (p : ℝ) (T : Set Point) : Prop :=
  (p ≤ D.pStar ∧ T = D.H p) ∨ (D.pStar ≤ p ∧ T = D.F p)
/-- Sequences of `n` points in the cubes, and their energies per particle. -/
def samples (L : ℕ → ℝ) (S : ℕ → Finset Point) :=
  ∀ᶠ n in atTop, inBox n (L n) (S n)
def specific (W : Potential) (S : ℕ → Finset Point) (n : ℕ) :=
  finiteEnergy W (S n) / n
/-- Up to a vanishing fraction, the points of `F n` see the FCC crystal at coexistence and the
other points of `S n` see the HCP crystal. -/
def classified (D : Branches) (S F : ℕ → Finset Point) : Prop :=
  (∀ n, F n ⊆ S n) ∧ ∀ R ε : ℝ, 0 < R → 0 < ε →
    Tendsto (fun n => frequency ((S n).filter fun x =>
      ¬ matchesAt (S n) x (if x ∈ F n then D.F D.pStar else D.H D.pStar) R ε) n)
      atTop (𝓝 0)

/-- FCC with volume `w` per particle and its energy per particle. -/
def fccAt (w : ℝ) := fcc ((Real.sqrt 2 * w) ^ (1/3 : ℝ))
def fccEnergy (W : Potential) (w : ℝ) := siteEnergy W (fccAt w)
/-- FCC is the unique periodic minimizer of the energy at volume `w` per particle. -/
def periodicFCC (W : Potential) (w : ℝ) : Prop :=
  (∃ X : Periodic, X.volume = w ∧ X.sites = fccAt w ∧ X.energy W = fccEnergy W w) ∧
    ∀ X : Periodic, X.volume = w → fccEnergy W w ≤ X.energy W ∧
      (X.energy W = fccEnergy W w ↔ congruent X.sites (fccAt w))

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- The minimal Riesz energy of `n` distinct points of `A`, as an ordered pair sum, and this
minimum divided by `n ^ (1 + k/3)`. -/
def rieszMin {d : ℕ} (A : Set (Ambient d)) (k : ℝ) (n : ℕ) :=
  sInf {e | ∃ S : Finset (Ambient d), S.card = n ∧ (S : Set (Ambient d)) ⊆ A ∧
    pairSum (power k) S = e}
def rieszScaled {d : ℕ} (A : Set (Ambient d)) (k : ℝ) (n : ℕ) :=
  (n : ℝ) ^ (-1-k/3) * rieszMin A k n
/-- The zeta function of FCC with volume one per particle. -/
def unitZeta (k : ℝ) :=
  ∑' y : {y // y ∈ fccAt 1 ∧ y ≠ 0}, power k (dist (0 : Point) y.val)

end Crystal

/-! ## The packing score

Definitions of Hales, A proof of the Kepler conjecture, for packings of balls of radius one. The
numbers and pages in this part refer to that paper unless another source is named. The score is
defined for labelled vertices with the indexing sets of Section 4.1. In a packing each vertex is
its own label. -/

namespace Crystal.Hales
open MeasureTheory
open scoped Classical RealInnerProductSpace

/-- Definition 2.1, p. 1076. -/
def t₀ : ℝ := 251 / 200
/-- Sphere packings I, (8.5.2), p. 35. -/
def δoct : ℝ := (-3 * Real.pi + 12 * Real.arccos (1 / Real.sqrt 3)) / Real.sqrt 8
/-- Definition 1.6, p. 1070. -/
def pt : ℝ := 4 * Real.arctan (Real.sqrt 2 / 5) - Real.pi / 3
/-- Packings of balls of radius one, given by their centers, and saturated packings. -/
def Packing (Λ : Set Point) : Prop := ∀ v ∈ Λ, ∀ w ∈ Λ, dist v w < 2 → v = w
def Saturated (Λ : Set Point) : Prop := Packing Λ ∧ ∀ x : Point, ∃ v ∈ Λ, dist x v < 2
/-- The length of the diagonal of a strict quarter, Definition 2.3, p. 1076. -/
def Long (v w : Point) : Prop := 2 * t₀ < dist v w ∧ dist v w < Real.sqrt 8
/-- Quasi-regular triangles and tetrahedra, Definitions 2.2 and 2.3, p. 1076. -/
def Quasi (Λ : Set Point) (S : Finset Point) : Prop :=
  ↑S ⊆ Λ ∧ ∀ v ∈ S, ∀ w ∈ S, dist v w ≤ 2 * t₀
/-- A strict quarter with diagonal `{a, b}`, Definition 2.3, p. 1076. -/
def QuarterAlong (Λ : Set Point) (a b : Point) (S : Finset Point) : Prop :=
  ↑S ⊆ Λ ∧ S.card = 4 ∧ a ∈ S ∧ b ∈ S ∧ Long a b ∧
    ∀ v ∈ S, ∀ w ∈ S, ({v, w} : Finset Point) ≠ {a, b} → dist v w ≤ 2 * t₀
def StrictQuarter (Λ : Set Point) (S : Finset Point) : Prop := ∃ a b, QuarterAlong Λ a b S
/-- Definition 2.4, p. 1077. -/
def Overlap (S T : Finset Point) : Prop :=
  (interior (convexHull ℝ (S : Set Point)) ∩ interior (convexHull ℝ (T : Set Point))).Nonempty
/-- Definition 2.7, p. 1077. -/
def anchors (Λ : Set Point) (a b : Point) : Set Point :=
  {v | v ∈ Λ ∧ v ≠ a ∧ v ≠ b ∧ dist v a ≤ 2 * t₀ ∧ dist v b ≤ 2 * t₀}
/-- The octahedron `O` is quartered along `{a, b}` by the four members of `F`, Definition 2.5,
p. 1077. -/
def Quartered (Λ : Set Point) (O : Finset Point) (a b : Point)
    (F : Finset (Finset Point)) : Prop :=
  O.card = 6 ∧ F.card = 4 ∧ (∀ S ∈ F, QuarterAlong Λ a b S) ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Overlap S T) ∧ F.biUnion id = O
/-- The lexicographic order of the coordinates, and the choice of a diagonal with the smallest
endpoint, Remark 2.6, p. 1077. -/
def lexLE (v w : Point) : Prop :=
  toLex (fun i : Fin 3 => v i) ≤ toLex (fun i : Fin 3 => w i)
def Selected (Λ : Set Point) (O : Finset Point) (a b : Point) : Prop :=
  ∃ e ∈ ({a, b} : Finset Point), ∀ a' b' F', Quartered Λ O a' b' F' → lexLE e a' ∧ lexLE e b'
/-- The dihedral angle of the simplex `{a, b, v, w}` along the edge `{a, b}`. -/
def dih (a b v w : Point) : ℝ :=
  InnerProductGeometry.angle
    ((v - a) - (⟪b - a, v - a⟫ / ‖b - a‖ ^ 2) • (b - a))
    ((w - a) - (⟪b - a, w - a⟫ / ‖b - a‖ ^ 2) • (b - a))

/-- The Q-system, Definition 2.8, pp. 1077-1078, with the five clauses in the printed order. Clause
5(b) is misprinted: the angles must be those of the two quarters `{v₁, v₃, v₂, v₄}` and
`{v₁, v₃, v₄, v₅}`, as in the proof of Lemma 2.37, Case 2, p. 1087, and not those of
`{v₁, v₃, v₂, v₄}` and `{v₁, v₃, v₂, v₅}`, since otherwise two overlapping simplices can both
belong to the system, against Theorem 2.9. -/
inductive QSystem (Λ : Set Point) : Finset Point → Prop
  | tetrahedron (S : Finset Point) (card : S.card = 4) (h : Quasi Λ S) : QSystem Λ S
  | free (a b : Point) (S : Finset Point) (h : QuarterAlong Λ a b S)
      (disjoint : ∀ T, QuarterAlong Λ a b T → ∀ R : Finset Point, R ≠ T →
        (R.card = 4 ∧ Quasi Λ R) ∨ StrictQuarter Λ R → ¬ Overlap T R) : QSystem Λ S
  | many (a b : Point) (S : Finset Point) (h : QuarterAlong Λ a b S)
      (four : 4 ≤ (anchors Λ a b).ncard)
      (other : ¬ ((anchors Λ a b).ncard = 4 ∧
        ∃ O F, Quartered Λ O a b F ∧ (O : Set Point) = anchors Λ a b ∪ {a, b})) : QSystem Λ S
  | octahedron (a b : Point) (O : Finset Point) (F : Finset (Finset Point))
      (h : Quartered Λ O a b F) (sel : Selected Λ O a b) (S : Finset Point) (mem : S ∈ F) :
      QSystem Λ S
  | three (v₁ v₂ v₃ v₄ v₅ : Point) (S : Finset Point) (h : QuarterAlong Λ v₁ v₃ S)
      (eq : S = {v₁, v₂, v₃, v₄}) (distinct : v₂ ≠ v₄ ∧ v₂ ≠ v₅ ∧ v₄ ≠ v₅)
      (first : anchors Λ v₁ v₃ = {v₂, v₄, v₅})
      (long : Long v₂ v₅) (second : anchors Λ v₂ v₅ = {v₁, v₃, v₄})
      (angle : Real.pi < dih v₁ v₃ v₂ v₄ + dih v₁ v₃ v₄ v₅) : QSystem Λ S

/-- The polynomials Δ and u of Sphere packings I, (8.1.1) and (8.1.3), p. 31, in the squares of
the edge lengths, and χ of Definition 3.14, p. 1093. -/
def Delta (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) : ℝ :=
  x₁ * x₄ * (-x₁ + x₂ + x₃ - x₄ + x₅ + x₆) + x₂ * x₅ * (x₁ - x₂ + x₃ + x₄ - x₅ + x₆) +
    x₃ * x₆ * (x₁ + x₂ - x₃ + x₄ + x₅ - x₆) - x₂ * x₃ * x₄ - x₁ * x₃ * x₅ - x₁ * x₂ * x₆ -
    x₄ * x₅ * x₆
def heron (x₁ x₂ x₆ : ℝ) : ℝ :=
  -x₁ ^ 2 - x₂ ^ 2 - x₆ ^ 2 + 2 * x₁ * x₆ + 2 * x₁ * x₂ + 2 * x₂ * x₆
def chi (x₁ x₂ x₃ x₄ x₅ x₆ : ℝ) : ℝ :=
  x₁ * x₄ * x₅ + x₁ * x₆ * x₄ + x₂ * x₆ * x₅ + x₂ * x₄ * x₅ + x₅ * x₃ * x₆ + x₃ * x₄ * x₆ -
    2 * x₅ * x₆ * x₄ - x₁ * x₄ ^ 2 - x₂ * x₅ ^ 2 - x₃ * x₆ ^ 2
/-- The signed volume of the Rogers simplex at `v` for the edge `{v, p}` and the face `{v, p, q}`
of `{v, p, q, r}`, Sphere packings I, 8.6.3, p. 38. -/
def rogers (v p q r : Point) : ℝ :=
  dist v p ^ 2 * (dist v q ^ 2 + dist p q ^ 2 - dist v p ^ 2) *
      chi (dist q r ^ 2) (dist p r ^ 2) (dist v r ^ 2) (dist v p ^ 2) (dist v q ^ 2)
        (dist p q ^ 2) /
    (48 * heron (dist v p ^ 2) (dist v q ^ 2) (dist p q ^ 2) *
      Real.sqrt (Delta (dist v p ^ 2) (dist v q ^ 2) (dist v r ^ 2) (dist q r ^ 2)
        (dist p r ^ 2) (dist p q ^ 2)))
/-- The circumradius of a triangle or tetrahedron. -/
def circum (S : Finset Point) : ℝ := sInf {R : ℝ | ∃ c : Point, ∀ v ∈ S, dist c v = R}
/-- The solid angle: the area of the radial projection of `X` to the unit sphere about `v`,
Definition 5.5, p. 1108. -/
def sol (X : Set Point) (v : Point) : ℝ :=
  ((volume : Measure Point).toSphere
    {e : Metric.sphere (0 : Point) 1 | ∃ x ∈ X, x ≠ v ∧ e.val = ‖x - v‖⁻¹ • (x - v)}).toReal
/-- The sum over the orderings of the three vertices of `S` other than `v`. -/
def orderings (S : Finset Point) (v : Point) (g : Point → Point → Point → ℝ) : ℝ :=
  ∑ p ∈ S.erase v, ∑ q ∈ (S.erase v).erase p, ∑ r ∈ ((S.erase v).erase p).erase q, g p q r
/-- The analytic Voronoi volume, Section 5.1, p. 1108. -/
def volAnalytic (S : Finset Point) (v : Point) : ℝ := orderings S v fun p q r => rogers v p q r
/-- The volume of a quoin, formula (7.3), p. 79, of the unabridged edition (T. C. Hales, A proof of
the Kepler conjecture (unabridged), 2005), extended by zero as on pp. 1109-1110. -/
def quoin (a b c : ℝ) : ℝ :=
  if 0 < a ∧ a < b ∧ b < c then
    ((a + 2 * c) * (c - a) ^ 2 * Real.arctan (Real.sqrt ((c ^ 2 - b ^ 2) / (b ^ 2 - a ^ 2))) +
      a * (b ^ 2 - a ^ 2) * Real.sqrt ((c ^ 2 - b ^ 2) / (b ^ 2 - a ^ 2)) -
      4 * c ^ 3 * Real.arctan
        (Real.sqrt ((c ^ 2 - b ^ 2) / (b ^ 2 - a ^ 2)) * (b - a) / (b + c))) / 6
  else 0
/-- The volume of the part of the ball of radius `t` about `v` that is closer to `p`. -/
def cap (v p : Point) (t : ℝ) : ℝ :=
  (volume {x : Point | dist x v ≤ t ∧ dist x p < dist x v}).toReal
/-- The truncated Voronoi volume (5.3), p. 1109. The print omits the factor `t³` in the first term,
which is the volume of the cone over `S` in the ball of radius `t`; the equivalent formula (7.12),
p. 88, of the unabridged edition has it. Each dihedral angle occurs for two orderings. -/
def volTruncated (S : Finset Point) (v : Point) (t : ℝ) : ℝ :=
  t ^ 3 * sol (convexHull ℝ (S : Set Point)) v / 3 -
    orderings S v (fun p q r => dih v p q r / (2 * Real.pi) * cap v p t) / 2 +
    orderings S v fun p q _ => quoin (dist v p / 2) (circum {v, p, q}) t
/-- The functions s-vor and s-vor₀ of Definition 5.6 and the compression (5.4), p. 1110. -/
def sVor (S : Finset Point) (v : Point) : ℝ :=
  4 * (-δoct * volAnalytic S v + sol (convexHull ℝ (S : Set Point)) v / 3)
def sVor₀ (S : Finset Point) (v : Point) : ℝ :=
  4 * (-δoct * volTruncated S v t₀ + sol (convexHull ℝ (S : Set Point)) v / 3)
def compression (S : Finset Point) : ℝ := (∑ v ∈ S, sVor S v) / 4

/-- The indexing sets I₁ to I₈ of Section 4.1, pp. 1100-1101. -/
structure Index (ι : Type*) where
  vertex : Set ι
  (short quarter system anchor long sharp small : Set (Finset ι))
/-- The indexing sets of a packing, with each vertex labelled by itself. -/
def index (Λ : Set Point) : Index Point where
  vertex := Λ
  short := {d | ∃ v ∈ Λ, ∃ w ∈ Λ, v ≠ w ∧ d = {v, w} ∧ dist v w ≤ 2 * t₀}
  quarter := {S | StrictQuarter Λ S}
  system := {S | QSystem Λ S}
  anchor := {T | ∃ a b v S, QuarterAlong Λ a b S ∧ QSystem Λ S ∧ v ∈ anchors Λ a b ∧
    T = {v, a, b}}
  long := {d | ∃ v ∈ Λ, ∃ w ∈ Λ, d = {v, w} ∧ Long v w}
  sharp := {T | T.card = 3 ∧ (∃ S, QSystem Λ S ∧ T ⊆ S) ∧ circum T < Real.sqrt 2}
  small := {S | S.card = 4 ∧ Quasi Λ S ∧ circum S < 1.41}

namespace Index
variable {ι : Type*} (t : Index ι) (f : ι → Point)
/-- The barriers, Definition 3.2, p. 1090. -/
def barrier (T : Finset ι) : Prop :=
  T.card = 3 ∧ ((∀ i ∈ T, i ∈ t.vertex ∧ ∀ j ∈ T, i ≠ j → {i, j} ∈ t.short) ∨
    ∃ S ∈ t.system, T ⊆ S)
/-- Definition 3.4, p. 1090. -/
def obstructed (x y : Point) : Prop :=
  ∃ T, t.barrier T ∧
    (segment ℝ x y ∩ intrinsicInterior ℝ (convexHull ℝ (f '' (T : Set ι)))).Nonempty
/-- The set Λ_x of Definition 3.5, p. 1090. -/
def visible (x : Point) : Set ι :=
  {i | i ∈ t.vertex ∧ (∀ k, |x k - f i k| ≤ 2) ∧ ¬ t.obstructed f x (f i)}
/-- The points that are not equidistant from two vertices at distance at most `2√3`. -/
def generic (x : Point) : Prop :=
  ∀ i ∈ t.vertex, ∀ j ∈ t.vertex, i ≠ j → dist x (f i) ≤ 2 * Real.sqrt 3 →
    dist x (f j) ≤ 2 * Real.sqrt 3 → dist x (f i) ≠ dist x (f j)
/-- The vertex φ(x) of Definition 3.5, p. 1090, is `i`. -/
def assigned (x : Point) (i : ι) : Prop :=
  t.generic f x ∧
    ((i ∈ t.visible f x ∧ ∀ j ∈ t.visible f x, dist x (f i) ≤ dist x (f j)) ∨
      (t.visible f x = ∅ ∧ i ∈ t.vertex ∧ dist x (f i) ≤ 2 * Real.sqrt 3 ∧
        ∀ j ∈ t.vertex, dist x (f i) ≤ dist x (f j)))
/-- The V-cell, Definition 3.6, p. 1091, and the Voronoi cell, Definition 3.1, p. 1089. -/
def cell (i : ι) : Set Point := closure {x | t.assigned f x i}
def voronoi (i : ι) : Set Point := {x | ∀ j ∈ t.vertex, j ≠ i → dist x (f i) < dist x (f j)}
/-- The numbers p of anchors and q of quarters along the diagonal of `S`, and the context
(p, p - q), Definition 5.1, p. 1106. -/
def anchorCount (S : Finset ι) : ℕ :=
  {i | ∃ d ∈ t.long, d ⊆ S ∧ i ∉ d ∧ insert i d ∈ t.anchor}.ncard
def quarterCount (S : Finset ι) : ℕ := {R | R ∈ t.quarter ∧ ∃ d ∈ t.long, d ⊆ S ∧ d ⊆ R}.ncard
def context (S : Finset ι) (p q : ℕ) : Prop := t.anchorCount S = p ∧ t.quarterCount S = p - q
/-- The other end of the diagonal, or the vertex itself, p. 1110. -/
def opposite (S : Finset ι) (i : ι) : ι :=
  if h : ∃ j ∈ S, {i, j} ∈ t.long then h.choose else i
/-- Both faces along the diagonal have circumradius less than `√2`, Definition 5.7, p. 1110. -/
def sharpDiagonal (S : Finset ι) : Prop :=
  ∀ T ⊆ S, T.card = 3 → (∃ d ∈ t.long, d ⊆ T) → T ∈ t.sharp
/-- The function σ(S, c, v) of Definition 5.8, pp. 1110-1111. -/
def simplexScore (S : Finset ι) (i : ι) : ℝ :=
  let X := S.image f
  let j := t.opposite S i
  if S ∈ t.quarter then
    if t.sharpDiagonal S then
      if t.context S 2 1 ∨ t.context S 4 0 then compression X
      else compression X + (sVor₀ X (f i) - sVor₀ X (f j)) / 2
    else if t.context S 2 1 then sVor X (f i)
    else if t.context S 4 0 then (sVor X (f i) + sVor X (f j)) / 2
    else (sVor X (f i) + sVor X (f j)) / 2 + (sVor₀ X (f i) - sVor₀ X (f j)) / 2
  else if S ∈ t.small then compression X
  else sVor X (f i)
/-- The part VC(S, v) of the simplex that is closest to the vertex, p. 1107. -/
def simplexCell (S : Finset ι) (i : ι) : Set Point :=
  {x | x ∈ convexHull ℝ (f '' (S : Set ι)) ∧ ∀ j ∈ S, j ≠ i → dist x (f i) < dist x (f j)}
/-- The function A₁ of (5.5), p. 1110. -/
def transfer (S : Finset ι) (i : ι) : ℝ :=
  -(volume (simplexCell f S i)).toReal +
    sol (convexHull ℝ (f '' (S : Set ι))) (f i) / (3 * δoct) - t.simplexScore f S i / (4 * δoct)
/-- The function A₀ of (5.2), p. 1107. -/
def correction (i : ι) : ℝ :=
  -(volume (t.voronoi f i)).toReal + (volume (t.cell f i)).toReal +
    ∑ᶠ S ∈ {S : Finset ι | S ∈ t.system ∧ i ∈ S}, t.transfer f S i
/-- The score, Definition 5.12, p. 1113. -/
def score (i : ι) : ℝ :=
  -4 * δoct * ((volume (t.voronoi f i)).toReal + t.correction f i) + 16 * Real.pi / 3
end Index
/-- The score of the decomposition star at `v` in a packing. -/
def packingScore (Λ : Set Point) (v : Point) : ℝ := (index Λ).score id v

/-! ### Decomposition stars, and the cited facts about their score -/

/-- The radius d₀ of Section 4.1, p. 1101. -/
def d₀ : ℝ := 2 * Real.sqrt 2 + 4 * Real.sqrt 3
/-- The indexing sets of the vertices labelled by `e`. -/
def Index.comap {ι κ : Type*} (t : Index ι) (e : κ → ι) : Index κ where
  vertex := {i | e i ∈ t.vertex}
  short := {S | S.image e ∈ t.short}
  quarter := {S | S.image e ∈ t.quarter}
  system := {S | S.image e ∈ t.system}
  anchor := {S | S.image e ∈ t.anchor}
  long := {S | S.image e ∈ t.long}
  sharp := {S | S.image e ∈ t.sharp}
  small := {S | S.image e ∈ t.small}

/-- The pair `(f, t)` with center label `a` represents the decomposition star D(v, Λ),
Definition 4.3, p. 1102. -/
def Represents {n : ℕ} (Λ : Set Point) (v : Point) (f : Fin n → Point) (t : Index (Fin n))
    (a : Fin n) : Prop :=
  Saturated Λ ∧ v ∈ Λ ∧ ∃ e : Fin n → Point, Function.Injective e ∧
    Set.range e = {w | w ∈ Λ ∧ dist w v ≤ d₀} ∧ e a = v ∧ (∀ i, f i = e i - v) ∧
    t = (index Λ).comap e
/-- The stars of saturated packings with fixed indexing sets, Definition 4.1, p. 1101. Their
closure lies in the compact space DS of Definition 4.2, p. 1102. -/
def stars {n : ℕ} (t : Index (Fin n)) (a : Fin n) : Set (Fin n → Point) :=
  {f | ∃ Λ v, Represents Λ v f t a}
/-- The set U(D) of vertices at nonzero distance at most `2 t₀`, p. 1071. -/
def nearVertices {n : ℕ} (f : Fin n → Point) : Set Point :=
  {w | w ≠ 0 ∧ ‖w‖ ≤ 2 * t₀ ∧ ∃ i, f i = w}
/-- The kissing arrangements of the two crystals. -/
def kissing (S : Set Point) : Set Point := {w | w ∈ S ∧ ‖w‖ = 2}
def fccKissing : Set Point := kissing (fcc 2)
def hcpKissing : Set Point := kissing (hcp 2 (2 * Real.sqrt (2 / 3)))

/-- Hales, A proof of the Kepler conjecture, Theorem 1.7, p. 1071: the score is at most 8 pt. -/
def ScoreBound : Prop :=
  ∀ (n : ℕ) (t : Index (Fin n)) (a : Fin n), ∀ f ∈ closure (stars t a), t.score f a ≤ 8 * pt

/-- Hales, A proof of the Kepler conjecture, Theorem 1.9, p. 1071: at a star of score 8 pt the near
vertices are the twelve neighbors in the FCC or in the HCP crystal. -/
def ScoreEquality : Prop :=
  ∀ (n : ℕ) (t : Index (Fin n)) (a : Fin n), ∀ f ∈ closure (stars t a), t.score f a = 8 * pt →
    (nearVertices f).ncard = 12 ∧ ∃ g : Point ≃ₗᵢ[ℝ] Point,
      g '' nearVertices f = fccKissing ∨ g '' nearVertices f = hcpKissing

/-- Hales, A proof of the Kepler conjecture, Lemma 5.9, p. 1111, with Definition 5.12, p. 1113: the
score is continuous on the space of stars. -/
def ScoreContinuous : Prop :=
  ∀ (n : ℕ) (t : Index (Fin n)) (a : Fin n),
    ContinuousOn (fun f => t.score f a) (closure (stars t a))

/-! ### Standard regions, and the cited facts about local scores -/

abbrev Sphere := Metric.sphere (0 : Point) 1
/-- The geodesic arc between the radial projections of `v` and `w`. -/
def arc (v w : Point) : Set Sphere :=
  {e | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ e.val = a • v + b • w}

namespace Index
variable {ι : Type*} (t : Index ι) (f : ι → Point) (a : ι)
/-- The center `a` and the vertices `i`, `j` form a quasi-regular triangle. -/
def joined (i j : ι) : Prop :=
  i ≠ a ∧ j ≠ a ∧ i ≠ j ∧ {a, i} ∈ t.short ∧ {a, j} ∈ t.short ∧ {i, j} ∈ t.short
/-- The union of the arcs of Definition 3.24, p. 1096. -/
def web : Set Sphere := {e | ∃ i j, t.joined a i j ∧ e ∈ arc (f i - f a) (f j - f a)}
/-- A standard region is the closure of a component of the complement of the arcs, Definition 3.24,
p. 1096. -/
def region (R : Set Sphere) : Prop :=
  ∃ e, e ∉ t.web f a ∧ R = closure (connectedComponentIn (t.web f a)ᶜ e)
/-- The region is bounded by four arcs in cyclic order and lies in an open half-sphere. With
Definition 5.15, p. 1114, this is a quad cluster. -/
def quadrilateral (R : Set Sphere) : Prop :=
  ∃ i j k l, i ≠ k ∧ j ≠ l ∧ t.joined a i j ∧ t.joined a j k ∧ t.joined a k l ∧ t.joined a l i ∧
    frontier R = arc (f i - f a) (f j - f a) ∪ arc (f j - f a) (f k - f a) ∪
      arc (f k - f a) (f l - f a) ∪ arc (f l - f a) (f i - f a) ∧
    ∃ u : Point, ∀ e ∈ R, 0 < inner ℝ u e.val
/-- The closed cone over `R` with vertex at the center. -/
def coneOver (R : Set Sphere) : Set Point :=
  {x | ∃ e ∈ R, ∃ r : ℝ, 0 ≤ r ∧ x = f a + r • e.val}
/-- The function σ_R of Definition 5.16, pp. 1114-1115. -/
def regionScore (R : Set Sphere) : ℝ :=
  4 * (-δoct * (volume (t.cell f a ∩ coneOver f a R)).toReal +
      ((volume : Measure Point).toSphere R).toReal / 3) -
    4 * δoct * ∑ᶠ S ∈ {S : Finset ι | S ∈ t.system ∧ a ∈ S ∧
      convexHull ℝ (f '' (S : Set ι)) ⊆ coneOver f a R}, t.transfer f S a
end Index

/-- Hales, A proof of the Kepler conjecture, Lemma 5.17, p. 1115: the score is the sum of the local
scores of the standard regions. -/
def RegionSum : Prop :=
  ∀ Λ, Saturated Λ → ∀ v ∈ Λ,
    packingScore Λ v = ∑ᶠ R ∈ {R | (index Λ).region id v R}, (index Λ).regionScore id v R

/-- Hales, A proof of the Kepler conjecture, Theorem 6.4, first sentence, p. 1117: a quad cluster
scores at most zero. -/
def QuadBound : Prop :=
  ∀ Λ, Saturated Λ → ∀ v ∈ Λ, ∀ R, (index Λ).region id v R →
    (index Λ).quadrilateral id v R → (index Λ).regionScore id v R ≤ 0

/-- Hales, A proof of the Kepler conjecture, Lemma 6.12, p. 1119: a quarter in the Q-system scores
at most zero. -/
def QuarterBound : Prop :=
  ∀ Λ, Saturated Λ → ∀ S, StrictQuarter Λ S → QSystem Λ S → ∀ v ∈ S,
    (index Λ).simplexScore id S v ≤ 0

/-- Hales, A proof of the Kepler conjecture, Lemma 3.28, p. 1097: a point inside a simplex of the
Q-system and off the perpendicular bisectors of its edges lies in the V-cell of the closest
vertex. -/
def SimplexCells : Prop :=
  ∀ Λ, Saturated Λ → ∀ S, QSystem Λ S → ∀ x ∈ interior (convexHull ℝ (S : Set Point)),
    (∀ v ∈ S, ∀ w ∈ S, v ≠ w → dist x v ≠ dist x w) →
      ∀ v ∈ S, (∀ w ∈ S, w ≠ v → dist x v < dist x w) → x ∈ (index Λ).cell id v

end Crystal.Hales

/-! ## Packings with twelve contacts -/

namespace Crystal.Geo
/-- Points of close-packed layers with contact length one in integer coordinates; the last
coordinate is the layer. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Z3 := ℤ × ℤ × ℤ
def pos (P : Z3) : E3 := !₂[(P.1 + P.2.1/2)/3, √3/6*P.2.1, √(2/3)*P.2.2]
/-- The six contacts in the layer, three contacts in the layer `k = ±1`, and the star of twelve, for
signs `ε`, `ε'` equal to `1` or `-1`. The star is hexagonal for `ε' = ε` and cubic for `ε' = -ε`. -/
def Hex : Finset Z3 := {(3,0,0),(-3,0,0),(0,3,0),(0,-3,0),(3,-3,0),(-3,3,0)}
def Cap (ε k : ℤ) : Finset Z3 := {(ε,ε,k),(ε,-2*ε,k),(-2*ε,ε,k)}
def Star (ε ε' : ℤ) : Finset Z3 := Hex ∪ Cap ε 1 ∪ Cap ε' (-1)
/-- The contact stars of FCC and HCP, and the vectors from `x` to its contacts in `X`. -/
def starF : Set E3 := pos '' (Star 1 (-1) : Set Z3)
def starH : Set E3 := pos '' (Star 1 1 : Set Z3)
def starOf (X : Set E3) (x : E3) : Set E3 := {v | x + v ∈ X ∧ ‖v‖ = 1}

/-- Hales, A proof of Fejes Tóth's conjecture on sphere packings with kissing number twelve,
Theorem 1, p. 1, with lengths halved: if every ball touches twelve others, every contact star is
the one of FCC or of HCP. -/
def Hales12 : Prop := ∀ X : Set E3, X.Nonempty → X.Pairwise (fun a b => 1 ≤ dist a b) →
  (∀ x ∈ X, {y ∈ X | dist x y = 1}.ncard = 12) →
  ∀ x ∈ X, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf X x = g '' starF ∨ starOf X x = g '' starH
/-- The kissing number in dimension three is at most twelve: K. Schütte and B. L. van der Waerden,
Das Problem der dreizehn Kugeln, Math. Ann. 125 (1953), 325-334. -/
def Kiss12 : Prop := ∀ S : Finset E3, (∀ v ∈ S, ‖v‖ = 1) →
  (S : Set E3).Pairwise (fun a b => 1 ≤ dist a b) → S.card ≤ 12

end Crystal.Geo

/-! ## The hypotheses -/

namespace Crystal.Defect
open Hales

/-- The published facts about the packing score. -/
structure ScoreFacts : Prop where
  bound : ScoreBound
  equality : ScoreEquality
  continuity : ScoreContinuous
  regions : RegionSum
  quad : QuadBound
  inside : SimplexCells
  quarter : QuarterBound

/-- The published facts about packings with twelve contacts. -/
structure ContactFacts : Prop where
  twelve : Geo.Hales12
  kissing : Geo.Kiss12

end Crystal.Defect

/-! ## The main theorems -/

namespace Crystal.Main
open Filter Topology MeasureTheory Defect
open scoped Classical NNReal

/-- The conclusions of Theorem 1.1 for one family `D` of optimized crystals, with normalized models
`T`. -/
structure PhaseDiagram (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData) : Prop where
  /-- The enthalpy per particle is bounded below, so its infimum is a real infimum. -/
  bounded : ∀ᶠ s : ℝ in atTop, ∀ p, 0 ≤ p → BddBelow (Set.range (enthalpy (lj b s) p))
  /-- HCP is the unique minimizer below the transition pressure. -/
  low : ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
    ∀ p, 0 ≤ p → p < (D s).pStar → winners b s p ((D s).H p)
  /-- Exactly HCP and FCC minimize at the transition pressure. -/
  coexistence : ∀ᶠ s : ℝ in atTop, occurs b s (D s).pStar ((D s).H (D s).pStar) ∧
    occurs b s (D s).pStar ((D s).F (D s).pStar) ∧
    ∀ X : Periodic, minimizes b s (D s).pStar X ↔
      congruent X.sites ((D s).H (D s).pStar) ∨ congruent X.sites ((D s).F (D s).pStar)
  /-- FCC is the unique minimizer above the transition pressure. -/
  high : ∀ᶠ s : ℝ in atTop, ∀ p, (D s).pStar < p → winners b s p ((D s).F p)
  /-- FCC has the smaller volume per particle at coexistence. -/
  drop : ∀ᶠ s : ℝ in atTop, 0 < (D s).vF (D s).pStar ∧
    (D s).vF (D s).pStar < (D s).vH (D s).pStar
  /-- The axial ratio increases and is ideal at one pressure, below the transition. -/
  axial : ∀ᶠ s : ℝ in atTop, StrictMonoOn (D s).axis (Set.Ici 0) ∧
    (D s).pAx ∈ Set.Ioo 0 (D s).pStar ∧
    ∀ p, 0 ≤ p → ((D s).axis p = ideal ↔ p = (D s).pAx)
  /-- Leading terms of the transition pressure, the volume jump and the axial pressure. -/
  pressure : Tendsto (fun s => (D s).pStar / pressureLead b s) atTop (𝓝 1)
  jump : Tendsto (fun s => (((D s).vH (D s).pStar - (D s).vF (D s).pStar) /
    (D s).vF (D s).pStar) / volumeLead b s) atTop (𝓝 1)
  axialPressure : Tendsto (fun s => (D s).pAx / (D s).pStar) atTop (𝓝 (b ^ (-b/(b-1))))
  /-- The crystals of `D` are relaxed at every pressure. At coexistence every periodic set has a
  cut that pays a positive amount for each contact between different types. -/
  interface : ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop,
    (∀ p, 0 ≤ p → AtPressure b s p (D s) (T s) C) ∧
    0 < c * ((T s).model (D s).pStar).J ∧
    ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧ K.bound C ((T s).model (D s).pStar) c

/-- The conclusions of Theorem 1.2 for the same family of optimized crystals. -/
structure Clusters (b : ℝ) (D : ℝ → Branches) : Prop where
  /-- The minimum over clusters in space exists and has a surface term of order `n ^ (2/3)`. -/
  free : ∀ᶠ s : ℝ in atTop,
    (∀ n, 0 < n → IsLeast (freeValues (lj b s) n) (freeMin (lj b s) n)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      c * areaScale n ≤ freeMin (lj b s) n - n * bulk (lj b s) 0 ∧
      freeMin (lj b s) n - n * bulk (lj b s) 0 ≤ C * areaScale n
  /-- The minimum in cubes exists, and per particle it tends to the dual energy. -/
  attained : ∀ᶠ s : ℝ in atTop, ∀ w, 0 < w → ∀ L, sizes w L →
    ∀ᶠ n in atTop, IsLeast (boxValues (lj b s) n (L n)) (boxMin (lj b s) L n)
  cubes : ∀ᶠ s : ℝ in atTop, ∀ w, 0 < w → ∀ L, sizes w L →
    Tendsto (boxMin (lj b s) L) atTop (𝓝 (dualEnergy (lj b s) w))
  /-- The supremum over the pressures is attained. -/
  dual : ∀ᶠ s : ℝ in atTop, ∀ w, 0 < w →
    IsGreatest {e | ∃ p : ℝ, 0 ≤ p ∧ e = bulk (lj b s) p - p * w} (dualEnergy (lj b s) w)
  /-- The energy is linear between the coexisting volumes, constant from the zero-pressure HCP
  volume on. -/
  segment : ∀ᶠ s : ℝ in atTop,
    ∀ w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar),
      dualEnergy (lj b s) w = bulk (lj b s) (D s).pStar - (D s).pStar * w
  plateau : ∀ᶠ s : ℝ in atTop, ∀ w, (D s).vH 0 ≤ w →
    dualEnergy (lj b s) w = bulk (lj b s) 0
  /-- In nearly minimizing sequences, in cubes and in space, most points see a winning crystal. -/
  cubeOrder : ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
    0 < w → sizes w L → samples L S →
    Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
    ∃ p : ℝ, 0 ≤ p ∧ dualEnergy (lj b s) w = bulk (lj b s) p - p*w ∧
      localOrder S (winning (D s) p)
  freeOrder : ∀ᶠ s : ℝ in atTop, ∀ S : ℕ → Finset Point,
    (∀ᶠ n in atTop, (S n).card = n) →
    Tendsto (fun n => specific (lj b s) S n - freeMin (lj b s) n / n) atTop (𝓝 0) →
    localOrder S (fun V => V = (D s).H 0)
  /-- At coexistence the fractions of the two crystals obey the lever rule. -/
  leverRule : ∀ᶠ s : ℝ in atTop, ∀ (w : ℝ) (L : ℕ → ℝ) (S : ℕ → Finset Point),
    w ∈ Set.Icc ((D s).vF (D s).pStar) ((D s).vH (D s).pStar) → sizes w L → samples L S →
    Tendsto (fun n => specific (lj b s) S n - boxMin (lj b s) L n) atTop (𝓝 0) →
    ∃ F, classified (D s) S F ∧
      Tendsto (fun n => frequency (F n) n) atTop (𝓝 (lever (D s) w)) ∧
      Tendsto (fun n => frequency (S n \ F n) n) atTop (𝓝 (1 - lever (D s) w))

/-- A compact Lipschitz image of a bounded subset of space with positive finite three-dimensional
measure. The measure `μHE[3]` agrees with the volume on three-planes. -/
def Rectifiable3 {d : ℕ} (A : Set (Ambient d)) : Prop :=
  IsCompact A ∧ 0 < μHE[3] A ∧ μHE[3] A ≠ ⊤ ∧
  ∃ B : Set Point, Bornology.IsBounded B ∧ ∃ f : Point → Ambient d,
    (∃ K : ℝ≥0, LipschitzOnWith K f B) ∧ f '' B = A

/-- Borodachov, Hardin and Saff, Theorem 1, equation (11), p. 7, without weight, in dimension three
and for compact sets: for `k > 3` the scaled minimal Riesz energies converge, with one constant for
all sets.
The constant is the one of the unit cube. -/
def RieszTransfer : Prop := ∀ k : ℝ, 3 < k → ∃ C : ℝ,
  Tendsto (rieszScaled (cube 1) k) atTop (𝓝 C) ∧
  ∀ (d : ℕ) (A : Set (Ambient d)), Rectifiable3 A →
    Tendsto (rieszScaled A k) atTop (𝓝 (C / (μHE[3] A).toReal ^ (k/3)))

/-- Theorem 1.1, the pressure phase diagram: for each `b > 1` and all large `s` the enthalpy per
particle is minimized exactly by relaxed HCP below one positive pressure, by relaxed FCC above it
and by both at it. -/
theorem theorem_1_1 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    ∃ (D : ℝ → Branches) (T : ℝ → PathData), PhaseDiagram b D T := by
  sorry

/-- Theorem 1.2, unrestricted clusters: for the crystals of Theorem 1.1, the minimal energies of `n`
particles in space and in cubes have the stated limits, and nearly minimizing clusters look locally
like the winning crystals. -/
theorem theorem_1_2 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    ∃ (D : ℝ → Branches) (T : ℝ → PathData), PhaseDiagram b D T ∧ Clusters b D := by
  sorry

/-- Theorem 1.3 for the Gaussian: at low density FCC is the unique periodic minimizer, and its
energy per particle is the limit of the minimal energies per particle in cubes. -/
theorem theorem_1_3_gaussian (score : ScoreFacts) (contact : ContactFacts) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ w : ℝ in atTop, periodicFCC (gauss α) w ∧ ∀ L, sizes w L →
      (∀ᶠ n in atTop, IsLeast (boxValues (gauss α) n (L n)) (boxMin (gauss α) L n)) ∧
        Tendsto (boxMin (gauss α) L) atTop (𝓝 (fccEnergy (gauss α) w)) := by
  sorry

/-- Theorem 1.3 for inverse powers with large exponent: at every density FCC is the unique periodic
minimizer, and its energy per particle is the limit of the minimal energies per particle in
cubes. -/
theorem theorem_1_3_power (score : ScoreFacts) (contact : ContactFacts) :
    ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → periodicFCC (power k) w ∧ ∀ L, sizes w L →
      (∀ᶠ n in atTop, IsLeast (boxValues (power k) n (L n)) (boxMin (power k) L n)) ∧
        Tendsto (boxMin (power k) L) atTop (𝓝 (fccEnergy (power k) w)) := by
  sorry

/-- Theorem 1.3 for compact rectifiable sets: for large exponents the constant in the asymptotics of
the minimal Riesz energy is the zeta function of FCC. -/
theorem theorem_1_3_riesz (score : ScoreFacts) (contact : ContactFacts) (riesz : RieszTransfer) :
    ∀ᶠ k : ℝ in atTop, ∀ (d : ℕ) (A : Set (Ambient d)), Rectifiable3 A →
      (∀ n, IsLeast {e | ∃ S : Finset (Ambient d), S.card = n ∧ (S : Set (Ambient d)) ⊆ A ∧
        pairSum (power k) S = e} (rieszMin A k n)) ∧
      Tendsto (rieszScaled A k) atTop (𝓝 (unitZeta k / (μHE[3] A).toReal ^ (k/3))) := by
  sorry

/-- Theorem 6.1, the quantitative periodic inequality: for all large `s` every periodic set has one
cut on which the volume bound (5.1) holds and the excess enthalpy pays for the defects, the strain
and the interfaces. -/
theorem theorem_6_1 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    periodicBound b := by
  sorry

end Crystal.Main
