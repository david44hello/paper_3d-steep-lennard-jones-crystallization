-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped MeasureTheory NNReal Classical

/-- Distinct sites, ordered sum. -/
def pairSum {E : Type} [MetricSpace E] (W : Potential) (S : Finset E) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, W (dist x y)

def finiteEnergy (W : Potential) (S : Finset Point) := pairSum W S / 2

def freeValues (W : Potential) (n : ℕ) : Set ℝ :=
  {e | ∃ S : Finset Point, S.card = n ∧ finiteEnergy W S = e}

def freeMin (W : Potential) (n : ℕ) := sInf (freeValues W n)
def areaScale (n : ℕ) : ℝ := (n : ℝ) ^ (2/3 : ℝ)

def cube (L : ℝ) : Set Point := {x | ∀ i, x i ∈ Set.Icc 0 L}
def inBox (n : ℕ) (L : ℝ) (S : Finset Point) : Prop :=
  S.card = n ∧ (S : Set Point) ⊆ cube L

def boxValues (W : Potential) (n : ℕ) (L : ℝ) : Set ℝ :=
  {e | ∃ S : Finset Point, inBox n L S ∧ finiteEnergy W S / n = e}

def boxMin (W : Potential) (L : ℕ → ℝ) (n : ℕ) := sInf (boxValues W n (L n))
def sizes (w : ℝ) (L : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < L n) ∧ Tendsto (fun n => L n ^ 3 / (n : ℝ)) atTop (𝓝 w)

def inCubes (W : Potential) (w e : ℝ) : Prop :=
  ∀ L, sizes w L → (∀ᶠ n in atTop, boxMin W L n ∈ boxValues W n (L n)) ∧
    Tendsto (boxMin W L) atTop (𝓝 e)

def dualEnergy (W : Potential) (w : ℝ) : ℝ :=
  sSup {e | ∃ p : ℝ, 0 ≤ p ∧ e = bulk W p - p * w}

def lever (D : Branches) (w : ℝ) :=
  (D.vH D.pStar - w) / (D.vH D.pStar - D.vF D.pStar)

/-- The boundary estimates compare cube samples with padded periodic copies,
and trial states with one or two slabs. The fraction is by particle. -/
structure BoundaryEstimates (W : Potential) (w : ℝ) : Prop where
  attain : ∀ L, sizes w L → ∀ᶠ n in atTop, ∃ e, IsLeast (boxValues W n (L n)) e
  pad : ∀ L, sizes w L → ∃ X : ℕ → Periodic, ∃ δ : ℕ → ℝ,
    Tendsto (fun n => (X n).volume) atTop (𝓝 w) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (X n).energy W ≤ boxMin W L n + δ n
  slabs : ∀ L, sizes w L → ∀ (X Y : Periodic) (t : ℝ), 0 ≤ t → t ≤ 1 →
    t * X.volume + (1-t) * Y.volume ≤ w →
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ e ∈ boxValues W n (L n),
        e ≤ t * X.energy W + (1-t) * Y.energy W + err n

/-- The geometric inputs are stated separately for retained and deleted sites.
The cut estimate permits extra sites before trimming. -/
structure SurfaceInputs (W : Potential) : Prop where
  feasible : ∀ n, 0 < n → (freeValues W n).Nonempty ∧ BddBelow (freeValues W n)
  compactness : ∀ n, 0 < n → ∃ R δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ S : Finset Point, S.card = n → finiteEnergy W S < freeMin W n + η →
      (∃ a : Point, ∀ x ∈ S, dist x a ≤ R) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ e ∈ freeValues W n,
    ∃ r : ℕ, 0 < r ∧ ∃ keep bad : Fin r → ℕ, (∀ i, keep i ≤ n) ∧
      (∀ i, c * areaScale (keep i) ≤ (bad i : ℝ)) ∧ c ≤ 1 ∧
      c * (∑ i, (((n - keep i : ℕ) : ℝ) + bad i)) ≤
        (r : ℝ) * (e - n * bulk W 0)
  cut : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ m : ℕ, (m : ℝ) ≤ C * areaScale n ∧
    ∃ u ∈ freeValues W (n+m), u ≤ (n + (m : ℝ)) * bulk W 0 + C * areaScale n ∧
      ∃ e ∈ freeValues W n, e ≤ u + C * m

def surfaceConclusion (W : Potential) : Prop :=
  (∀ n, 0 < n → freeMin W n ∈ freeValues W n) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    c * areaScale n ≤ freeMin W n - n * bulk W 0 ∧
    freeMin W n - n * bulk W 0 ≤ C * areaScale n

def realized (W : Potential) (p v : ℝ) (T : Set Point) : Prop :=
  ∃ X : Periodic, X.sites = T ∧ X.volume = v ∧ enthalpy W p X = bulk W p

/-- Branch data needed from the periodic comparison and the pressure calculation. -/
structure BranchInputs (W : Potential) (D : Branches) : Prop where
  positive : 0 < D.pStar
  jump : D.vF D.pStar < D.vH D.pStar
  lower : ∀ p, 0 ≤ p → ∀ X, bulk W p ≤ enthalpy W p X
  onF : ∀ p, D.pStar ≤ p → realized W p (D.vF p) (D.F p)
  onH : ∀ p, 0 ≤ p → p ≤ D.pStar → realized W p (D.vH p) (D.H p)
  contF : ContinuousOn D.vF (Set.Ici D.pStar)
  contH : ContinuousOn D.vH (Set.Icc 0 D.pStar)
  decay : Tendsto D.vF atTop (𝓝 0)
  posF : 0 < D.vF D.pStar
  decrease : D.vH D.pStar ≤ D.vH 0

/-- The matching covers the observation ball on both sides. It may use
additional points just outside the ball, since all displacements are small. -/
def matchesAt (S : Finset Point) (x : Point) (T : Set Point) (R ε : ℝ) : Prop :=
  ∃ U : Set Point, congruent T U ∧ x ∈ U ∧ ∃ A B : Set Point,
    A ⊆ ↑S ∧ B ⊆ U ∧ (↑S ∩ Metric.closedBall x R : Set Point) ⊆ A ∧
    U ∩ Metric.closedBall x R ⊆ B ∧ ∃ f : Point → Point,
      Set.BijOn f A B ∧ f x = x ∧ ∀ y ∈ A, dist y (f y) < ε

def frequency (S : Finset Point) (n : ℕ) := (S.card : ℝ) / n

def localOrder (S : ℕ → Finset Point) (win : Set Point → Prop) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε →
    Tendsto (fun n => frequency ((S n).filter fun x =>
      ¬ ∃ T, win T ∧ matchesAt (S n) x T R ε) n) atTop (𝓝 0)

def winning (D : Branches) (p : ℝ) (T : Set Point) : Prop :=
  (p ≤ D.pStar ∧ T = D.H p) ∨ (D.pStar ≤ p ∧ T = D.F p)

def samples (L : ℕ → ℝ) (S : ℕ → Finset Point) :=
  ∀ᶠ n in atTop, inBox n (L n) (S n)
def specific (W : Potential) (S : ℕ → Finset Point) (n : ℕ) :=
  finiteEnergy W (S n) / n

def classified (D : Branches) (S F : ℕ → Finset Point) : Prop :=
  (∀ n, F n ⊆ S n) ∧ ∀ R ε : ℝ, 0 < R → 0 < ε →
    Tendsto (fun n => frequency ((S n).filter fun x =>
      ¬ matchesAt (S n) x (if x ∈ F n then D.F D.pStar else D.H D.pStar) R ε) n)
      atTop (𝓝 0)

/-- An estimate for the fraction of roots whose chart meets a defect
or whose displacement is too large. -/
def chartBound (S : ℕ → Finset Point) (win : Set Point → Prop) (gap : ℕ → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ C : ℝ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, frequency ((S n).filter fun x =>
      ¬ ∃ T, win T ∧ matchesAt (S n) x T R ε) n ≤ C * gap n + err n

def mixV (D : Branches) (t : ℝ) := t * D.vF D.pStar + (1-t) * D.vH D.pStar
def mixE (W : Potential) (D : Branches) (t : ℝ) :=
  t * (bulk W D.pStar - D.pStar * D.vF D.pStar) +
    (1-t) * (bulk W D.pStar - D.pStar * D.vH D.pStar)

structure LocalInputs (W : Potential) (D : Branches) : Prop where
  boxed : ∀ w L S, 0 < w → sizes w L → samples L S → ∀ p, 0 ≤ p →
    chartBound S (winning D p) (fun n => specific W S n + p*w - bulk W p)
  free : ∀ S : ℕ → Finset Point, (∀ᶠ n in atTop, (S n).card = n) →
    chartBound S (fun T => T = D.H 0) (fun n => specific W S n - bulk W 0)
  typical : ∀ w L S, 0 < w → sizes w L → samples L S →
    localOrder S (winning D D.pStar) →
    ∃ F, classified D S F ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, mixV D (frequency (F n) n) ≤ w + err n ∧
        mixE W D (frequency (F n) n) ≤ specific W S n + err n

structure ClusterInputs (W : Potential) (D : Branches) : Prop where
  surface : SurfaceInputs W
  boundary : ∀ w, 0 < w → BoundaryEstimates W w
  branch : BranchInputs W D
  charts : LocalInputs W D

def clusterData (b : ℝ) (D : ℝ → Branches) :=
  ∀ᶠ s : ℝ in atTop, ClusterInputs (lj b s) (D s)

def fccAt (w : ℝ) := fcc ((Real.sqrt 2 * w) ^ (1/3 : ℝ))
def fccEnergy (W : Potential) (w : ℝ) := siteEnergy W (fccAt w)

def periodicFCC (W : Potential) (w : ℝ) : Prop :=
  (∃ X : Periodic, X.volume = w ∧ X.sites = fccAt w ∧ X.energy W = fccEnergy W w) ∧
    ∀ X : Periodic, X.volume = w → fccEnergy W w ≤ X.energy W ∧
      (X.energy W = fccEnergy W w ↔ congruent X.sites (fccAt w))

/-- The comparison uses enthalpy at a supporting pressure, before imposing
the volume constraint. Equality rigidity concerns the relaxed crystal. -/
structure RepulsiveInputs (W : Potential) (w : ℝ) : Prop where
  boundary : BoundaryEstimates W w
  modelCrystal : ∃ X : Periodic, X.volume = w ∧ X.sites = fccAt w ∧ X.energy W = fccEnergy W w
  pressure : ∃ p : ℝ, 0 < p ∧ ∀ X : Periodic,
    fccEnergy W w + p*w ≤ enthalpy W p X ∧
    (enthalpy W p X = fccEnergy W w + p*w → congruent X.sites (fccAt w))
  invariant : ∀ X : Periodic, congruent X.sites (fccAt w) → X.energy W = fccEnergy W w

def gaussianData (α : ℝ) := ∀ᶠ w : ℝ in atTop, RepulsiveInputs (gauss α) w
def powerData := ∀ᶠ k : ℝ in atTop, ∀ w : ℝ, 0 < w → RepulsiveInputs (power k) w

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Mathlib's raw Hausdorff measure uses cubed diameters. -/
def measure3 {d : ℕ} (A : Set (Ambient d)) := Real.pi / 6 * (μH[3] A).toReal
def admissible3 {d : ℕ} (A : Set (Ambient d)) : Prop :=
  IsCompact A ∧ 0 < measure3 A ∧ μH[3] A ≠ ⊤ ∧
  ∃ B : Set Point, Bornology.IsBounded B ∧ ∃ f : Point → Ambient d,
    (∃ K : ℝ≥0, LipschitzOnWith K f B) ∧ f '' B = A

def rieszMin {d : ℕ} (A : Set (Ambient d)) (k : ℝ) (n : ℕ) :=
  sInf {e | ∃ S : Finset (Ambient d), S.card = n ∧ (S : Set (Ambient d)) ⊆ A ∧
    pairSum (power k) S = e}

def rieszScaled {d : ℕ} (A : Set (Ambient d)) (k : ℝ) (n : ℕ) :=
  (n : ℝ) ^ (-1-k/3) * rieszMin A k n

def unitZeta (k : ℝ) :=
  ∑' y : {y // y ∈ fccAt 1 ∧ y ≠ 0}, power k (dist (0 : Point) y.val)

/-- Borodachov–Hardin–Saff, Theorem 1, equation (11). The constant is
unspecified and common to the unit cube and all the indicated sets. -/
def bhsTransfer : Prop := ∀ k : ℝ, 3 < k → ∃ C : ℝ,
  Tendsto (rieszScaled (cube 1) k) atTop (𝓝 C) ∧
  ∀ (d : ℕ) (A : Set (Ambient d)), admissible3 A →
    Tendsto (rieszScaled A k) atTop (𝓝 (C / measure3 A ^ (k/3)))

end Crystal
