-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Affected
public import Crystal.Proofs.SurfaceLower
public import Crystal.Proofs.Local

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Defects
open Tiling

def fail (S : Finset Point) (win : Set Point → Prop) (R ε : ℝ) (x : Point) : Prop :=
  ¬ ∃ V, win V ∧ matchesAt S x V R ε

/-- A finite local chart implication. For one retained root only, assume a
large enough neighborhood contains no high-cost site. The finite sample and
the normalized periodic set need coincide only on that neighborhood. -/
def fixedFit (win : Set Point → Prop) (a : ℝ) (C : Charts) (A : Model) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ (U : Periodic) (K : Cut), K.valid C U →
    ∀ z ∈ K.Z.reps, ∀ (S : Finset Point) (x : Point), x ∈ S →
      (∀ q : Point, a⁻¹ * dist q x ≤ r → (z + a⁻¹ • (q - x) ∈ U.sites ↔ q ∈ S)) →
      (∀ y ∈ K.Y.reps, near K.Y z y r → price K A C y < δ) →
      ∃ V, win V ∧ matchesAt S x V R ε

def padding (X : Periodic) (L : ℝ) :=
  ∀ x ∈ X.reps, ∀ y ∈ X.sites, y ∉ X.reps → L ≤ dist x y

variable {X U : Periodic} {a t r p b s c d B p₀ : ℝ} {C : Charts} {K : Cut}
  {D : Branches} {T : PathData} {win : Set Point → Prop}

theorem localCopy (ha : 0 < a) (padded : padding X (a*r+1))
    {x z : Point} (hx : x ∈ X.reps) (hz : z-a⁻¹ • x ∈ L (Dilate.cell (inv_pos.mpr ha) X))
    (q : Point) (hq : a⁻¹ * dist q x ≤ r) :
    z + a⁻¹ • (q - x) ∈ (Dilate.cell (inv_pos.mpr ha) X).sites ↔ q ∈ X.reps := by
  let U := Dilate.cell (inv_pos.mpr ha) X
  let v : L U := ⟨_,hz⟩
  have eq : z + a⁻¹ • (q-x) = a⁻¹ • q + v.val := by
    change _ = a⁻¹ • q + (z - a⁻¹ • x)
    rw [smul_sub]
    abel
  rw [eq]
  constructor
  · intro hi
    have ret := Tiling.add_shift hi (-v)
    rw [Dilate.sites,show (-v).val = -v.val by rfl,add_neg_cancel_right] at ret
    obtain ⟨q',h',eq'⟩ := ret
    have hq' : q' = q := smul_right_injective Point (inv_pos.mpr ha).ne' eq'
    subst q'
    by_contra h
    have hdist := padded _ hx q h' h
    rw [dist_comm] at hdist
    rw [inv_mul_le_iff₀ ha] at hq
    linarith only [hdist,hq]
  · intro h
    apply Tiling.add_shift _ v
    rw [Dilate.sites]
    exact Set.mem_image_of_mem _ (Copies.rep h)

theorem normalizedCost (aP : AtPressure b s p D T C)
    (sc : Scales c d B p₀) (e : Estimates C c d B p₀ (T.model p)) (X : Periodic)
    (hv : K.valid C (Dilate.cell (inv_pos.mpr aP.unit_pos) X)) :
    K.excess (T.model p) =
      K.Y.n * (T.scale b s p * (enthalpy (lj b s) p X - bulk (lj b s) p)) := by
  have v := aP.unit_pos
  have hs : 0 < T.scale b s p := Real.rpow_pos_of_pos v _
  have press : (T.model p).P * ((T.unitLength p)⁻¹)^3 / T.scale b s p = p := by
    have factor := PathData.factors (b := b) (s := s) v
    apply Eq.trans _ aP.pressure.symm
    field_simp
    linear_combination -(T.model p).P * factor
  rw [repeatExcess hv (Tiling.invariant _),Dilate.changeUnits _ hs (Surface.scaleLJ aP),
    press,mul_sub (T.scale b s p),aP.best_value sc e]

/-- Uniformly in the sample size and all possible supercells, the fraction
of bad roots is bounded by a fixed multiple of the specific excess. -/
theorem finiteEstimate (hc : C.valid) (sc : Scales c d B p₀)
    (aP : AtPressure b s p D T C) (e : Estimates C c d B p₀ (T.model p))
    (fit : fixedFit win (T.unitLength p) C (T.model p))
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ L H : ℝ, 1 ≤ L ∧ 0 < H ∧ ∀ X : Periodic, padding X L →
      frequency (X.reps.filter (fail X.reps win R ε)) X.n ≤
        H * (enthalpy (lj b s) p X - bulk (lj b s) p) := by
  obtain ⟨r,δ,hr,hδ,hδ',uniform⟩ := fit R ε hR hε
  obtain ⟨F,hF⟩ := finiteCover r
  let A := T.model p
  let a := T.unitLength p
  have ha := aP.unit_pos
  have hk := coeff_pos sc.cpos e.tail
  have hs : 0 < T.scale b s p := Real.rpow_pos_of_pos ha _
  let H := (1 + F.card : ℝ)*T.scale b s p / (coefficient c A*δ)
  refine ⟨a*r+1,H,le_add_of_nonneg_left (mul_pos ha hr).le,
    div_pos (mul_pos (by positivity) hs) (mul_pos hk hδ),?_⟩
  intro X hp
  let U := Dilate.cell (inv_pos.mpr ha) X
  obtain ⟨K,hv,hb⟩ := Assembly.assemble sc e U
  let bad := fail X.reps win R ε
  let miss := fun z => bad ((a⁻¹)⁻¹ • z)
  have witness : ∀ z ∈ K.Z.reps, event U miss z →
      ∃ y ∈ alarms K A C δ, near K.Y z y r := by
    rintro z hz ⟨u,hu,hbad,hshift⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have missx : bad x := by
      simpa only [miss,a,inv_smul_smul₀ (inv_pos.mpr ha).ne'] using hbad
    by_contra h
    apply missx
    apply uniform U K hv z hz X.reps x hx (localCopy ha hp hx hshift)
    intro y hy near'
    exact lt_of_not_ge fun big => h ⟨y,Finset.mem_filter.mpr ⟨hy,big⟩,near'⟩
  have card := affected hc hv hF hδ' (event U miss) witness
  have frac := share hv.1 (Copies.normalized hv.2.1) miss
  unfold U miss at frac
  rw [physicalFrequency,Dilate.population] at frac
  have energy := pays hv e.pressure sc.cpos hb
  rw [normalizedCost aP sc e X hv] at energy
  have both := (mul_le_mul_of_nonneg_left card hk.le).trans_eq
    (mul_left_comm _ (1+(F.card:ℝ)) _)
  have key := both.trans (mul_le_mul_of_nonneg_left energy (by positivity))
  change ((X.reps.filter bad).card : ℝ) / X.n ≤ _
  rw [← frac]
  have hy := K.Y.n_pos
  unfold H
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hy (mul_pos hk hδ)]
  linarith only [key]

end Defects

end Crystal
