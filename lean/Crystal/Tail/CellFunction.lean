-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.CellModels
public import Crystal.Tail.CellAnalysis
public import Crystal.Limits.Cells

/-! The part of the residual that belongs to one cell, as a function of the edge lengths of the
cell: it vanishes to first order at unit lengths, and its second-order remainder is controlled by
the pressure and the envelope at `13/10`. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Cells (tetQ octQ)
open scoped Classical

/-! ### Definitions -/

/-- A regular tetrahedron deformed to given edge lengths. -/
def tetPsi : (Ed tetLt → ℝ) → Fin 4 → E3 := Classical.choose tetModel.coordinates
/-- A regular octahedron deformed to given edge lengths. -/
def octPsi : (Ed octLt → ℝ) → Fin 3 × Bool → E3 := Classical.choose octModel.coordinates

/-- The reduced volume of a tetrahedron as a function of its six edge lengths. -/
def DT (P : ℝ) (l : Ed tetLt → ℝ) : ℝ :=
  P*(hullVol (tetPsi l) - √2/12 - √2/24*∑ e, (l e - 1))
/-- The reduced volume and the reduced diagonal energy of an octahedron as a function of its twelve
edge lengths. -/
def DO (W : ℝ → ℝ) (P : ℝ) (l : Ed octLt → ℝ) : ℝ :=
  P*(hullVol (octPsi l) - √2/3 - √2/12*∑ e, (l e - 1)) + ∑ i, (W (diags (octPsi l) i) - W √2)
    - √2*deriv W √2/4*∑ e, (l e - 1)

/-- A permutation `σ` of the edges is induced by the permutation `π` of the vertices. -/
def Induced {ι : Type*} (lt : ι → ι → Prop) (π : Equiv.Perm ι) (σ : Equiv.Perm (Ed lt)) : Prop :=
  ∀ e, (σ e).1 = (π e.1.1, π e.1.2) ∨ (σ e).1 = (π e.1.2, π e.1.1)

/-- The bounds of the reduced cell functions on a ball around the unit lengths. -/
def Good {E : Type*} [Fintype E] (F : (E → ℝ) → ℝ) (ρ K : ℝ) : Prop :=
  (∀ x ∈ closedBall (1 : E → ℝ) ρ, DifferentiableAt ℝ F x) ∧ fderiv ℝ F 1 = 0 ∧
    ∀ x ∈ closedBall (1 : E → ℝ) ρ, ∀ y ∈ closedBall (1 : E → ℝ) ρ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K*‖x - y‖

/-! ### Isometries -/

/-- An isometry does not change the volume of a hull. -/
theorem hullVol_isometry {ι : Type*} (g : E3 ≃ᵢ E3) (p : ι → E3) :
    hullVol (fun i => g (p i)) = hullVol p := by
  have h1 : convexHull ℝ (range fun i => g (p i)) = g '' convexHull ℝ (range p) := by
    have h2 := (g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull (range p)
    have h3 : (g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap : E3 → E3) = g := rfl
    rw [h3] at h2
    rw [h2, ← range_comp]
    rfl
  rw [hullVol, hullVol, h1, measureReal_def, measureReal_def, Limits.image_volume]

theorem diags_isometry (g : E3 ≃ᵢ E3) (p : Fin 3 × Bool → E3) :
    diags (fun i => g (p i)) = diags p := funext fun _ => g.dist_eq _ _

theorem hullVol_perm {ι : Type*} (π : Equiv.Perm ι) (p : ι → E3) :
    hullVol (fun i => p (π i)) = hullVol p := by
  have : range (fun i => p (π i)) = range p := π.surjective.range_comp p
  rw [hullVol, hullVol, this]

section
variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} [Fintype (Ed lt)] {q : ι → E3}

omit [Fintype ι] [Fintype (Ed lt)] in
/-- A relabelled framework is an isometric image of the framework with the relabelled lengths. -/
theorem Model.relabel (h : Model lt q) {Ψ : (Ed lt → ℝ) → ι → E3} {ε : ℝ}
    (hΨ : ∀ p : ι → E3, (∀ i, dist (p i) (q i) ≤ ε) → ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (len lt p) i))
    {π : Equiv.Perm ι} {σ : Equiv.Perm (Ed lt)}
    (hπ : ∀ i j, dist (q (π i)) (q (π j)) = dist (q i) (q j)) (hσ : Induced lt π σ)
    {l : Ed lt → ℝ} (h1 : ∀ i, dist (Ψ l i) (q i) ≤ ε) (h2 : len lt (Ψ l) = l) :
    ∃ g : E3 ≃ᵢ E3, ∀ i, Ψ l (π i) = g (Ψ (l ∘ σ) i) := by
  have hl : len lt (fun i => Ψ l (π i)) = l ∘ σ := by
    funext e
    have h3 : l (σ e) = len lt (Ψ l) (σ e) := by rw [h2]
    rw [Function.comp_apply, h3]
    rcases hσ e with h4 | h4
    · simp only [len, h4]
    · simp only [len, h4, dist_comm (Ψ l (π e.1.1))]
  have := h.cover hΨ (r := fun i => q (π i)) hπ (p := fun i => Ψ l (π i)) fun i => h1 (π i)
  rwa [hl] at this

/-- Near the unit lengths the deformed models are close to the model and have the prescribed
lengths. -/
theorem local_radius {Ψ : (Ed lt → ℝ) → ι → E3} {ε : ℝ} (hε : 0 < ε) (h1 : Ψ 1 = q)
    (hc : ContDiffAt ℝ 2 Ψ 1) (hl : ∀ᶠ l in 𝓝 1, len lt (Ψ l) = l) :
    ∃ ρ > 0, ∀ l ∈ closedBall (1 : Ed lt → ℝ) ρ,
      (∀ i, dist (Ψ l i) (q i) ≤ ε) ∧ len lt (Ψ l) = l := by
  have h2 : Tendsto Ψ (𝓝 1) (𝓝 q) := by
    have := hc.continuousAt.tendsto
    rwa [h1] at this
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((h2.eventually (closedBall_mem_nhds q hε)).and hl)
  exact ⟨ρ, hρ, fun l hm => ⟨fun i => (dist_le_pi_dist _ q i).trans (hb hm).1, (hb hm).2⟩⟩

end

/-! ### A common radius -/

theorem dist_tetQ_perm (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    dist (tetQ (π i)) (tetQ (π j)) = dist (tetQ i) (tetQ j) := by
  by_cases h : i = j
  · rw [h, dist_self, dist_self]
  · rw [tetQ_unit i j h, tetQ_unit _ _ (π.injective.ne h)]

theorem dist_octQ_of_eq {i j : Fin 3 × Bool} (h1 : i.1 = j.1) (h2 : i ≠ j) :
    dist (octQ i) (octQ j) = √2 := by
  rcases i with ⟨a, s⟩
  rcases j with ⟨b, t⟩
  obtain rfl : a = b := h1
  cases s <;> cases t
  · exact absurd rfl h2
  · rw [dist_comm]; exact octQ_diag a
  · exact octQ_diag a
  · exact absurd rfl h2

theorem dist_octQ_perm {π : Equiv.Perm (Fin 3 × Bool)}
    (hπ : ∀ i j, (π i).1 = (π j).1 ↔ i.1 = j.1) (i j : Fin 3 × Bool) :
    dist (octQ (π i)) (octQ (π j)) = dist (octQ i) (octQ j) := by
  by_cases h : i = j
  · rw [h, dist_self, dist_self]
  by_cases h1 : i.1 = j.1
  · rw [dist_octQ_of_eq h1 h, dist_octQ_of_eq ((hπ i j).mpr h1) (π.injective.ne h)]
  · rw [octQ_unit i j h1, octQ_unit _ _ (mt (hπ i j).mp h1)]

/-- The derivative in length coordinates of a sum over the edges. -/
def edgeSum (E : Type*) [Fintype E] : (E → ℝ) →L[ℝ] ℝ :=
  ∑ e : E, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) e

theorem edgeSum_sub_one {E : Type*} [Fintype E] (l : E → ℝ) :
    edgeSum E (l - 1) = ∑ e, (l e - 1) := by
  simp [edgeSum, _root_.sum_apply]

theorem DT_eq (P : ℝ) (W : ℝ → ℝ) : DT P = cellF (fun l => hullVol (tetPsi l))
    (fun _ => (Fin.elim0 : Fin 0 → ℝ)) ((√2/24) • edgeSum (Ed tetLt)) 0 1 W P := by
  have h1 : tetPsi 1 = tetQ := (Classical.choose_spec tetModel.coordinates).choose_spec.2.1
  funext l
  simp only [DT, cellF, h1, hullVol_tetQ, _root_.smul_apply, edgeSum_sub_one, smul_eq_mul,
    Finset.univ_eq_empty, Finset.sum_empty, _root_.zero_apply, mul_zero, add_zero,
    sub_zero]

theorem DO_eq (W : ℝ → ℝ) (P : ℝ) : DO W P = cellF (fun l => hullVol (octPsi l))
    (fun l => diags (octPsi l)) ((√2/12) • edgeSum (Ed octLt)) ((√2/4) • edgeSum (Ed octLt))
    1 W P := by
  have h1 : octPsi 1 = octQ := (Classical.choose_spec octModel.coordinates).choose_spec.2.1
  funext l
  simp only [DO, cellF, h1, hullVol_octQ, _root_.smul_apply, edgeSum_sub_one, smul_eq_mul]
  ring

/-- There is one radius on which all statements about the two cells hold. -/
theorem cell_radius : ∃ ρ > 0, ρ ≤ 1/20 ∧
    (∀ p r : Fin 4 → E3, (∀ i j, dist (r i) (r j) = dist (tetQ i) (tetQ j)) →
      (∀ i, dist (p i) (r i) ≤ ρ) → ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (tetPsi (len tetLt p) i)) ∧
    (∀ p r : Fin 3 × Bool → E3, (∀ i j, dist (r i) (r j) = dist (octQ i) (octQ j)) →
      (∀ i, dist (p i) (r i) ≤ ρ) → ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (octPsi (len octLt p) i)) ∧
    (∀ l ∈ closedBall (1 : Ed tetLt → ℝ) ρ, ∀ π σ, Induced tetLt π σ →
      ∃ g : E3 ≃ᵢ E3, ∀ i, tetPsi l (π i) = g (tetPsi (l ∘ σ) i)) ∧
    (∀ l ∈ closedBall (1 : Ed octLt → ℝ) ρ, ∀ π σ, (∀ i j, (π i).1 = (π j).1 ↔ i.1 = j.1) →
      Induced octLt π σ → ∃ g : E3 ≃ᵢ E3, ∀ i, octPsi l (π i) = g (octPsi (l ∘ σ) i)) ∧
    ∀ b > 1, ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
      Good (DT P) ρ (C*(P + s^2*A (13/10))) ∧ Good (DO W P) ρ (C*(P + s^2*A (13/10))) := by
  obtain ⟨ε₁, hε₁, t1, tc, tl, tcov⟩ := Classical.choose_spec tetModel.coordinates
  obtain ⟨ε₂, hε₂, o1, oc, ol, ocov⟩ := Classical.choose_spec octModel.coordinates
  change tetPsi 1 = tetQ at t1
  change ContDiffAt ℝ 2 tetPsi 1 at tc
  change ∀ᶠ l in 𝓝 1, len tetLt (tetPsi l) = l at tl
  change octPsi 1 = octQ at o1
  change ContDiffAt ℝ 2 octPsi 1 at oc
  change ∀ᶠ l in 𝓝 1, len octLt (octPsi l) = l at ol
  obtain ⟨ρ₁, hρ₁, L₁⟩ := local_radius hε₁ t1 tc tl
  obtain ⟨ρ₂, hρ₂, L₂⟩ := local_radius hε₂ o1 oc ol
  -- the tetrahedron
  obtain ⟨ρ₃, hρ₃, B₁⟩ := cellF_bounds (a := (1 : Ed tetLt → ℝ))
    (v := fun l => hullVol (tetPsi l)) (δ := fun _ => (Fin.elim0 : Fin 0 → ℝ))
    (v₁ := (√2/24) • edgeSum (Ed tetLt)) (w₁ := 0)
    (ContDiffAt.comp (g := hullVol) (f := tetPsi) 1 (by rw [t1]; exact contDiffAt_hullVol_tet) tc)
    contDiffAt_const (fun i => i.elim0)
    (tetModel.deriv_coordinates t1 tc tl hasFDerivAt_hullVol_tet)
    (by simpa using hasFDerivAt_const (0:ℝ) (1 : Ed tetLt → ℝ))
  -- the octahedron
  obtain ⟨ρ₄, hρ₄, B₂⟩ := cellF_bounds (a := (1 : Ed octLt → ℝ))
    (v := fun l => hullVol (octPsi l)) (δ := fun l => diags (octPsi l))
    (v₁ := (√2/12) • edgeSum (Ed octLt)) (w₁ := (√2/4) • edgeSum (Ed octLt))
    (ContDiffAt.comp (g := hullVol) (f := octPsi) 1 (by rw [o1]; exact contDiffAt_hullVol_oct) oc)
    (ContDiffAt.comp (g := diags) (f := octPsi) 1 (by rw [o1]; exact contDiffAt_diags) oc)
    (fun i => by simp only [o1]; exact diags_octQ i)
    (octModel.deriv_coordinates o1 oc ol hasFDerivAt_hullVol_oct)
    (octModel.deriv_coordinates (F := fun p => ∑ i, diags p i) o1 oc ol hasFDerivAt_diags)
  let ρ := min (1/20) (min (min ε₁ ε₂) (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)))
  have r0 : ρ ≤ 1/20 := min_le_left _ _
  have r1 : ρ ≤ ε₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ρ ≤ ε₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have r' : ρ ≤ min (min ρ₁ ρ₂) (min ρ₃ ρ₄) := (min_le_right _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ ρ₁ := r'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r4 : ρ ≤ ρ₂ := r'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r5 : ρ ≤ ρ₃ := r'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r6 : ρ ≤ ρ₄ := r'.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, by positivity, r0, fun p r hr hp => tetModel.cover tcov hr fun i => (hp i).trans r1,
    fun p r hr hp => octModel.cover ocov hr fun i => (hp i).trans r2,
    fun l hl π σ hσ => ?_, fun l hl π σ hπ hσ => ?_, fun b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := L₁ l (closedBall_subset_closedBall r3 hl)
    exact tetModel.relabel tcov (dist_tetQ_perm π) hσ h1 h2
  · obtain ⟨h1, h2⟩ := L₂ l (closedBall_subset_closedBall r4 hl)
    exact octModel.relabel ocov (dist_octQ_perm hπ) hσ h1 h2
  · obtain ⟨C₁, hC₁, B₁⟩ := B₁ ρ r5 b hb
    obtain ⟨C₂, hC₂, B₂⟩ := B₂ ρ r6 b hb
    refine ⟨max C₁ C₂, by positivity, fun s hs W A P hW => ?_⟩
    have hω : 0 ≤ P + s^2*A (13/10) := by
      have := adm_P_nonneg (by linarith : 0 < s) hW
      have := (env_pos hW (by norm_num : (0:ℝ) < 13/10)).le
      positivity
    constructor
    · rw [DT_eq P W]
      obtain ⟨h1, h2, h3⟩ := B₁ s hs W A P hW
      refine ⟨h1, h2, fun x hx y hy => (h3 x hx y hy).trans ?_⟩
      gcongr
      exact le_max_left _ _
    · rw [DO_eq]
      obtain ⟨h1, h2, h3⟩ := B₂ s hs W A P hW
      refine ⟨h1, h2, fun x hx y hy => (h3 x hx y hy).trans ?_⟩
      gcongr
      exact le_max_right _ _

/-- The radius around the unit lengths on which the reduced cell functions are used. -/
def rhoC : ℝ := Classical.choose cell_radius/2

theorem rhoC_pos : 0 < rhoC := half_pos (Classical.choose_spec cell_radius).1

theorem rhoC_le : rhoC ≤ 1/40 := by
  have := (Classical.choose_spec cell_radius).2.1
  unfold rhoC
  linarith

theorem rhoC_radius : ∃ ρ, rhoC < ρ ∧ ρ = Classical.choose cell_radius :=
  ⟨_, half_lt_self (Classical.choose_spec cell_radius).1, rfl⟩

end Crystal.Tail
