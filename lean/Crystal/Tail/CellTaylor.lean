-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.CellFunction

/-! Properties of the reduced cell functions: values and derivatives at the unit lengths, the
Taylor formula with a quadratic remainder, invariance under relabelling of the vertices, and the
identity with the part of the residual that belongs to a cell of a configuration. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Cells (tetQ octQ)
open scoped Classical

variable {b s P : ℝ} {W A : ℝ → ℝ}

theorem two_rhoC : 2*rhoC = Classical.choose cell_radius := by unfold rhoC; ring

/-! ### The unit lengths -/

theorem DT_one (P : ℝ) : DT P 1 = 0 := by
  rw [DT_eq P 0]; exact cellF_self (fun i => i.elim0) _ _

theorem DO_one (W : ℝ → ℝ) (P : ℝ) : DO W P 1 = 0 := by
  rw [DO_eq]
  refine cellF_self (fun i => ?_) _ _
  have h1 : octPsi 1 = octQ := (Classical.choose_spec octModel.coordinates).choose_spec.2.1
  rw [h1, diags_octQ]

/-- Differentiability and the Lipschitz bound of the derivative for both cells. -/
theorem cell_good (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    Good (DT P) (2*rhoC) (C*(P + s^2*A (13/10))) ∧
      Good (DO W P) (2*rhoC) (C*(P + s^2*A (13/10))) := by
  rw [two_rhoC]
  exact (Classical.choose_spec cell_radius).2.2.2.2.2.2 b hb

theorem differentiableAt_DT (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P) {l : Ed tetLt → ℝ}
    (hl : ‖l - 1‖ ≤ 2*rhoC) : DifferentiableAt ℝ (DT P) l := by
  obtain ⟨C, -, hC⟩ := cell_good hb
  exact (hC s hs W A P h).1.1 l (by rwa [mem_closedBall, dist_eq_norm])

theorem differentiableAt_DO (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P) {l : Ed octLt → ℝ}
    (hl : ‖l - 1‖ ≤ 2*rhoC) : DifferentiableAt ℝ (DO W P) l := by
  obtain ⟨C, -, hC⟩ := cell_good hb
  exact (hC s hs W A P h).2.1 l (by rwa [mem_closedBall, dist_eq_norm])

/-- The first-order part of the reduced tetrahedron function vanishes at the unit lengths. -/
theorem fderiv_DT_one (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P) : fderiv ℝ (DT P) 1 = 0 := by
  obtain ⟨C, -, hC⟩ := cell_good hb
  exact (hC s hs W A P h).1.2.1

/-- The first-order part of the reduced octahedron function vanishes at the unit lengths. -/
theorem fderiv_DO_one (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P) :
    fderiv ℝ (DO W P) 1 = 0 := by
  obtain ⟨C, -, hC⟩ := cell_good hb
  exact (hC s hs W A P h).2.2.1

/-! ### Taylor formula -/

theorem norm_sq_le_sum {E : Type*} [Fintype E] (x : E → ℝ) : ‖x‖^2 ≤ ∑ e, x e^2 := by
  have h0 : 0 ≤ ∑ e, x e^2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have h1 : ‖x‖ ≤ √(∑ e, x e^2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun e => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun e => x e^2)
      (fun e _ => sq_nonneg _) (Finset.mem_univ e))
  calc ‖x‖^2 ≤ (√(∑ e, x e^2))^2 := by gcongr
    _ = _ := Real.sq_sqrt h0

theorem Good.taylor {E : Type*} [Fintype E] {F : (E → ℝ) → ℝ} {ρ K : ℝ} (h : Good F ρ K)
    (hK : 0 ≤ K) {l l' : E → ℝ} (hl : ‖l - 1‖ ≤ ρ) (hl' : ‖l' - 1‖ ≤ ρ) :
    |F l' - F l - fderiv ℝ F l (l' - l)| ≤ K*∑ e, (l' e - l e)^2 := by
  have h1 := taylor_of_lipschitz (a := (1 : E → ℝ)) hK h.1 h.2.2
    (x := l) (y := l') (by rwa [mem_closedBall, dist_eq_norm])
    (by rwa [mem_closedBall, dist_eq_norm])
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum (l' - l)) hK)

theorem Good.fderiv_le {E : Type*} [Fintype E] {F : (E → ℝ) → ℝ} {ρ K : ℝ} (h : Good F ρ K)
    (hρ : 0 ≤ ρ) {l : E → ℝ} (hl : ‖l - 1‖ ≤ ρ) : ‖fderiv ℝ F l‖ ≤ K*‖l - 1‖ := by
  have := h.2.2 l (by rwa [mem_closedBall, dist_eq_norm]) 1 (mem_closedBall_self hρ)
  rwa [h.2.1, sub_zero] at this

/-- The Taylor formula of first order for the two reduced cell functions. The remainder is at most
a constant times `P + s² A(13/10)` times the sum of the squared length differences. -/
theorem cell_taylor (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    (∀ l l' : Ed tetLt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |DT P l' - DT P l - fderiv ℝ (DT P) l (l' - l)|
        ≤ C*(P + s^2*A (13/10))*∑ e, (l' e - l e)^2) ∧
    (∀ l l' : Ed octLt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |DO W P l' - DO W P l - fderiv ℝ (DO W P) l (l' - l)|
        ≤ C*(P + s^2*A (13/10))*∑ e, (l' e - l e)^2) ∧
    (∀ l : Ed tetLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      ‖fderiv ℝ (DT P) l‖ ≤ C*(P + s^2*A (13/10))*‖l - 1‖) ∧
    (∀ l : Ed octLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      ‖fderiv ℝ (DO W P) l‖ ≤ C*(P + s^2*A (13/10))*‖l - 1‖) := by
  obtain ⟨C, hC, h⟩ := cell_good hb
  refine ⟨C, hC, fun s hs W A P hW => ?_⟩
  have h2 : 0 ≤ 2*rhoC := by linarith [rhoC_pos]
  have hK : 0 ≤ C*(P + s^2*A (13/10)) := by
    have := adm_P_nonneg (by linarith : 0 < s) hW
    have := (env_pos hW (by norm_num : (0:ℝ) < 13/10)).le
    positivity
  obtain ⟨hT, hO⟩ := h s hs W A P hW
  exact ⟨fun l l' h1 h2 => hT.taylor hK h1 h2, fun l l' h1 h2 => hO.taylor hK h1 h2,
    fun l h1 => hT.fderiv_le h2 h1, fun l h1 => hO.fderiv_le h2 h1⟩

/-- A partial derivative is bounded by the norm of the derivative. -/
theorem abs_partial_le {E : Type*} [Fintype E] (D : (E → ℝ) →L[ℝ] ℝ) (e : E) :
    |D (Pi.single e 1)| ≤ ‖D‖ := by
  have := D.le_opNorm (Pi.single e 1)
  rwa [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] at this

/-- A derivative applied to a vector is the sum of the partial derivatives. -/
theorem apply_eq_sum_partial {E : Type*} [Fintype E] (D : (E → ℝ) →L[ℝ] ℝ) (v : E → ℝ) :
    D v = ∑ e, D (Pi.single e 1)*v e := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-! ### Relabelling -/

/-- The edges are permuted along with the vertices. -/
theorem exists_induced {ι : Type*} {lt : ι → ι → Prop} (ha : ∀ i j, lt i j → ¬ lt j i)
    (π : Equiv.Perm ι) (h : ∀ i j, (lt (π i) (π j) ∨ lt (π j) (π i)) ↔ (lt i j ∨ lt j i)) :
    ∃ σ : Equiv.Perm (Ed lt), Induced lt π σ := by
  have hex : ∀ (π : Equiv.Perm ι),
      (∀ i j, (lt (π i) (π j) ∨ lt (π j) (π i)) ↔ (lt i j ∨ lt j i)) → ∀ e : Ed lt,
      ∃ e' : Ed lt, e'.1 = (π e.1.1, π e.1.2) ∨ e'.1 = (π e.1.2, π e.1.1) := by
    intro π h e
    rcases (h _ _).mpr (.inl e.2) with h1 | h1
    · exact ⟨⟨_, h1⟩, .inl rfl⟩
    · exact ⟨⟨_, h1⟩, .inr rfl⟩
  have huniq : ∀ e e' : Ed lt, e'.1 = e.1 ∨ e'.1 = e.1.swap → e' = e := by
    rintro ⟨⟨i, j⟩, h1⟩ ⟨⟨i', j'⟩, h2⟩ (h3 | h3)
    · exact Subtype.ext h3
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact absurd h1 (ha _ _ h2)
  have h' : ∀ i j, (lt (π.symm i) (π.symm j) ∨ lt (π.symm j) (π.symm i)) ↔ (lt i j ∨ lt j i) :=
    fun i j => by rw [← h, π.apply_symm_apply, π.apply_symm_apply]
  choose f hf using hex π h
  choose g hg using hex π.symm h'
  refine ⟨⟨f, g, fun e => huniq _ _ ?_, fun e => huniq _ _ ?_⟩, hf⟩
  · rcases hf e with h1 | h1 <;> rcases hg (f e) with h2 | h2 <;> simp [h2, h1, Prod.ext_iff]
  · rcases hg e with h1 | h1 <;> rcases hf (g e) with h2 | h2 <;> simp [h2, h1, Prod.ext_iff]

theorem exists_induced_tet (π : Equiv.Perm (Fin 4)) : ∃ σ, Induced tetLt π σ :=
  exists_induced (fun _ _ => lt_asymm) π fun i j => by
    simp only [lt_or_lt_iff_ne, π.injective.ne_iff]

theorem exists_induced_oct {π : Equiv.Perm (Fin 3 × Bool)}
    (hπ : ∀ i j, (π i).1 = (π j).1 ↔ i.1 = j.1) : ∃ σ, Induced octLt π σ :=
  exists_induced (fun _ _ => lt_asymm) π fun i j => by
    simp only [lt_or_lt_iff_ne, ne_eq, hπ]

/-- The reduced tetrahedron function does not depend on the labelling of the vertices. -/
theorem DT_relabel {π : Equiv.Perm (Fin 4)} {σ : Equiv.Perm (Ed tetLt)} (hσ : Induced tetLt π σ)
    {l : Ed tetLt → ℝ} (hl : ‖l - 1‖ ≤ 2*rhoC) (P : ℝ) : DT P (l ∘ σ) = DT P l := by
  obtain ⟨g, hg⟩ := (Classical.choose_spec cell_radius).2.2.2.2.1 l
    (by rwa [mem_closedBall, dist_eq_norm, ← two_rhoC]) π σ hσ
  have h1 : hullVol (tetPsi l) = hullVol (tetPsi (l ∘ σ)) := by
    rw [← hullVol_perm π, funext hg, hullVol_isometry]
  have h2 : ∑ e, ((l ∘ σ) e - 1) = ∑ e, (l e - 1) := Equiv.sum_comp σ fun e => l e - 1
  rw [DT, DT, h1, h2]

/-- The reduced octahedron function does not depend on the labelling of the vertices. -/
theorem DO_relabel {π : Equiv.Perm (Fin 3 × Bool)} {σ : Equiv.Perm (Ed octLt)}
    (hπ : ∀ i j, (π i).1 = (π j).1 ↔ i.1 = j.1) (hσ : Induced octLt π σ)
    {l : Ed octLt → ℝ} (hl : ‖l - 1‖ ≤ 2*rhoC) (W : ℝ → ℝ) (P : ℝ) :
    DO W P (l ∘ σ) = DO W P l := by
  obtain ⟨g, hg⟩ := (Classical.choose_spec cell_radius).2.2.2.2.2.1 l
    (by rwa [mem_closedBall, dist_eq_norm, ← two_rhoC]) π σ hπ hσ
  have h1 : hullVol (octPsi l) = hullVol (octPsi (l ∘ σ)) := by
    rw [← hullVol_perm π, funext hg, hullVol_isometry]
  have h2 : ∑ e, ((l ∘ σ) e - 1) = ∑ e, (l e - 1) := Equiv.sum_comp σ fun e => l e - 1
  -- the diagonals are permuted
  have hd : ∀ i, diags (octPsi (l ∘ σ)) i = diags (octPsi l) (π (i, true)).1 := fun i => by
    have h3 : diags (octPsi (l ∘ σ)) i
        = dist (octPsi l (π (i, true))) (octPsi l (π (i, false))) := by
      rw [hg, hg, g.dist_eq]; rfl
    have h4 : (π (i, true)).1 = (π (i, false)).1 := (hπ _ _).mpr rfl
    have h5 : π (i, true) ≠ π (i, false) := π.injective.ne (by simp)
    rw [h3]
    revert h4 h5
    generalize π (i, true) = x
    generalize π (i, false) = y
    rcases x with ⟨a, u⟩
    rcases y with ⟨c, v⟩
    rintro rfl h5
    cases u <;> cases v
    · exact absurd rfl h5
    · exact dist_comm _ _
    · rfl
    · exact absurd rfl h5
  have hinj : Function.Injective fun i : Fin 3 => (π (i, true)).1 := fun i j h => (hπ _ _).mp h
  have h6 : ∑ i, (W (diags (octPsi (l ∘ σ)) i) - W √2) = ∑ i, (W (diags (octPsi l) i) - W √2) := by
    simp only [hd]
    exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj))
      fun i => W (diags (octPsi l) i) - W √2
  rw [DO, DO, h1, h2, h6]

theorem norm_comp_sub_one {E : Type*} [Fintype E] (σ : Equiv.Perm E) (l : E → ℝ) :
    ‖l ∘ σ - 1‖ ≤ ‖l - 1‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => norm_le_pi_norm (l - 1) (σ e)

/-- The derivative of a function that is invariant under a permutation of the variables. -/
theorem fderiv_of_invariant {E : Type*} [Fintype E] {F : (E → ℝ) → ℝ} {σ : Equiv.Perm E}
    {l : E → ℝ} (h : ∀ᶠ l' in 𝓝 l, F (l' ∘ σ) = F l') (hd : DifferentiableAt ℝ F (l ∘ σ))
    (v : E → ℝ) : fderiv ℝ F (l ∘ σ) (v ∘ σ) = fderiv ℝ F l v := by
  let S : (E → ℝ) →L[ℝ] (E → ℝ) :=
    ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) (σ e)
  have hS : ∀ v, S v = v ∘ σ := fun v => rfl
  have h1 : HasFDerivAt (fun l' => F (l' ∘ σ)) ((fderiv ℝ F (l ∘ σ)).comp S) l :=
    HasFDerivAt.comp (g := F) (f := S) l hd.hasFDerivAt S.hasFDerivAt
  have h2 := h1.congr_of_eventuallyEq (h.mono fun _ h => h.symm)
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, hS]

theorem eventually_near {E : Type*} [Fintype E] {l : E → ℝ} (hl : ‖l - 1‖ ≤ rhoC) :
    ∀ᶠ l' in 𝓝 l, ‖l' - 1‖ ≤ 2*rhoC := by
  have h1 : ContinuousAt (fun l' : E → ℝ => ‖l' - 1‖) l := by fun_prop
  exact (h1.eventually (gt_mem_nhds (show ‖l - 1‖ < 2*rhoC by linarith [rhoC_pos]))).mono
    fun _ h => le_of_lt h

/-- The partial derivatives of the reduced tetrahedron function are permuted along with the
vertices. -/
theorem fderiv_DT_relabel (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P)
    {π : Equiv.Perm (Fin 4)} {σ : Equiv.Perm (Ed tetLt)} (hσ : Induced tetLt π σ)
    {l : Ed tetLt → ℝ} (hl : ‖l - 1‖ ≤ rhoC) (v : Ed tetLt → ℝ) :
    fderiv ℝ (DT P) (l ∘ σ) (v ∘ σ) = fderiv ℝ (DT P) l v :=
  fderiv_of_invariant ((eventually_near hl).mono fun _ h => DT_relabel hσ h P)
    (differentiableAt_DT hb hs h ((norm_comp_sub_one σ l).trans
      (hl.trans (by linarith [rhoC_pos])))) v

/-- The partial derivatives of the reduced octahedron function are permuted along with the
vertices. -/
theorem fderiv_DO_relabel (hb : 1 < b) (hs : 1 ≤ s) (h : Adm b s W A P)
    {π : Equiv.Perm (Fin 3 × Bool)} {σ : Equiv.Perm (Ed octLt)}
    (hπ : ∀ i j, (π i).1 = (π j).1 ↔ i.1 = j.1) (hσ : Induced octLt π σ)
    {l : Ed octLt → ℝ} (hl : ‖l - 1‖ ≤ rhoC) (v : Ed octLt → ℝ) :
    fderiv ℝ (DO W P) (l ∘ σ) (v ∘ σ) = fderiv ℝ (DO W P) l v :=
  fderiv_of_invariant ((eventually_near hl).mono fun _ h => DO_relabel hπ hσ h W P)
    (differentiableAt_DO hb hs h ((norm_comp_sub_one σ l).trans
      (hl.trans (by linarith [rhoC_pos])))) v

/-! ### Cells of a configuration -/

/-- A symmetric sum over ordered adjacent pairs is twice the sum over the edges. -/
theorem sum_adjacent {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} [DecidableRel lt]
    (ha : ∀ i j, lt i j → ¬ lt j i) {c : ι → ι → Prop} (hc : ∀ i j, c i j ↔ (lt i j ∨ lt j i))
    {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if c i j then f i j else 0)/2 = ∑ e : Ed lt, f e.1.1 e.1.2 := by
  rw [sum_edges lt fun e => f e.1 e.2]
  have h1 : ∀ i j, (if c i j then f i j else 0)
      = (if lt i j then f i j else 0) + (if lt j i then f j i else 0) := fun i j => by
    rw [if_congr (hc i j) rfl rfl]
    by_cases h : lt i j
    · simp [h, ha i j h]
    · by_cases h' : lt j i
      · simp [h, h', hf i j]
      · simp [h, h']
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if lt j i then f j i else 0)]
  ring

theorem dist_close {ι : Type*} {p r q : ι → E3} {ρ : ℝ}
    (hr : ∀ i j, dist (r i) (r j) = dist (q i) (q j)) (hp : ∀ i, dist (p i) (r i) ≤ ρ) (i j : ι) :
    |dist (p i) (p j) - dist (q i) (q j)| ≤ 2*ρ := by
  rw [← hr]
  have h1 := dist_triangle4 (p i) (r i) (r j) (p j)
  have h2 := dist_triangle4 (r i) (p i) (p j) (r j)
  have h3 := hp i
  have h4 := hp j
  rw [dist_comm (r j)] at h1
  rw [dist_comm (r i) (p i)] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The edge lengths of a framework close to a model are close to `1`. -/
theorem len_close {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} [Fintype (Ed lt)] {p r q : ι → E3}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Model lt q) (hr : ∀ i j, dist (r i) (r j) = dist (q i) (q j))
    (hp : ∀ i, dist (p i) (r i) ≤ ρ) : ‖len lt p - 1‖ ≤ 2*ρ := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun e => ?_
  have := dist_close hr hp e.1.1 e.1.2
  rwa [h.unit _ _ e.2] at this

/-- Sums over the vertex set of a cell as sums over the labels. -/
theorem sum_cell {ι : Type*} [Fintype ι] {S : Finset E3} {p : ι → E3}
    (hi : Function.Injective p) (hS : (S : Set E3) = range p) :
    S = Finset.univ.map ⟨p, hi⟩ := by
  ext x
  rw [← Finset.mem_coe, hS]
  simp

/-- The part of the residual that belongs to a tetrahedron of a configuration is the reduced
tetrahedron function of its edge lengths. -/
theorem DC_tet {Z : Set E3} {S : Finset E3} {p r : Fin 4 → E3} (W : ℝ → ℝ) (P : ℝ)
    (hS : (S : Set E3) = range p) (hZ : ∀ i, p i ∈ Z)
    (hr : ∀ i j, dist (r i) (r j) = dist (tetQ i) (tetQ j)) (hp : ∀ i, dist (p i) (r i) ≤ rhoC) :
    DC W P Z S = DT P (len tetLt p) := by
  have hρ := rhoC_le
  have hd : ∀ i j, i ≠ j → 0.9 < dist (p i) (p j) ∧ dist (p i) (p j) < 1.1 := fun i j h => by
    have := abs_le.mp (dist_close hr hp i j)
    rw [tetQ_unit i j h] at this
    constructor <;> linarith [this.1, this.2]
  have hi : Function.Injective p := fun i j h => by
    by_contra hne
    have := (hd i j hne).1
    rw [h, dist_self] at this
    norm_num at this
  have hc : ∀ i j, Ct Z (p i) (p j) ↔ (tetLt i j ∨ tetLt j i) := fun i j => by
    rw [lt_or_lt_iff_ne]
    exact ⟨fun h hij => h.2.2.1 (by rw [hij]), fun h => ⟨hZ i, hZ j, hi.ne h, (hd i j h).2⟩⟩
  have hS' := sum_cell hi hS
  have h4 : S.card = 4 := by rw [hS', Finset.card_map]; simp
  have he : eSum Z (· - 1) S = ∑ e, (len tetLt p e - 1) := by
    rw [eSum, hS']
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    exact sum_adjacent (lt := tetLt) (fun _ _ => lt_asymm) hc
      (f := fun i j => dist (p i) (p j) - 1) fun i j => by rw [dist_comm]
  obtain ⟨g, hg⟩ := (Classical.choose_spec cell_radius).2.2.1 p r hr fun i =>
    (hp i).trans (by rw [← two_rhoC]; linarith [rhoC_pos])
  have hv : vol S = hullVol (tetPsi (len tetLt p)) := by
    rw [vol, hS, ← hullVol_isometry g, ← funext hg]; rfl
  rw [DC, ite_eq_left h4, DT, he, hv]

/-- The part of the residual that belongs to an octahedron of a configuration is the reduced
octahedron function of its edge lengths. -/
theorem DC_oct {Z : Set E3} {S : Finset E3} {p r : Fin 3 × Bool → E3} (W : ℝ → ℝ) (P : ℝ)
    (hS : (S : Set E3) = range p) (hZ : ∀ i, p i ∈ Z)
    (hr : ∀ i j, dist (r i) (r j) = dist (octQ i) (octQ j)) (hp : ∀ i, dist (p i) (r i) ≤ rhoC) :
    DC W P Z S = DO W P (len octLt p) := by
  have hρ := rhoC_le
  have hd : ∀ i j : Fin 3 × Bool, i.1 ≠ j.1 → 0.9 < dist (p i) (p j) ∧ dist (p i) (p j) < 1.1 :=
    fun i j h => by
      have := abs_le.mp (dist_close hr hp i j)
      rw [octQ_unit i j h] at this
      constructor <;> linarith [this.1, this.2]
  have h2 : (1.4 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ho : ∀ i j : Fin 3 × Bool, i.1 = j.1 → i ≠ j → 1.1 ≤ dist (p i) (p j) := fun i j h h' => by
    have := abs_le.mp (dist_close hr hp i j)
    rw [dist_octQ_of_eq h h'] at this
    linarith [this.1]
  have hi : Function.Injective p := fun i j h => by
    by_contra hne
    by_cases h1 : i.1 = j.1
    · have := ho i j h1 hne
      rw [h, dist_self] at this
      norm_num at this
    · have := (hd i j h1).1
      rw [h, dist_self] at this
      norm_num at this
  have hc : ∀ i j, Ct Z (p i) (p j) ↔ (octLt i j ∨ octLt j i) := fun i j => by
    rw [lt_or_lt_iff_ne]
    refine ⟨fun h hij => ?_, fun h => ⟨hZ i, hZ j, hi.ne fun h' => h (by rw [h']), (hd i j h).2⟩⟩
    exact (ho i j hij fun h' => h.2.2.1 (by rw [h'])).not_gt h.2.2.2
  have hS' := sum_cell hi hS
  have h4 : ¬ S.card = 4 := by rw [hS', Finset.card_map]; simp
  have he : eSum Z (· - 1) S = ∑ e, (len octLt p e - 1) := by
    rw [eSum, hS']
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    exact sum_adjacent (lt := octLt) (fun _ _ => lt_asymm) hc
      (f := fun i j => dist (p i) (p j) - 1) fun i j => by rw [dist_comm]
  have hoS : oSum Z (fun l => W l - W √2) S = ∑ i, (W (diags p i) - W √2) := by
    rw [oSum, hS']
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, hc, hi.ne_iff, ne_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, octLt, diags,
      dist_comm (p (_, false)) (p (_, true))]
    ring
  obtain ⟨g, hg⟩ := (Classical.choose_spec cell_radius).2.2.2.1 p r hr fun i =>
    (hp i).trans (by rw [← two_rhoC]; linarith [rhoC_pos])
  have hv : vol S = hullVol (octPsi (len octLt p)) := by
    rw [vol, hS, ← hullVol_isometry g, ← funext hg]; rfl
  have hdg : diags p = diags (octPsi (len octLt p)) := by
    rw [← diags_isometry g (octPsi (len octLt p)), ← funext hg]
  rw [DC, ite_eq_right h4, DO, he, hv, hoS, hdg]

end Crystal.Tail
