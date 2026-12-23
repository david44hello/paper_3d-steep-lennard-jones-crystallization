-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.ChartResidual
public import Crystal.Tail.CellTaylor

/-! Sums over the cells at a label as sums over labelled copies of the two model cells. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical InnerProductSpace
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Cells (tetQ octQ)

/-! ### Finite sums over sets -/

/-- The elements of a finite set, and the empty set otherwise. -/
def fs {α : Type*} (s : Set α) : Finset α := if h : s.Finite then h.toFinset else ∅

theorem mem_fs {α : Type*} {s : Set α} (h : s.Finite) {x : α} : x ∈ fs s ↔ x ∈ s := by
  rw [fs, dite_eq_left h, Finite.mem_toFinset]

theorem sum_fs {α : Type*} {s : Set α} (h : s.Finite) (f : α → ℝ) :
    ∑ᶠ x ∈ s, f x = ∑ x ∈ fs s, f x := by
  rw [fs, dite_eq_left h, finsum_mem_eq_finite_toFinset_sum]

/-! ### Labelled copies of a model -/

/-- Three times the squared distances of the vertices of the unit tetrahedron. -/
def MT (i j : Fin 4) : ℤ := if i = j then 0 else 3
/-- Three times the squared distances of the vertices of the unit octahedron. -/
def MO (i j : Fin 3 × Bool) : ℤ := if i = j then 0 else if i.1 = j.1 then 6 else 3

section
variable {a : ℤ → ℤ} {ι : Type*} [Fintype ι] {M : ι → ι → ℤ} {x : Ix}

/-- The labelled copies of a model in an ideal stacking with a vertex at `x`. -/
def Labs (a : ℤ → ℤ) (M : ι → ι → ℤ) (x : Ix) : Set (ι → Ix) :=
  {σ | (∀ i j, q3 a (σ i) (σ j) = M i j) ∧ ∃ i, σ i = x}

/-- The number of symmetries of a model. -/
def symN (M : ι → ι → ℤ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm ι => ∀ i j, M (π i) (π j) = M i j).card

theorem symN_pos (M : ι → ι → ℤ) : 0 < symN M :=
  Finset.card_pos.2 ⟨1, by simp⟩

omit [Fintype ι] in
theorem labs_le (hM : ∀ i j, M i j ≤ 6) {σ : ι → Ix} (h : σ ∈ Labs a M x) (j : ι) :
    q3 a x (σ j) ≤ 6 := by
  obtain ⟨h1, i, rfl⟩ := h
  rw [h1]; exact hM i j

theorem labs_finite (ha : IsWord a) (hM : ∀ i j, M i j ≤ 6) (x : Ix) : (Labs a M x).Finite :=
  (Set.Finite.pi' fun _ : ι => labels_finite ha x 6).subset fun _ h j => labs_le hM h j

omit [Fintype ι] in
theorem labs_injective (hM : ∀ i j, M i j = 0 → i = j) {σ : ι → Ix} (h : σ ∈ Labs a M x) :
    Function.Injective σ := fun i j hij => hM i j (by rw [← h.1, hij, q3_self])

/-- All labelled copies with the same vertices differ by a symmetry of the model. -/
theorem labs_fiber (hM : ∀ i j, M i j = 0 → i = j) {σ₀ : ι → Ix} (h₀ : σ₀ ∈ Labs a M x)
    {L : Finset (ι → Ix)} (hL : ∀ σ, σ ∈ L ↔ σ ∈ Labs a M x) :
    (L.filter fun σ => Finset.univ.image σ = Finset.univ.image σ₀).card = symN M := by
  have inj₀ := labs_injective hM h₀
  symm
  refine Finset.card_bij (fun π _ => σ₀ ∘ π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ
    obtain ⟨h1, i, hi⟩ := h₀
    rw [Finset.mem_filter, hL]
    refine ⟨⟨fun i j => ?_, π.symm i, by simp [hi]⟩, ?_⟩
    · simp only [Function.comp_apply, h1, hπ.2]
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩⟩
  · intro π _ π' _ h
    ext i
    exact inj₀ (congrFun h i)
  · intro σ hσ
    rw [Finset.mem_filter, hL] at hσ
    obtain ⟨h1, h2⟩ := hσ
    have inj := labs_injective hM h1
    have hex : ∀ i, ∃ j, σ₀ j = σ i := fun i => by
      have : σ i ∈ Finset.univ.image σ₀ := by
        rw [← h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simpa using this
    choose f hf using hex
    have hfi : Function.Injective f := fun i j h => inj (by rw [← hf, ← hf, h])
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i j => ?_⟩
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← h₀.1, hf, hf, h1.1]
    · funext i
      exact hf i

/-- A sum over cells as a sum over labelled copies of the model. -/
theorem sum_labs (ha : IsWord a) (hM6 : ∀ i j, M i j ≤ 6) (hM0 : ∀ i j, M i j = 0 → i = j)
    {C : Set (Finset Ix)} (hC : ∀ T, T ∈ C ↔ ∃ σ ∈ Labs a M x, Finset.univ.image σ = T)
    (f : Finset Ix → ℝ) :
    ∑ᶠ T ∈ C, f T = (∑ σ ∈ fs (Labs a M x), f (Finset.univ.image σ))/symN M := by
  have hf := labs_finite ha hM6 x
  have hCf : C.Finite := (hf.image fun σ => Finset.univ.image σ).subset fun T hT => by
    obtain ⟨σ, h1, h2⟩ := (hC T).1 hT
    exact ⟨σ, h1, h2⟩
  have hN : (symN M : ℝ) ≠ 0 := by exact_mod_cast (symN_pos M).ne'
  rw [eq_div_iff hN, sum_fs hCf, ← Finset.sum_fiberwise_of_maps_to (s := fs (Labs a M x))
    (t := fs C) (g := fun σ => Finset.univ.image σ)
    (fun σ hσ => (mem_fs hCf).2 ((hC _).2 ⟨σ, (mem_fs hf).1 hσ, rfl⟩)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨σ₀, h1, rfl⟩ := (hC T).1 ((mem_fs hCf).1 hT)
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const,
    labs_fiber hM0 h1 fun σ => mem_fs hf, nsmul_eq_mul, mul_comm]

end

/-! ### Tetrahedra and octahedra -/

theorem MT_le (i j : Fin 4) : MT i j ≤ 6 := by unfold MT; split_ifs <;> norm_num
theorem MO_le (i j : Fin 3 × Bool) : MO i j ≤ 6 := by unfold MO; split_ifs <;> norm_num
theorem MT_zero (i j : Fin 4) (h : MT i j = 0) : i = j := by
  unfold MT at h; split_ifs at h with h1; exacts [h1, absurd h (by norm_num)]
theorem MO_zero (i j : Fin 3 × Bool) (h : MO i j = 0) : i = j := by
  unfold MO at h
  split_ifs at h with h1 h2
  exacts [h1, absurd h (by norm_num), absurd h (by norm_num)]

variable {a : ℤ → ℤ} {x : Ix}

theorem tet_labs (T : Finset Ix) :
    T ∈ {T | idTet a T ∧ x ∈ T} ↔ ∃ σ ∈ Labs a MT x, Finset.univ.image σ = T := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    let e := T.equivFinOfCardEq h1
    have hinj : Function.Injective fun i => (e.symm i : Ix) :=
      Subtype.val_injective.comp e.symm.injective
    refine ⟨fun i => (e.symm i : Ix), ⟨fun i j => ?_, e ⟨x, h3⟩, by simp⟩, ?_⟩
    · unfold MT
      split_ifs with h
      · rw [h, q3_self]
      · exact h2 _ (e.symm i).2 _ (e.symm j).2 fun h' => h (hinj h')
    · ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hk; exact ⟨e ⟨k, hk⟩, by simp⟩
  · rintro ⟨σ, hσ, rfl⟩
    have inj := labs_injective MT_zero hσ
    refine ⟨⟨by rw [Finset.card_image_of_injective _ inj]; simp, ?_⟩, ?_⟩
    · intro k hk k' hk' hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk'
      rw [hσ.1, MT, ite_eq_right fun h => hne (by rw [h])]
    · obtain ⟨-, i, rfl⟩ := hσ
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The vertices of an ideal octahedron can be numbered like those of the model. -/
theorem oct_labels (ha : IsWord a) {T : Finset Ix} (hT : idOct a T) :
    ∃ σ : Fin 3 × Bool → Ix, (∀ i j, q3 a (σ i) (σ j) = MO i j) ∧ Finset.univ.image σ = T := by
  obtain ⟨c, hc⟩ := unit_oct ha hT
  obtain ⟨v, hv, hr⟩ := hc.exists_labels
  have hinj := bar_one_injective ha
  have hex : ∀ i : Fin 3 × Bool, ∃ k ∈ T,
      bar a (1,1) k = c + (if i.2 then v i.1 else -v i.1) := fun i => by
    have : c + (if i.2 then v i.1 else -v i.1) ∈ ((T.image (bar a (1,1)) : Finset E3) : Set E3) := by
      rw [hr]; exact ⟨i, rfl⟩
    simpa using this
  choose σ hσT hσ using hex
  refine ⟨σ, fun i j => ?_, ?_⟩
  · have h1 := bar_dist_sq_one a (σ i) (σ j)
    rw [hσ, hσ, dist_eq_norm, add_sub_add_left_eq_sub] at h1
    have h2 : ‖(if i.2 then v i.1 else -v i.1) - (if j.2 then v j.1 else -v j.1)‖^2
        = (MO i j : ℝ)/3 := by
      rcases i with ⟨i, s⟩
      rcases j with ⟨j, t⟩
      have hn : ∀ i, ‖v i‖^2 = 1/2 := fun i => by
        rw [← real_inner_self_eq_norm_sq, hv, ite_eq_left rfl]
      have e3 := hv i j
      rw [norm_sub_sq_real]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl] at e3
        cases s <;> cases t <;>
          simp only [MO, Bool.false_eq_true, ite_true, ite_false, norm_neg, inner_neg_left,
            inner_neg_right, hn, e3, Prod.mk.injEq, true_and, reduceCtorEq] <;>
          norm_num
      · rw [ite_eq_right hij] at e3
        cases s <;> cases t <;>
          simp only [MO, Bool.false_eq_true, ite_true, ite_false, norm_neg, inner_neg_left,
            inner_neg_right, hn, e3, Prod.mk.injEq, hij, false_and] <;>
          norm_num
    have h3 : ((q3 a (σ i) (σ j) : ℤ) : ℝ) = (MO i j : ℤ) := by
      have := h1.symm.trans h2
      linarith
    exact_mod_cast h3
  · ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hσT i
    · intro hk
      have h1 : bar a (1,1) k ∈ ((T.image (bar a (1,1)) : Finset E3) : Set E3) :=
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)
      rw [hr] at h1
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, hinj (by rw [hσ]; exact hi)⟩

theorem oct_labs (ha : IsWord a) (T : Finset Ix) :
    T ∈ {T | idOct a T ∧ x ∈ T} ↔ ∃ σ ∈ Labs a MO x, Finset.univ.image σ = T := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨σ, h3, rfl⟩ := oct_labels ha h1
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h2
    exact ⟨σ, ⟨h3, i, hi⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    have inj := labs_injective MO_zero hσ
    refine ⟨⟨by rw [Finset.card_image_of_injective _ inj]; simp, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      refine ⟨σ (i.1, !i.2), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩, ?_⟩
      · exact inj.ne fun h => by simp [Prod.ext_iff] at h
      · rw [hσ.1]; simp [MO, Prod.ext_iff]
      · rintro l ⟨h1, h2, h3⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
        rw [hσ.1] at h3
        have h4 : j ≠ i := fun h => h2 (by rw [h])
        have h5 : i.1 = j.1 := by
          by_contra h
          exact h3 (by rw [MO, ite_eq_right (Ne.symm h4), ite_eq_right h])
        congr 1
        rcases i with ⟨i, s⟩
        rcases j with ⟨j, t⟩
        simp only at h5
        subst h5
        cases s <;> cases t <;> simp_all
    · obtain ⟨-, i, rfl⟩ := hσ
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-! ### Cells of a chart -/

theorem dist_tetQ_MT (i j : Fin 4) : dist (tetQ i) (tetQ j) ^ 2 = (MT i j : ℝ)/3 := by
  unfold MT
  split_ifs with h
  · simp [h]
  · rw [tetQ_unit i j h]; norm_num

theorem dist_octQ_MO (i j : Fin 3 × Bool) : dist (octQ i) (octQ j) ^ 2 = (MO i j : ℝ)/3 := by
  unfold MO
  split_ifs with h h1
  · simp [h]
  · rw [dist_octQ_of_eq h1 h, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [octQ_unit i j h1]; norm_num

section
variable {ι : Type*} [Fintype ι] {M : ι → ι → ℤ} {Q : ι → E3} {Z : Set E3} {p : E3} {r ε : ℝ}
  {φ : Ix → E3} {σ : ι → Ix}

omit [Fintype ι] in
theorem labs_dom (hr : 5 ≤ r) (hM : ∀ i j, M i j ≤ 6) (hσ : σ ∈ Labs a M 0) (i : ι) :
    (q3 a 0 (σ i) : ℝ) ≤ 3*r^2 := by
  have h1 : (q3 a 0 (σ i) : ℝ) ≤ 6 := by exact_mod_cast labs_le hM hσ i
  nlinarith

/-- The number and the set of the vertices of a labelled cell of a chart. -/
theorem _root_.Crystal.Regular.Chart.labs_vertices (h : Chart Z p r ε a φ) (hr : 5 ≤ r) (hM : ∀ i j, M i j ≤ 6)
    (hM0 : ∀ i j, M i j = 0 → i = j) (hσ : σ ∈ Labs a M 0) :
    ((Finset.univ.image σ).image φ).card = Fintype.card ι ∧
      (((Finset.univ.image σ).image φ : Finset E3) : Set E3) = range fun i => φ (σ i) := by
  have hinj : Function.Injective (φ ∘ σ) := fun i j hij =>
    labs_injective hM0 hσ (h.inj (labs_dom hr hM hσ i) (labs_dom hr hM hσ j) hij)
  constructor
  · rw [Finset.image_image, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · ext y; simp

omit [Fintype ι] in
/-- A labelled cell of a chart is close to an isometric image of the model. -/
theorem _root_.Crystal.Regular.Chart.labs_near (h : Chart Z p r ε a φ) (hr : 5 ≤ r) (hM : ∀ i j, M i j ≤ 6)
    (hQ : ∀ i j, dist (Q i) (Q j) ^ 2 = (M i j : ℝ)/3) (hσ : σ ∈ Labs a M 0) :
    ∃ t : ι → E3, (∀ i j, dist (t i) (t j) = dist (Q i) (Q j)) ∧
      ∀ i, dist (φ (σ i)) (t i) ≤ ε := by
  obtain ⟨g, hg⟩ := h.near
  refine ⟨fun i => g.symm (bar a (1,1) (σ i)), fun i j => ?_, fun i => ?_⟩
  · rw [g.symm.dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, bar_dist_sq_one, hσ.1, hQ]
  · have := hg (σ i) (labs_dom hr hM hσ i)
    rwa [← g.dist_eq, g.apply_symm_apply]

end

variable {Z : Set E3} {p : E3} {r ε : ℝ} {φ : Ix → E3}

/-- The energies of the tetrahedra at the centre of a chart. -/
theorem _root_.Crystal.Regular.Chart.tet_part (h : Chart Z p r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ rhoC) (W : ℝ → ℝ) (P : ℝ) :
    ∑ᶠ T ∈ {T | idTet a T ∧ 0 ∈ T}, DC W P Z (T.image φ)/(T.image φ).card
      = (∑ σ ∈ fs (Labs a MT 0), DT P (len tetLt (φ ∘ σ)))/(4*symN MT) := by
  have e : ∀ σ ∈ fs (Labs a MT 0), DC W P Z ((Finset.univ.image σ).image φ)
      /((Finset.univ.image σ).image φ).card = DT P (len tetLt (φ ∘ σ))/4 := fun σ hσ => by
    rw [mem_fs (labs_finite h.word MT_le 0)] at hσ
    obtain ⟨h1, h2⟩ := h.labs_vertices hr MT_le MT_zero hσ
    obtain ⟨t, ht, ht'⟩ := h.labs_near hr MT_le dist_tetQ_MT hσ
    rw [h1, DC_tet (p := φ ∘ σ) W P h2 (fun i => h.mem _ (labs_dom hr MT_le hσ i)) ht
      fun i => (ht' i).trans hε]
    norm_num
  rw [sum_labs h.word MT_le MT_zero tet_labs
    (fun T => DC W P Z (T.image φ)/(T.image φ).card), Finset.sum_congr rfl e,
    ← Finset.sum_div, div_div]

/-- The energies of the octahedra at the centre of a chart. -/
theorem _root_.Crystal.Regular.Chart.oct_part (h : Chart Z p r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ rhoC) (W : ℝ → ℝ) (P : ℝ) :
    ∑ᶠ T ∈ {T | idOct a T ∧ 0 ∈ T}, DC W P Z (T.image φ)/(T.image φ).card
      = (∑ σ ∈ fs (Labs a MO 0), DO W P (len octLt (φ ∘ σ)))/(6*symN MO) := by
  have e : ∀ σ ∈ fs (Labs a MO 0), DC W P Z ((Finset.univ.image σ).image φ)
      /((Finset.univ.image σ).image φ).card = DO W P (len octLt (φ ∘ σ))/6 := fun σ hσ => by
    rw [mem_fs (labs_finite h.word MO_le 0)] at hσ
    obtain ⟨h1, h2⟩ := h.labs_vertices hr MO_le MO_zero hσ
    obtain ⟨t, ht, ht'⟩ := h.labs_near hr MO_le dist_octQ_MO hσ
    rw [h1, DC_oct (p := φ ∘ σ) W P h2 (fun i => h.mem _ (labs_dom hr MO_le hσ i)) ht
      fun i => (ht' i).trans hε]
    norm_num
  rw [sum_labs h.word MO_le MO_zero (oct_labs h.word)
    (fun T => DC W P Z (T.image φ)/(T.image φ).card), Finset.sum_congr rfl e,
    ← Finset.sum_div, div_div]

/-- The truncated residual at the centre of a chart as a function of the lengths of its labels. -/
def labRes (W : ℝ → ℝ) (P : ℝ) (a : ℤ → ℤ) (φ : Ix → E3) : ℝ :=
  1/2*∑ k ∈ fs (ctIx a 0), FF W (dist (φ 0) (φ k))
    + (∑ σ ∈ fs (Labs a MT 0), DT P (len tetLt (φ ∘ σ)))/(4*symN MT)
    + (∑ σ ∈ fs (Labs a MO 0), DO W P (len octLt (φ ∘ σ)))/(6*symN MO)
    + 1/2*∑ k ∈ fs (farIx a 0), W0 W (dist (φ 0) (φ k))

theorem _root_.Crystal.Regular.Chart.res0_labels (h : Chart Z p r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) (hε' : ε ≤ rhoC)
    (W : ℝ → ℝ) (P : ℝ) : Res0 W P Z p = labRes W P a φ := by
  rw [h.res0_eq hr hε, h.tet_part hr hε', h.oct_part hr hε', sum_fs (ctIx_finite h.word 0),
    sum_fs (farIx_finite h.word 0), labRes, h.base]
  ring

end Crystal.Tail
