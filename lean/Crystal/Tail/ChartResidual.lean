-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Regular.ChartTransfer
public import Crystal.Regular.PureValue
public import Crystal.Tail.DyadicPieces
public import Crystal.Tail.ChartPaths
public import Crystal.Cells.PatchRigidity

/-! The truncated residual at the centre of a chart as a finite sum over labels. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular

variable {a : ℤ → ℤ} {Z : Set E3} {x : E3} {r ε : ℝ} {φ : Ix → E3}

/-! ### Finite sets of labels -/

/-- Only finitely many labels lie in a ball. -/
theorem labels_finite (ha : IsWord a) (i : Ix) (N : ℤ) : {k : Ix | q3 a i k ≤ N}.Finite := by
  have h1 := Cells.finite_site_closedBall (letter a) (bar a (1,1) i) (|(N:ℝ)| + 1)
  refine (h1.preimage (f := bar a (1,1)) (bar_one_injective ha).injOn).subset fun k hk => ?_
  refine ⟨bar_mem a k, ?_⟩
  rw [mem_closedBall, dist_comm]
  have h2 := bar_dist_sq_one a i k
  have h3 : (q3 a i k : ℝ) ≤ N := by exact_mod_cast hk
  have h4 := dist_nonneg (x := bar a (1,1) i) (y := bar a (1,1) k)
  have h5 := le_abs_self (N:ℝ)
  nlinarith [abs_nonneg (N:ℝ)]

/-- The labels in contact with a label. -/
def ctIx (a : ℤ → ℤ) (i : Ix) : Set Ix := {k | q3 a i k = 3}
/-- The labels beyond the octahedral partners that can contribute to the truncated sum. -/
def farIx (a : ℤ → ℤ) (i : Ix) : Set Ix := {k | 8 ≤ q3 a i k ∧ q3 a i k ≤ 27}
/-- The cells at a label. -/
def cellIx (a : ℤ → ℤ) (i : Ix) : Set (Finset Ix) := {T | (idTet a T ∨ idOct a T) ∧ i ∈ T}

theorem ctIx_finite (ha : IsWord a) (i : Ix) : (ctIx a i).Finite :=
  (labels_finite ha i 3).subset fun _ hk => le_of_eq hk

theorem farIx_finite (ha : IsWord a) (i : Ix) : (farIx a i).Finite :=
  (labels_finite ha i 27).subset fun _ hk => hk.2

theorem tets_finite (ha : IsWord a) (i : Ix) : {T | idTet a T ∧ i ∈ T}.Finite :=
  finite_of_ncard_ne_zero (by rw [(ideal_tet ha i).1]; norm_num)

theorem octs_finite (ha : IsWord a) (i : Ix) : {T | idOct a T ∧ i ∈ T}.Finite :=
  finite_of_ncard_ne_zero (by rw [(ideal_oct ha i).1]; norm_num)

/-! ### The three sums -/

theorem base_dom {ρ : ℝ} : (q3 a 0 0 : ℝ) ≤ 3*ρ^2 := by
  rw [q3_self]; push_cast; positivity

theorem far_dom (hr : 5 ≤ r) {k : Ix} (hk : k ∈ farIx a 0) : (q3 a 0 k : ℝ) ≤ 3*r^2 := by
  have h1 : (q3 a 0 k : ℝ) ≤ 27 := by exact_mod_cast hk.2
  nlinarith

/-- The contact energies at the centre of a chart. -/
theorem _root_.Crystal.Regular.Chart.contact_part (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) (f : E3 → ℝ) :
    ∑ᶠ y ∈ {y | Ct Z x y}, f y = ∑ᶠ k ∈ ctIx a 0, f (φ k) := by
  have h1 := h.contacts_bijOn hr hε (i := 0) base_dom
  rw [h.base] at h1
  exact (finsum_mem_eq_of_bijOn φ h1 fun k _ => rfl).symm

/-- The cell energies at the centre of a chart. -/
theorem _root_.Crystal.Regular.Chart.cell_part (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) (F : Finset E3 → ℝ) :
    ∑ᶠ S ∈ {S | (isTet Z S ∨ isOct Z S) ∧ x ∈ S}, F S
      = ∑ᶠ T ∈ {T | idTet a T ∧ 0 ∈ T}, F (T.image φ)
        + ∑ᶠ T ∈ {T | idOct a T ∧ 0 ∈ T}, F (T.image φ) := by
  have h4 := h.tet_bijOn hr hε (i := 0) base_dom
  have h6 := h.oct_bijOn hr hε (i := 0) base_dom
  rw [h.base] at h4 h6
  rw [finsum_mem_eq_of_bijOn (g := F) _ h4 fun T _ => rfl,
    finsum_mem_eq_of_bijOn (g := F) _ h6 fun T _ => rfl]
  have e : {S | (isTet Z S ∨ isOct Z S) ∧ x ∈ S}
      = {S | isTet Z S ∧ x ∈ S} ∪ {S | isOct Z S ∧ x ∈ S} := by
    ext S; simp only [mem_ofPred_eq, mem_union]; tauto
  rw [e, finsum_mem_union]
  · rw [Set.disjoint_left]
    rintro S ⟨h1, -⟩ ⟨h2, -⟩
    have := h1.1
    rw [h2.1] at this
    norm_num at this
  · rw [← h4.image_eq]; exact (tets_finite h.word 0).image _
  · rw [← h6.image_eq]; exact (octs_finite h.word 0).image _

/-- The remaining pairs at the centre of a chart. -/
theorem _root_.Crystal.Regular.Chart.pair_part (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) (W : ℝ → ℝ) :
    ∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W0 W (dist x y)
      = ∑ᶠ k ∈ farIx a 0, W0 W (dist x (φ k)) := by
  set p : Set E3 := {y | y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} with hp
  have h0 := base_dom (a := a) (ρ := r)
  have hmem : ∀ k ∈ farIx a 0, φ k ∈ p := fun k hk => by
    have hk' := far_dom hr hk
    refine ⟨h.mem k hk', fun he => ?_, fun hc => ?_, fun ho => ?_⟩
    · rw [← h.base] at he
      have := h.inj hk' h0 he
      rw [this] at hk
      have := hk.1
      rw [q3_self] at this
      norm_num at this
    · rw [← h.base, h.contact_iff hε h0 hk'] at hc
      have := hk.1
      omega
    · obtain ⟨l, hl, he⟩ := (h.opp_iff hr hε _).1 ho
      have hl' : (q3 a 0 l : ℝ) ≤ 3*r^2 := by rw [hl]; push_cast; nlinarith
      rw [h.inj hl' hk' he] at hl
      have := hk.1
      omega
  have hsupp : ∀ y ∈ p, W0 W (dist x y) ≠ 0 → y ∈ φ '' farIx a 0 := fun y hy hne => by
    have h1 : dist x y < 2.51 := by
      by_contra hc
      refine hne (W0_of_ge W ?_)
      have := sqrt_six_bounds.2
      unfold eta0
      push Not at hc
      linarith
    obtain ⟨k, hk, rfl⟩ := h.surj y hy.1 (by rw [dist_comm]; linarith)
    refine ⟨k, ?_, rfl⟩
    have h2 := abs_le.1 (h.abs_dist_sub_le hε h0 hk)
    rw [h.base] at h2
    have h3 : (q3 a 0 k : ℝ) ≤ 27 := by
      have := (dq_le_iff a 0 k (by norm_num : (0:ℝ) ≤ 2.56)).1 (by linarith)
      linarith
    refine ⟨?_, by exact_mod_cast h3⟩
    by_contra h4
    rcases table h.word (show q3 a 0 k < 9 by omega) with e | e | e | e
    · exact hy.2.1 (by rw [← e.2, h.base])
    · exact hy.2.2.1 (by rw [← h.base]; exact (h.contact_iff hε h0 hk).2 e.1)
    · exact hy.2.2.2 ((h.opp_iff hr hε _).2 ⟨k, e.1, rfl⟩)
    · omega
  have hinj : InjOn φ (farIx a 0) := fun k hk l hl he => h.inj (far_dom hr hk) (far_dom hr hl) he
  have hfin := (farIx_finite h.word 0).image φ
  refine (tsum_subtype p fun y => W0 W (dist x y)).trans ?_
  rw [tsum_eq_sum (s := hfin.toFinset), ← finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_image hinj]
  · refine finsum_mem_congr rfl fun k hk => ?_
    rw [indicator_of_mem (hmem k hk)]
  · intro y hy
    rw [Finite.mem_toFinset] at hy
    by_cases hyp : y ∈ p
    · rw [indicator_of_mem hyp]
      by_contra hne
      exact hy (hsupp y hyp hne)
    · exact indicator_of_notMem hyp _

/-- The truncated residual at the centre of a chart as a sum over labels. -/
theorem _root_.Crystal.Regular.Chart.res0_eq (h : Chart Z x r ε a φ) (hr : 5 ≤ r)
    (hε : ε ≤ 1/50) (W : ℝ → ℝ) (P : ℝ) :
    Res0 W P Z x = 1/2*∑ᶠ k ∈ ctIx a 0, FF W (dist x (φ k))
      + (∑ᶠ T ∈ {T | idTet a T ∧ 0 ∈ T}, DC W P Z (T.image φ)/(T.image φ).card
        + ∑ᶠ T ∈ {T | idOct a T ∧ 0 ∈ T}, DC W P Z (T.image φ)/(T.image φ).card)
      + 1/2*∑ᶠ k ∈ farIx a 0, W0 W (dist x (φ k)) := by
  rw [Res0, h.contact_part hr hε fun y => FF W (dist x y), h.cell_part hr hε fun S => DC W P Z S/S.card, h.pair_part hr hε]

/-- The two truncations of the interaction agree. -/
theorem W0_eq (W : ℝ → ℝ) : Regular.W0 W = W0 W := by
  funext t
  unfold Regular.W0 W0 cutoff chi eta0
  rfl

/-- The truncated site sum of an ideal stacking over the same labels. -/
theorem Sid_eq_far (a : ℤ → ℤ) (W : ℝ → ℝ) :
    Sid W a 0 = 1/2*∑ᶠ k ∈ farIx a 0, W0 W (dq a 0 k) := by
  unfold Sid
  rw [W0_eq]
  congr 1
  have e : ∀ k, √((q3 a 0 k : ℝ)/3) = dq a 0 k := fun k => by
    rw [← dq_sq, sqrt_sq (dq_nonneg _ _ _)]
  simp only [e]
  refine finsum_mem_inter_support_eq' _ _ _ fun k hk => ⟨fun h8 => ⟨h8, ?_⟩, fun h => h.1⟩
  have h1 : dq a 0 k < 3 := by
    by_contra hc
    refine hk (W0_of_ge W ?_)
    have := sqrt_six_bounds.2
    unfold eta0
    push Not at hc
    linarith
  have h2 := (dq_le_iff a 0 k (by norm_num : (0:ℝ) ≤ 3)).1 h1.le
  have h3 : (q3 a 0 k : ℝ) ≤ 27 := by linarith
  exact_mod_cast h3

end Crystal.Tail
