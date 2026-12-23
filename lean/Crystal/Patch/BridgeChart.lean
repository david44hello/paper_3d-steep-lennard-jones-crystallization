-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.Statements
public import Crystal.Regular.ChartLabels
public import Crystal.Cut.Defs
public import Crystal.Proofs.Copies
import Mathlib.Tactic

/-!
# Charts and contacts of a cut

The charts at the regular sites of a cut are matched with patches of an ideal stacking with integer
letters. Near a regular site the neighbours of a cut are the contacts, and the types and the basal
contacts are read off from the contact graph.
-/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

/-! ### Letters -/

/-- The letters of a stacking as integers. -/
def letters (σ : ℤ → Fin 3) (j : ℤ) : ℤ := ((σ j).val : ℤ)

theorem letters_dvd {σ : ℤ → Fin 3} {i j : ℤ} (h : (3:ℤ) ∣ letters σ i - letters σ j) :
    σ i = σ j := by
  unfold letters at h
  have h1 := (σ i).isLt
  have h2 := (σ j).isLt
  apply Fin.ext
  omega

theorem isWord_letters {σ : ℤ → Fin 3} (h : ∀ k, σ k ≠ σ (k+1)) : IsWord (letters σ) :=
  fun j hd => h j (letters_dvd hd).symm

theorem height_one : hcpH (1,1) = √(2/3) := by
  unfold hcpH
  norm_num

/-- The sites of the unit stacking are the sites of the Barlow packing with the same letters. -/
theorem range_bar (σ : ℤ → Fin 3) : range (bar (letters σ) (1,1)) = barlow σ := by
  ext x
  constructor
  · rintro ⟨⟨i, j, k⟩, rfl⟩
    refine ⟨i, j, k, ?_, ?_, ?_⟩
    · change 1*((i:ℝ) + (j:ℝ)/2 + ((letters σ k : ℤ) : ℝ)/2) = _
      unfold letters; push_cast; ring
    · change 1*(√3/2*(j:ℝ) + √3/6*((letters σ k : ℤ) : ℝ)) = _
      unfold letters; push_cast; ring
    · change (k:ℝ)*hcpH (1,1) = _
      rw [height_one]
  · rintro ⟨i, j, k, h0, h1, h2⟩
    refine ⟨(i, j, k), ?_⟩
    ext t
    fin_cases t
    · change 1*((i:ℝ) + (j:ℝ)/2 + ((letters σ k : ℤ) : ℝ)/2) = x 0
      rw [h0]; unfold letters; push_cast; ring
    · change 1*(√3/2*(j:ℝ) + √3/6*((letters σ k : ℤ) : ℝ)) = x 1
      rw [h1]; unfold letters; push_cast; ring
    · change (k:ℝ)*hcpH (1,1) = x 2
      rw [h2, height_one]

theorem bar_origin {a : ℤ → ℤ} (h : a 0 = 0) (z : ℝ × ℝ) : bar a z 0 = 0 := by
  ext t
  fin_cases t <;> simp [bar, h]

/-! ### Charts -/

/-- A chart of the main statement is a chart with integer letters, for each smaller radius and each
larger tolerance. The type of the chart is the type of the layer of its base site. -/
theorem chart_of_chartAt {C : Charts} {S : Set Point} {x : Point} {cubic : Bool}
    (h : chartAt C S x cubic) (hx : x ∈ S) {r ε : ℝ} (hr : 1 ≤ r) (hc : r ≤ C.collar)
    (hε : C.ε ≤ ε) (hε1 : C.ε ≤ 1) :
    ∃ a φ, Chart S x r ε a φ ∧ (cubic = true ↔ ¬ (3:ℤ) ∣ a (0+1) - a (0-1)) := by
  obtain ⟨σ, f, U, φ, s0, word, type, fx, φx, US, SU, inj, cod, onto, near⟩ := h
  have a0 : letters σ 0 = 0 := by unfold letters; rw [s0]; rfl
  have b0 := bar_origin a0 (1,1)
  have hxU : x ∈ U := SU ⟨hx, mem_closedBall_self (by linarith)⟩
  have ex : ∀ i, (q3 (letters σ) 0 i : ℝ) ≤ 3*r^2 → ∃ u ∈ U, φ u = bar (letters σ) (1,1) i := by
    intro i hi
    refine onto ⟨range_bar σ ▸ mem_range_self i, ?_⟩
    have h1 := (dq_le_iff (letters σ) 0 i (by linarith)).2 hi
    unfold dq at h1
    rw [b0] at h1
    rw [mem_closedBall, dist_comm]
    exact h1.trans hc
  let ψ : Ix → E3 := fun i =>
    if hi : (q3 (letters σ) 0 i : ℝ) ≤ 3*r^2 then (ex i hi).choose else x
  have hψ : ∀ i, (q3 (letters σ) 0 i : ℝ) ≤ 3*r^2 →
      ψ i ∈ U ∧ φ (ψ i) = bar (letters σ) (1,1) i := by
    intro i hi
    have := (ex i hi).choose_spec
    simp only [ψ, dite_eq_left hi]
    exact this
  have hz : (q3 (letters σ) 0 0 : ℝ) ≤ 3*r^2 := by rw [q3_self]; push_cast; positivity
  refine ⟨letters σ, ψ, ⟨isWord_letters word, ?_, fun i hi => US (hψ i hi).1, ?_, ?_, f, ?_⟩, ?_⟩
  · exact inj (hψ 0 hz).1 hxU (((hψ 0 hz).2.trans b0).trans φx.symm)
  · intro i hi k hk e
    have h1 : bar (letters σ) (1,1) i = bar (letters σ) (1,1) k := by
      rw [← (hψ i hi).2, ← (hψ k hk).2, e]
    have h2 := bar_dist_sq_one (letters σ) i k
    rw [h1, dist_self] at h2
    have h3 : (q3 (letters σ) i k : ℝ) = 0 := by linarith
    exact (q3_eq_zero_iff (isWord_letters word)).1 (by exact_mod_cast h3)
  · intro y hy hd
    have hyU : y ∈ U := SU ⟨hy, mem_closedBall.2 (by linarith)⟩
    obtain ⟨i, hi⟩ := (range_bar σ).symm ▸ cod (mem_image_of_mem φ hyU)
    have h1 := near y hyU
    have h2 : dist (f y) 0 ≤ r - 1 := by rw [← fx, f.dist_eq]; exact hd
    have h3 : dq (letters σ) 0 i ≤ r := by
      unfold dq
      rw [b0, hi, dist_comm]
      linarith [dist_triangle_left (φ y) 0 (f y)]
    have h4 := (dq_le_iff (letters σ) 0 i (by linarith)).1 h3
    exact ⟨i, h4, inj (hψ i h4).1 hyU ((hψ i h4).2.trans hi)⟩
  · intro i hi
    have h1 := near (ψ i) (hψ i hi).1
    rw [(hψ i hi).2] at h1
    exact h1.trans hε
  · rw [type]
    refine not_congr ⟨fun e => ?_, fun e => (letters_dvd e).symm⟩
    change (3:ℤ) ∣ letters σ 1 - letters σ (-1)
    unfold letters
    rw [e, sub_self]
    exact dvd_zero 3

/-- All sites at distance at most `6` from the base site of a chart have twelve contacts. -/
theorem ncard_near {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}
    (h : Chart Z x r ε a φ) (hr : 10 ≤ r) (hε : ε ≤ 1/50) {y : E3} (hy : y ∈ Z)
    (hd : dist x y ≤ 6) : {z | Ct Z y z}.ncard = 12 := by
  obtain ⟨i, hi, rfl⟩ := h.surj y hy (by rw [dist_comm]; linarith)
  have h1 := abs_le.1 (h.abs_dist_sub_le hε (Chart.zero_mem (by linarith)) hi)
  rw [h.base] at h1
  have h2 : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2 := (dq_le_iff a 0 i (by linarith)).1 (by linarith)
  have hb := h.contacts_bijOn (by linarith) hε h2
  rw [← hb.image_eq, hb.injOn.ncard_image, ncard_contacts h.word]

/-! ### Basal contacts -/

/-- In a hexagonal environment exactly the contacts inside the layer have an antipodal contact. -/
theorem check_antipodal : ∀ s ∈ ({1,2} : Finset ℤ), ∀ k ∈ star s s,
    (k.2.2 = 0 ↔ ∃ k' ∈ star s s, 12 ≤ q3 (cw s s) k k') := by decide +kernel

theorem ideal_antipodal {a : ℤ → ℤ} (ha : IsWord a) {i k : Ix}
    (ht : (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1)) (hk : q3 a i k = 3) :
    k.2.2 = i.2.2 ↔ ∃ k', q3 a i k' = 3 ∧ 12 ≤ q3 a k k' := by
  have h := isNormal_red ha i
  have hsub := (check_star_card _ h.one _ h.neg).2.2.1
  have h2 : ∀ q ∈ star (red a i 1) (red a i (-1)), |q.2.2| ≤ 1 := fun q hq =>
    layer_of_nearBox (hsub hq)
  rw [contact_mv_iff ha] at hk
  rw [← red_eq_iff] at ht
  have h1 := check_antipodal _ h.one (mv a i k) (by rw [ht] at hk ⊢; exact hk)
  rw [mv_layer, sub_eq_zero] at h1
  rw [h1]
  constructor
  · rintro ⟨p, hp, hq⟩
    have hp' : p ∈ star (red a i 1) (red a i (-1)) := by rw [← ht]; exact hp
    refine ⟨(mv a i).symm p, ?_, ?_⟩
    · rw [contact_mv_iff ha, Equiv.apply_symm_apply]; exact hp'
    · rw [← q3_mv a i, Equiv.apply_symm_apply, q3_cw h.zero (h2 _ hk) (h2 _ hp'), ← ht]
      exact hq
  · rintro ⟨k', hk', hq⟩
    rw [contact_mv_iff ha] at hk'
    refine ⟨mv a i k', by rw [← ht] at hk'; exact hk', ?_⟩
    rw [← q3_mv a i, q3_cw h.zero (h2 _ hk) (h2 _ hk'), ← ht] at hq
    exact hq

/-- At a hexagonal base site the basal contacts are those with a nearly antipodal contact. -/
theorem isBasal_iff_antipodal {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}
    (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/100) (hH : isH Z x) {y : E3}
    (hy : Ct Z x y) : isBasal Z x y ↔ ∃ z, Ct Z x z ∧ 1.95 < dist y z := by
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*(r-3)^2 := by rw [q3_self]; push_cast; positivity
  have hε' : ε ≤ 1/50 := by linarith
  have hb := h.contacts_bijOn hr hε' h0
  have hd : ∀ k, q3 a 0 k = 3 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    dom_mono (by linarith) (by linarith) (dom_contact (by linarith) h0 hk)
  have hH' := hH
  rw [← h.base] at hH' hy
  obtain ⟨k, hk, rfl⟩ := hb.surjOn hy
  have h1 := h.isBasal_iff hr hε' h0 hH' hk
  rw [h.base] at h1 hb
  rw [h1, ideal_antipodal h.word ((h.isH_iff hr hε' h0).1 hH') hk]
  have key : ∀ k', q3 a 0 k' = 3 → |dist (φ k) (φ k') - dq a k k'| ≤ 1/50 := by
    intro k' hk'
    obtain ⟨g, hg⟩ := h.near
    have h1 := hg k (hd k hk)
    have h2 := hg k' (hd k' hk')
    have h3 := dist_dist_dist_le (g (φ k)) (g (φ k')) (bar a (1,1) k) (bar a (1,1) k')
    rw [g.dist_eq, Real.dist_eq] at h3
    exact h3.trans (by linarith)
  constructor
  · rintro ⟨k', hk', hq⟩
    refine ⟨φ k', hb.mapsTo hk', ?_⟩
    have h2 := abs_le.1 (key k' hk')
    have h3 := dq_sq a k k'
    have h4 := dq_nonneg a k k'
    have h5 : (12:ℝ) ≤ q3 a k k' := by exact_mod_cast hq
    have h6 : 2 ≤ dq a k k' := by nlinarith
    linarith [h2.1]
  · rintro ⟨z, hz, hq⟩
    obtain ⟨k', hk', rfl⟩ := hb.surjOn hz
    refine ⟨k', hk', ?_⟩
    have h2 := abs_le.1 (key k' hk')
    have h3 := dq_sq a k k'
    have h6 : 1.93 < dq a k k' := by linarith [h2.2]
    have h7 : (11:ℝ) < q3 a k k' := by nlinarith
    have h8 : 11 < q3 a k k' := by exact_mod_cast h7
    omega

end Crystal.Patch
