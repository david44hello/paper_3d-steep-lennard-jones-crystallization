-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.Statements
public import Crystal.Cut.VolumeCut
public import Crystal.Patch.Bridge
public import Crystal.Patch.BridgeShares
import Mathlib.Tactic

/-!
# Assembly of Theorem 6.1

The localized volume bound and the comparison on the regular part are combined with pruning
and the scalar conditions.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology Hales
open scoped Classical

/-- The estimates in Theorem 6.1 from the published facts, with a box and a tolerance as small and
a boundary constant as large as prescribed. The chart constants in `D` are chosen before the boundary
constant. The sites near a regular site have full stars. -/
theorem cut_estimates (score : ScoreFacts) (contact : ContactFacts) {b box₀ ε₀ : ℝ}
    (hb : 1 < b) (hbox₀ : 0 < box₀) (hε₀ : 0 < ε₀) :
    ∃ D : Charts, ∀ B₀ : ℝ, ∃ (C : Charts) (c d B p₀ : ℝ),
      C = {D with η := C.η, count := C.count} ∧ C.valid ∧ C.L = 4 ∧ 10 ≤ C.collar ∧
      C.box ≤ box₀ ∧ C.ε ≤ ε₀ ∧ B₀ ≤ B ∧ Scales c d B p₀ ∧
      ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed → A.relaxed C.box →
        0 ≤ A.P ∧ 0 < A.J ∧ A.best - A.ref ≤ c ∧ ∃ loss : ℝ, 0 ≤ loss ∧
          (A.W (Real.sqrt 6)/6 + loss ≤ -A.J/12 ∨
            24*(A.W (Real.sqrt 6)/6 + loss + A.J/12) ≤ |A.gF - A.gH|) ∧
          ∀ X : Periodic, ∃ K : Cut, Pieces C c d B p₀ loss A X K ∧ Collared K C := by
  obtain ⟨L, collar, ε, box, δ₁, B₁, four, ten, hL, hcollar, hε, hε', hbox, hbox', small, small',
    hδ, hB₁, patch⟩ := Patch.regular_patch hb hbox₀ hε₀
  obtain ⟨δ, hδ', cut⟩ := volume_cut_collared score contact hL hcollar hε hε' hbox hbox' hδ
  refine ⟨⟨δ, 0, L, collar, ε, box, 0⟩, fun B₀ => ?_⟩
  obtain ⟨B, hB, le₁, le₀⟩ : ∃ B : ℝ, 0 < B ∧ B₁ ≤ B ∧ B₀ ≤ B :=
    ⟨max B₁ B₀, hB₁.trans_le (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, valid, eδ, eL, ecollar, eε, ebox, d, hd, cut⟩ := cut B hB
  have eC : C = ⟨δ, C.η, L, collar, ε, box, C.count⟩ := by
    rw [← eδ, ← eL, ← ecollar, ← eε, ← ebox]
  obtain ⟨p₀, hp, thr, scal⟩ := scalars hb hd
  have count : 0 < C.count := valid.2.2.2.2.2.2.2.2.2.2
  have hη : 0 < C.η := valid.2.2.1
  have hη' : C.η < 1 / 100 := by
    have h1 := valid.2.1
    have h2 := valid.2.2.2.1
    linarith only [h1, h2, valid.1]
  set g : ℝ := 16 * (1 + p₀) * C.count with hg
  have gpos : 0 < g := by positivity
  set c : ℝ := min (min (1 / 12) (d / 12)) ((b - 1) / (g + 1)) with hc
  have cpos : 0 < c := by
    have : 0 < b - 1 := sub_pos.mpr hb
    positivity
  have c₁ : c ≤ 1 / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have c₂ : c ≤ d / 12 := (min_le_left _ _).trans (min_le_right _ _)
  have c₃ : c * (g + 1) ≤ b - 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨C, c, d, B, p₀, eC, valid, eL.trans four, ten.trans_eq ecollar.symm, ebox.trans_le small',
    eε.trans_le small, le₀, ⟨cpos, c₁, hp, by linarith only [c₂], hB⟩, ?_⟩
  have sc : Scales c d B p₀ := ⟨cpos, c₁, hp, by linarith only [c₂], hB⟩
  filter_upwards [scal c cpos (by linarith only [c₁]),
    patch C valid eL ecollar eε ebox (eδ.trans_le hδ') c cpos, prune (R := 10) hb hη hη',
    remainder_small hb cpos C valid] with s hs hpatch hprune htail A eb es ha hr
  obtain ⟨second, ideal, low⟩ := hs A eb es ha
  obtain ⟨loss, nn, split, regular⟩ := hpatch A eb es ha hr
  have thr' : 6 * A.b + 2 * c ≤ d * p₀ / 2 := by
    rw [eb]
    linarith only [thr, c₁]
  have well : Exceptional.gain C c p₀ + c / 6 ≤ A.b - 1 := by
    have : 16 * c * (1 + p₀) * C.count = c * g := by rw [hg]; ring
    rw [eb, Exceptional.gain]
    linarith only [this, c₃, cpos]
  have center : |(1:ℝ) - 1| ≤ C.box / A.s := by
    rw [sub_self, abs_zero]
    exact div_nonneg valid.2.2.2.2.2.2.2.2.1.le (by linarith only [ha.2.1])
  have least : A.best ≤ A.HF 1 := (min_le_left _ _).trans (hr.2.2.2.1 1 center)
  refine ⟨Reduction.monotonePressure ha, (Reduction.amplitude ha).1,
    (sub_le_sub least le_rfl).trans ideal, loss, nn, split, fun X => ?_⟩
  obtain ⟨Y, Z, pr, energy⟩ := hprune A eb es ha X
  obtain ⟨K, rfl, rfl, hv, col, vol⟩ := cut X Y Z pr
  have tail := htail A eb es ha X K hv
  have more : A.P * B₁ * K.boundary C ≤ A.P * B * K.boundary C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le₁ (Reduction.monotonePressure ha))
      (Patch.Matched.boundary_nonneg K C)
  exact ⟨K, ⟨hv, energy c cpos.le (by linarith only [c₁]), vol,
    by linarith only [regular X K hv col, more], Edge.charge hv A,
    fun hp => Exceptional.lowPressure hv sc ha (low hp).1 (low hp).2 well second tail hp,
    Exceptional.largePressure ha sc second thr' hv tail⟩, col⟩

/-- The estimates in Theorem 6.1 from the published facts, with a box and a tolerance as small
as prescribed. -/
theorem small_estimates (score : ScoreFacts) (contact : ContactFacts) {b box₀ ε₀ : ℝ}
    (hb : 1 < b) (hbox₀ : 0 < box₀) (hε₀ : 0 < ε₀) :
    ∃ (C : Charts) (c d B p₀ : ℝ), C.valid ∧ C.box ≤ box₀ ∧ C.ε ≤ ε₀ ∧ Scales c d B p₀ ∧
      ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
        A.relaxed C.box → Estimates C c d B p₀ A := by
  obtain ⟨_, est⟩ := cut_estimates score contact hb hbox₀ hε₀
  obtain ⟨C, c, d, B, p₀, -, valid, -, -, box, tol, -, sc, est⟩ := est 0
  refine ⟨C, c, d, B, p₀, valid, box, tol, sc, est.mono fun s hs A eb es ha hr => ?_⟩
  obtain ⟨pressure, tail, saving, loss, nonneg, pair, cut⟩ := hs A eb es ha hr
  exact ⟨pressure, tail, saving, loss, nonneg, pair, fun X => (cut X).imp fun _ h => h.1⟩

/-- The deficient sites are exceptional. -/
theorem deficient_le {K : Cut} {C : Charts} {X : Periodic} (h : K.valid C X) :
    (K.deficient.card : ℝ) ≤ K.bad := by
  unfold Cut.bad
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  unfold Cut.deficient at hx
  unfold Cut.exceptional
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, fun hG => ?_⟩
  have full := (h.2.2.2.2.2.2.2.2.2.2.1 x hG).1
  omega

/-- Theorem 6.1 from the published facts. -/
theorem theorem_6_1 (score : ScoreFacts) (contact : ContactFacts) {b : ℝ} (hb : 1 < b) :
    periodicBound b := by
  obtain ⟨ε, hε, B₂, -, shares⟩ := Patch.shares_le
  obtain ⟨D, est⟩ := cut_estimates score contact hb one_pos hε
  refine ⟨D, fun K₀ _ => ?_⟩
  obtain ⟨C, c, d, B, p₀, eC, valid, four, ten, -, tol, le, sc, est⟩ := est (K₀ + B₂)
  refine ⟨C.η, C.count, c, ?_⟩
  rw [← eC]
  refine ⟨valid, sc.cpos, est.mono fun s hs A eb es ha hr X => ?_⟩
  obtain ⟨pressure, tail, saving, loss, -, pair, cut⟩ := hs A eb es ha hr
  obtain ⟨K, h, collared⟩ := cut X
  refine ⟨K, h.geometry, collared, ?_, Assembly.bound_of_pieces sc h pressure tail saving pair⟩
  have h₁ := shares C X K ⟨valid, h.geometry, collared, four, ten⟩ tol
  have h₂ := mul_le_mul_of_nonneg_right le (Patch.Matched.boundary_nonneg K C)
  have h₃ : c * K.deficient.card ≤ d * K.bad :=
    mul_le_mul (by linarith only [sc.reserve, sc.cpos]) (deficient_le h.geometry)
      (Nat.cast_nonneg _) (by linarith only [sc.reserve, sc.cpos])
  have h₄ := h.localized
  unfold Cut.localized
  linarith only [h₁, h₂, h₃, h₄]

end Crystal.Defect
