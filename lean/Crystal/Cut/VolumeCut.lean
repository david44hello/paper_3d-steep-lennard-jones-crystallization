-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.VolumeBuild
import Mathlib

/-!
# The localized volume bound

Among finitely many layers around the deficient sites one has little growth of the mass. The cut
along this layer satisfies Proposition 5.1. All constants except the scale are chosen before the
number of layers, and the scale after it.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology Hales
open scoped Classical

namespace Sums
open Tiling Volume

/-- The final comparison of the terms for one layer. -/
theorem settle {v κ η Ω V E bd m m' τ M c₀ F q B d e : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 8) (hv : 0 ≤ v) (hv' : v ≤ 1) (hE : 0 ≤ E) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hF : 0 ≤ F) (hq : 0 ≤ q) (hm : 0 ≤ m) (hM : 0 ≤ M) (hc₀ : 0 < c₀) (hbd : 0 ≤ bd)
    (vol : v * (κ * E) + m - F * (m' - m) + κ * ((1 + η) ^ 3 * V) ≤ κ * ((1 + η) ^ 3 * Ω))
    (growth : m' - m ≤ e * m) (few : κ * E ≤ M * τ) (start : c₀ * τ ≤ m)
    (bdry : κ * (2 * bd) ≤ q * (m' - m) + 12 * η * (M * τ))
    (s₁ : (7 + 12 * B) * η * (M / c₀) ≤ 1 / 4) (s₂ : 2 * d * (M / c₀) ≤ 1 / 4)
    (s₃ : (B * q + F) * e ≤ 1 / 4) : V + v * E + d * E + B * bd ≤ Ω := by
  have hτ : M * τ ≤ M / c₀ * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [start]) hM
  set K := M / c₀
  have hsq : η ^ 2 ≤ η := by nlinarith only [hη, hη']
  have hcu : η ^ 3 ≤ η := by nlinarith only [hη, hη', hsq, sq_nonneg η]
  have cube : (1 + η) ^ 3 ≤ 1 + 7 * η := by linarith only [hsq, hcu, show
    (1 + η) ^ 3 = 1 + 3 * η + 3 * η ^ 2 + η ^ 3 by ring]
  have cube' : (1 + η) ^ 3 ≤ 2 := by linarith only [cube, hη']
  have x0 : 0 ≤ κ * E := by positivity
  have y0 : 0 ≤ κ * (2 * bd) := by positivity
  have xK : κ * E ≤ K * m := few.trans hτ
  have a₁ : (1 + η) ^ 3 * (v * (κ * E)) ≤ v * (κ * E) + 7 * η * (K * m) := by
    have h1 := mul_le_mul_of_nonneg_right cube (mul_nonneg hv x0)
    have h2 := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left x0 hv').trans xK) (by positivity : 0 ≤ 7 * η)
    linarith only [h1, h2]
  have a₂ : (1 + η) ^ 3 * (d * (κ * E)) ≤ 2 * d * (K * m) := by
    have h1 := mul_le_mul_of_nonneg_right cube' (mul_nonneg hd x0)
    have h2 := mul_le_mul_of_nonneg_left xK (by positivity : 0 ≤ 2 * d)
    linarith only [h1, h2]
  have a₃ : (1 + η) ^ 3 * (B * (κ * (2 * bd))) ≤ 2 * (B * (q * (e * m) + 12 * η * (K * m))) := by
    have h1 := mul_le_mul_of_nonneg_right cube' (mul_nonneg hB y0)
    have h2 := mul_le_mul_of_nonneg_left (bdry.trans (add_le_add
      (mul_le_mul_of_nonneg_left growth hq)
      (mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ 12 * η)))) hB
    linarith only [h1, h2]
  have a₄ := mul_le_mul_of_nonneg_left growth hF
  have b₁ := mul_le_mul_of_nonneg_right s₁ hm
  have b₂ := mul_le_mul_of_nonneg_right s₂ hm
  have b₃ := mul_le_mul_of_nonneg_right s₃ hm
  have pos : 0 < κ * (1 + η) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  linarith only [vol, a₁, a₂, a₃, a₄, b₁, b₂, b₃, hm]

/-- The cut along one layer with small growth. -/
theorem layer_cut (score : ScoreFacts) {C : Charts} (valid : C.valid) {X Y Z U : Periodic}
    (pr : Pruned X Y Z C.η 10) (ht : 0 < 1 + C.η) (sep : Separated (Dilate.cell ht Z).sites)
    (sub : (Dilate.cell ht Z).sites ⊆ U.sites) (per : L U ≤ L (Dilate.cell ht Z))
    (sat : Saturated (double U.sites)) {L₁ ρ F c c₀ r T B d e : ℝ} (hL₁ : 0 < L₁) (hρ : 0 ≤ ρ)
    (hF : 0 ≤ F) (hc : 0 < c) (hc₀ : 0 < c₀) (hr : L₁ ≤ r) (hT : ρ + 3 ≤ T)
    (hT' : 2 * C.L + 4 ≤ T) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (deg : ∀ x ∈ (Dilate.cell ht Z).sites,
      {y | y ∈ (Dilate.cell ht Z).sites ∧ y ≠ x ∧ dist x y ≤ 1 + C.δ}.ncard ≤ 12)
    (good : ∀ x ∈ (Dilate.cell ht Z).sites,
      x ∉ around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) L₁ →
        Good (Dilate.cell ht Z).sites U.sites ρ F c (C.collar + 1) (C.ε / 2) x)
    (small : C.η * (C.collar + 1) ≤ C.ε / 2) (far : (2 * (r + 2 * T) + 1) ^ 3 ≤ C.count)
    (start : c₀ * defects (Dilate.cell ht Z) U C.δ ≤ mass (Dilate.cell ht Z) U C.δ r)
    (growth : mass (Dilate.cell ht Z) U C.δ (r + 2 * T) - mass (Dilate.cell ht Z) U C.δ r ≤
      e * mass (Dilate.cell ht Z) U C.δ r)
    (s₁ : (7 + 12 * B) * C.η * (C.count / c₀) ≤ 1 / 4) (s₂ : 2 * d * (C.count / c₀) ≤ 1 / 4)
    (s₃ : (B * (1 / c) + F * (2 * ρ + 1) ^ 3) * e ≤ 1 / 4) :
    ∃ K : Cut, K.Y = Y ∧ K.Z = Z ∧ K.valid C X ∧
      (∀ x ∈ K.G, ∀ y ∈ K.Z.sites, dist x y ≤ C.L + 2 → (K.nbr y).card = 12) ∧
      K.regularVolume + vCell * K.bad + d * K.bad + B * K.boundary C ≤ K.Y.cellVolume := by
  have nn : ∀ x ∈ U.sites, 0 ≤ weight U.sites x := fun x hx =>
    weight_nonneg score.bound score.star sat hx
  have hη := valid.2.2.1
  have hη' : C.η ≤ 1 / 8 := by linarith only [valid.2.1, valid.2.2.2.1]
  have T0 : 0 ≤ T := by linarith only [hT, hρ]
  have r0 : 0 ≤ r := hL₁.le.trans hr
  have iP : InvSet U (Dilate.cell ht Z).sites := (sites_inv _).mono per
  have iD : InvSet U (deficient (Dilate.cell ht Z).sites C.δ) := deficient_inv.mono per
  have sD : deficient (Dilate.cell ht Z).sites C.δ ⊆ U.sites := fun x hx => sub hx.1
  have τ0 : 0 ≤ tot U (deficient (Dilate.cell ht Z).sites C.δ) fun _ => 1 :=
    tot_nonneg fun _ _ => zero_le_one
  have occ {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ r + 2 * T) :
      tot U (around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) q)
        (fun _ => 1) ≤ C.count * tot U (deficient (Dilate.cell ht Z).sites C.δ) fun _ => 1 := by
    refine (around_count (of_double sat) iP iD sub sD hq).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ far) τ0)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hq']) 3
  set I := around (Dilate.cell ht Z).sites (deficient (Dilate.cell ht Z).sites C.δ) (r + T)
    with eI
  have hI : InvSet (Dilate.cell ht Z) I := around_inv (sites_inv _) deficient_inv _
  have κpos : 0 < U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) :=
    div_pos (cell_pos U) (mul_pos (pow_pos ht 3) (cell_pos Z))
  have few := occ (q := r + T) (by linarith only [r0, T0]) (by linarith only [T0])
  have cb := count_bad (Y := Y) ht sub per hI fun x hx => hx.1
  have cd := count_deficient (Y := Y) (I := I) ht sep sub per
  have cv := count_volume (Y := Y) ht sub per hI
  have cs := count_boundary (Y := Y) ht sep sub per sat valid hc hr hT' eI deg good
  have vol := layer_volume sub per sat nn score.balance hρ hF good hr hT
  rw [← eI] at few
  have count : (cutOf C Y Z I).bad ≤ C.count * (cutOf C Y Z I).deficient.card := by
    refine le_of_mul_le_mul_left ?_ κpos
    rw [← cb, mul_left_comm, ← cd]
    exact few
  have valid' := valid_cut ht sep valid pr (by linarith only [r0, T0])
    (by linarith only [hr, T0]) eI deg (fun x hx h => (good x hx h).chart) small count
  have full : ∀ x ∈ (cutOf C Y Z I).G, ∀ y ∈ Z.sites, dist x y ≤ C.L + 2 →
      ((cutOf C Y Z I).nbr y).card = 12 := by
    intro x hx y hy near
    have hY := (dilate_mem ht Z).mpr hy
    rw [nbr_card ht sep]
    refine le_antisymm (deg _ hY) ?_
    by_contra lt
    refine hx.2 ⟨(dilate_mem ht Z).mpr hx.1, _, ⟨hY, not_le.mp lt⟩, ?_⟩
    rw [dist_smul₀, Real.norm_of_nonneg ht.le]
    have h := mul_le_mul (by linarith only [hη'] : 1 + C.η ≤ 2) near dist_nonneg zero_le_two
    linarith only [h, hT', r0]
  refine ⟨cutOf C Y Z I, rfl, rfl, valid', full, ?_⟩
  have whole : (cutOf C Y Z I).Y.cellVolume = Z.cellVolume := by
    change Y.cellVolume = Z.cellVolume
    rw [Periodic.cellVolume, Periodic.cellVolume, pr.frame]
  have cell : U.cellVolume = U.cellVolume / ((1 + C.η) ^ 3 * Z.cellVolume) *
      ((1 + C.η) ^ 3 * Z.cellVolume) :=
    (div_mul_cancel₀ _ (mul_pos (pow_pos ht 3) (cell_pos Z)).ne').symm
  rw [← eI, cb, cv] at vol
  rw [cb] at few
  rw [whole]
  have hb : 0 ≤ (cutOf C Y Z I).boundary C := by
    unfold Cut.boundary
    refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) zero_le_two
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have base : c₀ * tot U (deficient (Dilate.cell ht Z).sites C.δ) (fun _ => 1) ≤
      mass (Dilate.cell ht Z) U C.δ r := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₀.le) start
    exact le_add_of_nonneg_right (tot_nonneg fun _ _ => zero_le_one)
  refine settle (v := vCell) (F := F * (2 * ρ + 1) ^ 3) (q := 1 / c)
    (m := mass (Dilate.cell ht Z) U C.δ r) (m' := mass (Dilate.cell ht Z) U C.δ (r + 2 * T))
    κpos hη.le hη' (by unfold vCell; positivity) ideal_bounds.2 (Cut.bad_nonneg _) hB hd
    (by positivity) (by positivity) (mass_nonneg sub nn r) valid.2.2.2.2.2.2.2.2.2.2.le hc₀ hb
    ?_ growth few base ?_ s₁ s₂ s₃
  · rw [← cell]
    unfold vCell
    linarith only [vol]
  · refine cs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (occ (by linarith only [r0, T0]) le_rfl) (by positivity)))

/-- One of finitely many layers has small growth. -/
theorem exists_layer (score : ScoreFacts) {P U : Periodic} (sub : P.sites ⊆ U.sites)
    (per : L U ≤ L P) (sat : Saturated (double U.sites)) {δ W c₀ L₁ T e : ℝ} {N : ℕ} (hδ : δ ≤ 1)
    (hW : 0 ≤ W) (top : ∀ x ∈ U.sites, weight U.sites x ≤ W) (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 252)
    (gap : ∀ x ∈ U.sites, {j | j ∈ U.sites ∧ j ≠ x ∧ dist j x ≤ 1 + δ}.ncard < 12 →
      c₀ ≤ weight U.sites x) (hL₁ : 0 < L₁) (hT : 0 ≤ T) (he : 0 < e) (hN : 0 < N)
    (enough : (W * (2 * L₁ + 4 * T + 1) ^ 3 + W + 1) / c₀ * ((N:ℝ) + 1) ^ 3 < (1 + e) ^ N) :
    ∃ r : ℝ, L₁ ≤ r ∧ r + 2 * T ≤ L₁ + 2 * N * T ∧ c₀ * defects P U δ ≤ mass P U δ r ∧
      mass P U δ (r + 2 * T) - mass P U δ r ≤ e * mass P U δ r := by
  have nn : ∀ x ∈ U.sites, 0 ≤ weight U.sites x := fun x hx =>
    weight_nonneg score.bound score.star sat hx
  have nonneg : 0 ≤ defects P U δ :=
    add_nonneg (tot_nonneg fun _ _ => zero_le_one) (tot_nonneg fun _ _ => zero_le_one)
  have start (n : ℕ) : c₀ * defects P U δ ≤ mass P U δ (L₁ + 2 * n * T) :=
    mass_start sub per sat nn hc₀ hc₀' (by positivity) gap hδ
  have finish : mass P U δ (L₁ + 2 * N * T) ≤
      (W * (2 * L₁ + 4 * T + 1) ^ 3 + W + 1) / c₀ * ((N:ℝ) + 1) ^ 3 * (c₀ * defects P U δ) := by
    refine (mass_finish sub per sat hW (by positivity) top).trans ?_
    have e₁ : (W * (2 * L₁ + 4 * T + 1) ^ 3 + W + 1) / c₀ * ((N:ℝ) + 1) ^ 3 *
        (c₀ * defects P U δ) =
        (W * (2 * L₁ + 4 * T + 1) ^ 3 + W + 1) * ((N:ℝ) + 1) ^ 3 * defects P U δ := by
      field_simp
    rw [e₁]
    refine mul_le_mul_of_nonneg_right ?_ nonneg
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have one : 1 ≤ ((N:ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith only [N0])
    have base : 2 * (L₁ + 2 * N * T) + 1 ≤ (2 * L₁ + 4 * T + 1) * ((N:ℝ) + 1) := by
      have := mul_nonneg N0 hL₁.le
      linarith only [this, N0, hT]
    have h1 := pow_le_pow_left₀ (by positivity) base 3
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hW
    have h3 := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ W + 1)
    linarith only [h2, h3]
  obtain ⟨n, lt, small⟩ := Adaptive.select he hN enough (fun n => mass P U δ (L₁ + 2 * n * T))
    (mul_nonneg hc₀.le nonneg) (start 0) finish
  have next : L₁ + 2 * ((n + 1 : ℕ) : ℝ) * T = L₁ + 2 * n * T + 2 * T := by
    push_cast
    ring
  rw [next] at small
  refine ⟨L₁ + 2 * n * T, le_add_of_nonneg_right (by positivity), ?_, start n, small⟩
  rw [← next]
  have : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast lt
  have := mul_le_mul_of_nonneg_right this hT
  linarith only [this]

end Sums

open Sums in
/-- Proposition 5.1 with a collar: all sites near a regular site have twelve neighbours, also the
exceptional ones. The contact tolerance does not depend on the coefficient `B`. -/
theorem volume_cut_collared (score : ScoreFacts) (contact : ContactFacts) {L collar ε box δ₁ : ℝ}
    (hL : 4 ≤ L) (hcollar : L + 5 ≤ collar) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hbox : 0 < box) (hbox' : box < 1) (hδ : 0 < δ₁) :
    ∃ δ : ℝ, δ ≤ δ₁ ∧ ∀ B : ℝ, 0 < B → ∃ C : Charts, C.valid ∧
      C.δ = δ ∧ C.L = L ∧ C.collar = collar ∧ C.ε = ε ∧ C.box = box ∧
      ∃ d > 0, ∀ X Y Z : Periodic, Pruned X Y Z C.η 10 → ∃ K : Cut, K.Y = Y ∧ K.Z = Z ∧
        K.valid C X ∧
        (∀ x ∈ K.G, ∀ y ∈ K.Z.sites, dist x y ≤ C.L + 2 → (K.nbr y).card = 12) ∧
        K.regularVolume + vCell * K.bad + d * K.bad + B * K.boundary C ≤ K.Y.cellVolume := by
  have hcol : 0 < collar + 1 := by linarith only [hL, hcollar]
  obtain ⟨L₁, δ₂, ρ, F, c, hL₁, hδ₂, hρ, hF, hc, good⟩ :=
    good_sites score contact hcol (half_pos hε)
  obtain ⟨δ₃, hδ₃, deg⟩ := degree contact.kissing
  obtain ⟨δ, δpos, d₁, d₂, d₃, d₄⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ 1 / 200 :=
    ⟨min (min δ₁ δ₂) (min δ₃ (1 / 200)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, d₁, fun B hB => ?_⟩
  obtain ⟨c₁, hc₁, gap⟩ := weight_gap score.bound score.equality score.continuity score.star δpos
  obtain ⟨W, top⟩ := Volume.bounded
  obtain ⟨c₀, hc₀, g₁, g₂⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧ c₀ ≤ 1 / 252 :=
    ⟨min c₁ (1 / 252), by positivity, min_le_left _ _, min_le_right _ _⟩
  set T : ℝ := ρ + 2 * L + 10 with hT
  have T0 : 0 ≤ T := by linarith only [hT, hρ, hL]
  set q : ℝ := B * (1 / c) + F * (2 * ρ + 1) ^ 3 with hq
  have q0 : 0 ≤ q := by positivity
  obtain ⟨e, he, s₃⟩ : ∃ e : ℝ, 0 < e ∧ q * e ≤ 1 / 4 := by
    refine ⟨1 / (4 * (q + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [q0]
  obtain ⟨N, hN, enough⟩ := Adaptive.horizon
    (H := (|W| * (2 * L₁ + 4 * T + 1) ^ 3 + |W| + 1) / c₀) he
  set M : ℝ := (2 * (L₁ + 2 * N * T) + 1) ^ 3 with hM
  have M0 : 0 < M := by positivity
  obtain ⟨d, hd, s₂⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d * (M / c₀) ≤ 1 / 4 := by
    refine ⟨c₀ / (8 * M), by positivity, le_of_eq ?_⟩
    field_simp
    norm_num
  obtain ⟨η, hη, n₁, n₂, s₁⟩ : ∃ η : ℝ, 0 < η ∧ η < δ / 4 ∧ η * (collar + 1) ≤ ε / 2 ∧
      (7 + 12 * B) * η * (M / c₀) ≤ 1 / 4 := by
    have p : 0 < (7 + 12 * B) * (M / c₀) := by positivity
    refine ⟨min (δ / 8) (min (ε / 2 / (collar + 1)) (1 / 4 / ((7 + 12 * B) * (M / c₀)))),
      by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith only [δpos])
    · exact (le_div_iff₀ hcol).mp ((min_le_right _ _).trans (min_le_left _ _))
    · have := (le_div_iff₀ p).mp ((min_le_right (δ / 8) _).trans (min_le_right
        (ε / 2 / (collar + 1)) (1 / 4 / ((7 + 12 * B) * (M / c₀)))))
      linarith only [this]
  have valid : (⟨δ, η, L, collar, ε, box, M⟩ : Charts).valid :=
    ⟨δpos, by change δ < 1 / 100; linarith only [d₄], hη, n₁, hL, hcollar, hε, hε', hbox, hbox', M0⟩
  refine ⟨⟨δ, η, L, collar, ε, box, M⟩, valid, rfl, rfl, rfl, rfl, rfl, d, hd,
    fun X Y Z pr => ?_⟩
  have ht : 0 < 1 + η := by linarith only [hη]
  have sep : Separated (Dilate.cell ht Z).sites := by
    rw [Dilate.sites]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne
    have h := pr.separated x hx y hy fun h => ne (by rw [h])
    change 1 / (1 + η) ≤ dist x y at h
    change 1 ≤ dist ((1 + η) • x) ((1 + η) • y)
    rw [div_le_iff₀ ht] at h
    rw [dist_smul₀, Real.norm_of_nonneg ht.le]
    linarith only [h]
  obtain ⟨U, sub, sat, per⟩ := saturate (Dilate.cell ht Z) sep
  have per' := Copies.normalized per
  obtain ⟨r, r₁, r₂, start, growth⟩ := exists_layer (P := Dilate.cell ht Z) score sub per' sat
    (δ := δ) (by linarith only [d₄]) (abs_nonneg W)
    (fun x hx => ((top _ sat x hx).1).trans (le_abs_self W)) hc₀ g₂
    (fun x hx few => g₁.trans (gap _ sat x hx few)) hL₁ T0 he hN enough
  refine layer_cut score valid pr ht sep sub per' sat hL₁ hρ hF hc hc₀ r₁
    (by linarith only [hT, hL]) (by change 2 * L + 4 ≤ T; linarith only [hT, hρ]) hB.le hd.le
    (fun x hx => deg δ δpos d₃ _ sep x hx)
    (fun x hx far => good δ δpos d₂ _ _ sub sat x hx far) n₂ ?_ start growth s₁ s₂ s₃
  exact pow_le_pow_left₀ (by linarith only [r₁, hL₁, T0]) (by linarith only [r₂]) 3

/-- Proposition 5.1. The geometric constants are given in advance, and the coefficient `B`
of the boundary term is arbitrary. -/
theorem volume_cut (score : ScoreFacts) (contact : ContactFacts) {L collar ε box δ₁ B : ℝ}
    (hL : 4 ≤ L) (hcollar : L + 5 ≤ collar) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hbox : 0 < box) (hbox' : box < 1) (hδ : 0 < δ₁) (hB : 0 < B) :
    ∃ C : Charts, C.valid ∧ C.L = L ∧ C.collar = collar ∧ C.ε = ε ∧ C.box = box ∧ C.δ ≤ δ₁ ∧
      ∃ d > 0, ∀ X Y Z : Periodic, Pruned X Y Z C.η 10 → ∃ K : Cut, K.Y = Y ∧ K.Z = Z ∧
        K.valid C X ∧
        K.regularVolume + vCell * K.bad + d * K.bad + B * K.boundary C ≤ K.Y.cellVolume := by
  obtain ⟨δ, hδ', cut⟩ := volume_cut_collared score contact hL hcollar hε hε' hbox hbox' hδ
  obtain ⟨C, valid, eδ, eL, ecollar, eε, ebox, d, hd, cut⟩ := cut B hB
  refine ⟨C, valid, eL, ecollar, eε, ebox, eδ.trans_le hδ', d, hd, fun X Y Z pr => ?_⟩
  obtain ⟨K, eY, eZ, valid', -, bound⟩ := cut X Y Z pr
  exact ⟨K, eY, eZ, valid', bound⟩

end Crystal.Defect
