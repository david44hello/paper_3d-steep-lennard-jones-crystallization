-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Hales.Weights
import Mathlib.Tactic

/-!
# The uniform gap after (5.2)

Compactness of the space of stars, continuity of the score and the equality case give a
positive lower bound for the weight of a vertex with fewer than twelve near neighbours.
-/

@[expose] public section
noncomputable section
namespace Crystal.Hales
open Filter Topology
open scoped Classical

/-- A uniform bound for the number of points of a packing in a ball. -/
theorem occupancy (r : ℝ) : ∃ N : ℕ, ∀ s : Finset Point, (∀ x ∈ s, ‖x‖ ≤ r) →
    (∀ x ∈ s, ∀ y ∈ s, dist x y < 2 → x = y) → s.card ≤ N := by
  obtain ⟨c, -, fin, cover⟩ :=
    (isCompact_closedBall (0 : Point) r).finite_cover_balls one_pos
  refine ⟨fin.toFinset.card, fun s hs sep => ?_⟩
  have near : ∀ x ∈ s, ∃ y ∈ fin.toFinset, dist x y < 1 := by
    intro x hx
    have := cover (mem_closedBall_zero_iff.mpr (hs x hx))
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨y, hy, d⟩ := this
    exact ⟨y, fin.mem_toFinset.mpr hy, d⟩
  choose! g hg using near
  apply Finset.card_le_card_of_injOn g (fun x hx => (hg x hx).1)
  intro x hx y hy hxy
  apply sep x hx y hy
  have h1 := (hg x hx).2
  have h2 := (hg y hy).2
  rw [← show g x = g y from hxy] at h2
  have := dist_triangle_right x y (g x)
  linarith only [h1, h2, this]

instance {n : ℕ} : Finite (Index (Fin n)) := by
  apply Finite.of_injective (fun t : Index (Fin n) =>
    (t.vertex, t.short, t.quarter, t.system, t.anchor, t.long, t.sharp, t.small))
  rintro ⟨⟩ ⟨⟩ h
  simpa only [Prod.mk.injEq, Index.mk.injEq] using h

theorem fcc_norm {w : Point} (hw : w ∈ fccKissing) : ‖w‖ = 2 := hw.2
theorem hcp_norm {w : Point} (hw : w ∈ hcpKissing) : ‖w‖ = 2 := hw.2

/-- At a star of maximal score the twelve near vertices are at distance two. -/
theorem nearVertices_norm (eq : ScoreEquality) {n : ℕ} {t : Index (Fin n)} {a : Fin n}
    {f : Fin n → Point} (hf : f ∈ closure (stars t a)) (h : t.score f a = 8 * pt) :
    (nearVertices f).ncard = 12 ∧ ∀ w ∈ nearVertices f, ‖w‖ = 2 := by
  obtain ⟨card, g, hg⟩ := eq n t a f hf h
  refine ⟨card, fun w hw => ?_⟩
  rw [← g.norm_map w]
  rcases hg with hg | hg
  · exact fcc_norm (hg ▸ Set.mem_image_of_mem g hw)
  · exact hcp_norm (hg ▸ Set.mem_image_of_mem g hw)

/-- Twelve labels near the center in the limit give twelve near vertices of the packing. -/
theorem twelve_near {Λ : Set Point} {v : Point} {n : ℕ} {f F : Fin n → Point}
    {t : Index (Fin n)} {a : Fin n} (rep : Represents Λ v f t a) {δ : ℝ}
    (card : (nearVertices F).ncard = 12) (norm : ∀ w ∈ nearVertices F, ‖w‖ = 2)
    (close : ∀ i, dist (f i) (F i) < min 1 (2 * δ)) :
    12 ≤ {j | j ∈ Λ ∧ j ≠ v ∧ dist j v ≤ 2 * (1 + δ)}.ncard := by
  obtain ⟨sat, hv, e, inj, range, ha, hfe, -⟩ := rep
  have pick : ∀ w ∈ nearVertices F, ∃ i, F i = w := fun w hw => hw.2.2
  haveI : Nonempty (Fin n) := ⟨a⟩
  choose! g hg using pick
  have fin : {j | j ∈ Λ ∧ j ≠ v ∧ dist j v ≤ 2 * (1 + δ)}.Finite :=
    (sat.1.finite v (2 * (1 + δ))).subset fun j hj => ⟨hj.1, hj.2.2⟩
  rw [← card]
  refine Set.ncard_le_ncard_of_injOn (fun w => e (g w)) ?_ ?_ fin
  · intro w hw
    have mem : e (g w) ∈ Set.range e := ⟨_, rfl⟩
    rw [range] at mem
    have c := lt_min_iff.mp (close (g w))
    have val : ‖f (g w)‖ = dist (e (g w)) v := by rw [hfe, dist_eq_norm]
    have two : ‖F (g w)‖ = 2 := by rw [hg w hw, norm w hw]
    have tri := norm_sub_norm_le (f (g w)) (F (g w))
    have tri' := norm_sub_norm_le (F (g w)) (f (g w))
    rw [norm_sub_rev] at tri'
    rw [dist_eq_norm] at c
    refine ⟨mem.1, ?_, ?_⟩
    · intro h
      rw [h, dist_self] at val
      linarith only [val, two, tri', c.1]
    · linarith only [val, two, tri, c.2]
  · intro x hx y hy hxy
    rw [← hg x hx, ← hg y hy, inj hxy]

theorem star_card {Λ : Set Point} {v : Point} {n : ℕ} {f : Fin n → Point}
    {t : Index (Fin n)} {a : Fin n} (rep : Represents Λ v f t a) {N : ℕ}
    (hN : ∀ s : Finset Point, (∀ x ∈ s, ‖x‖ ≤ d₀) →
      (∀ x ∈ s, ∀ y ∈ s, dist x y < 2 → x = y) → s.card ≤ N) : n ≤ N := by
  obtain ⟨sat, hv, e, inj, range, ha, hfe, -⟩ := rep
  have mem (i : Fin n) : e i ∈ Λ ∧ dist (e i) v ≤ d₀ := by
    have : e i ∈ Set.range e := ⟨i, rfl⟩
    rwa [range] at this
  have finj : Function.Injective f := by
    intro i j h
    rw [hfe, hfe, sub_left_inj] at h
    exact inj h
  have := hN (Finset.univ.image f) ?_ ?_
  · rwa [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin] at this
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    rw [hfe, ← dist_eq_norm]
    exact (mem i).2
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i j h
    rw [hfe, hfe, dist_sub_right] at h
    rw [hfe, hfe, sat.1 _ (mem i).1 _ (mem j).1 h]

/-- The gap for the score. -/
theorem score_gap (eq : ScoreEquality) (cont : ScoreContinuous) (bound : ScoreBound)
    (loc : ScoreLocal) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ Λ : Set Point, Saturated Λ → ∀ v ∈ Λ,
      {j | j ∈ Λ ∧ j ≠ v ∧ dist j v ≤ 2 * (1 + δ)}.ncard < 12 →
        c ≤ 8 * pt - packingScore Λ v := by
  by_contra! bad
  have small (k : ℕ) : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
  choose Λ sat v hv few low using fun k : ℕ => bad _ (small k)
  choose n f t a rep using fun k => exists_star (sat k) (hv k)
  obtain ⟨N, hN⟩ := occupancy d₀
  have hn (k : ℕ) : n k < N + 1 := Nat.lt_succ_of_le (star_card (rep k) hN)
  let code : ℕ → (Σ m : Fin (N + 1), Index (Fin m) × Fin m) :=
    fun k => ⟨⟨n k, hn k⟩, t k, a k⟩
  obtain ⟨⟨⟨m, hm⟩, t₀, a₀⟩, inf⟩ := Finite.exists_infinite_fiber code
  have often : ∃ᶠ k in atTop, code k = ⟨⟨m, hm⟩, t₀, a₀⟩ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp inf)
  obtain ⟨φ, mono, hφ⟩ := extraction_of_frequently_atTop often
  have star (k : ℕ) : ∃ F : Fin m → Point, Represents (Λ (φ k)) (v (φ k)) F t₀ a₀ := by
    have h := hφ k
    have r := rep (φ k)
    simp only [code, Sigma.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    generalize f (φ k) = F at r
    generalize t (φ k) = t' at r h₂
    generalize a (φ k) = a' at r h₂
    generalize n (φ k) = n' at *
    subst h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h₂)
    exact ⟨F, r⟩
  choose F hF using star
  have bounded (k : ℕ) : F k ∈ Metric.closedBall (0 : Fin m → Point) d₀ := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by unfold d₀; positivity)]
    intro i
    obtain ⟨-, -, e, -, range, -, hfe, -⟩ := hF k
    have : e i ∈ Set.range e := ⟨i, rfl⟩
    rw [range] at this
    rw [hfe, ← dist_eq_norm]
    exact this.2
  obtain ⟨G, -, ψ, mono', lim⟩ :=
    (isCompact_closedBall (0 : Fin m → Point) d₀).tendsto_subseq bounded
  have mem (k : ℕ) : F k ∈ stars t₀ a₀ := ⟨_, _, hF k⟩
  have clos : G ∈ closure (stars t₀ a₀) :=
    mem_closure_of_tendsto lim (Eventually.of_forall fun k => mem _)
  have scores : Tendsto (fun k => t₀.score (F (ψ k)) a₀) atTop (𝓝 (t₀.score G a₀)) := by
    have := (cont m t₀ a₀) G clos
    exact this.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨lim, Eventually.of_forall fun k => subset_closure (mem _)⟩)
  have value (k : ℕ) : 8 * pt - 1 / (((φ (ψ k) : ℕ) : ℝ) + 1) ≤ t₀.score (F (ψ k)) a₀ := by
    rw [loc _ _ m _ t₀ a₀ (hF (ψ k))]
    linarith only [low (φ (ψ k))]
  have zero : Tendsto (fun k => 8 * pt - 1 / (((φ (ψ k) : ℕ) : ℝ) + 1)) atTop
      (𝓝 (8 * pt - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (mono.comp mono').tendsto_atTop)
  rw [sub_zero] at zero
  have top : t₀.score G a₀ = 8 * pt :=
    le_antisymm (bound m t₀ a₀ G clos) (le_of_tendsto_of_tendsto' zero scores value)
  obtain ⟨card, norm⟩ := nearVertices_norm eq clos top
  have pos : (0:ℝ) < min 1 (2 * δ) := lt_min one_pos (by linarith only [hδ])
  obtain ⟨k, hk⟩ := ((tendsto_iff_dist_tendsto_zero.mp lim).eventually_lt_const pos).exists
  have close (i : Fin m) : dist (F (ψ k) i) (G i) < min 1 (2 * δ) :=
    (dist_le_pi_dist _ _ i).trans_lt hk
  exact absurd (twelve_near (hF (ψ k)) card norm close) (not_le.mpr (few _))

/-- The uniform gap after (5.2), in the units of the paper. -/
theorem weight_gap (bound : ScoreBound) (eq : ScoreEquality) (cont : ScoreContinuous)
    (loc : ScoreLocal) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ Λ : Set Point, Saturated (double Λ) → ∀ i ∈ Λ,
      {j | j ∈ Λ ∧ j ≠ i ∧ dist j i ≤ 1 + δ}.ncard < 12 → c ≤ weight Λ i := by
  obtain ⟨c, hc, gap⟩ := score_gap eq cont bound loc hδ
  refine ⟨c / (32 * δoct), div_pos hc (mul_pos (by norm_num) δoct_pos), ?_⟩
  intro Λ sat i hi few
  rw [weight_eq]
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) δoct_pos).le
  apply gap _ sat _ ⟨i, hi, rfl⟩
  have inj : Function.Injective (fun x : Point => (2:ℝ) • x) :=
    smul_right_injective Point two_ne_zero
  have eq : {j | j ∈ double Λ ∧ j ≠ (2:ℝ) • i ∧ dist j ((2:ℝ) • i) ≤ 2 * (1 + δ)} =
      (fun x : Point => (2:ℝ) • x) '' {j | j ∈ Λ ∧ j ≠ i ∧ dist j i ≤ 1 + δ} := by
    ext j
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ne, d⟩
      refine ⟨x, ⟨hx, fun h => ne (by rw [h]), ?_⟩, rfl⟩
      rw [dist_smul₀, Real.norm_ofNat] at d
      linarith only [d]
    · rintro ⟨x, ⟨hx, ne, d⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, fun h => ne (inj h), ?_⟩
      rw [dist_smul₀, Real.norm_ofNat]
      linarith only [d]
  rw [eq, Set.ncard_image_of_injective _ inj]
  exact few

end Crystal.Hales
