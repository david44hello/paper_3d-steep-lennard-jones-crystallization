-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.OneStep

/-! One labelling of a whole graph ball of a point set, built from charts at the single points. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {τ CS E : ℝ} {X : Set E3} {g₀ g g' : E3 ≃ᵢ E3} {n n' m : ℕ}
  {j k i₀ : Ix} {φ₀ ψ ψ' Ψ : Ix → E3}

/-- `Ψ` labels the graph ball of radius `m + 1` around the centre of the chart `φ₀` at `i₀`, and
`g₀` places the crystal so that the displacement of a label grows at most quadratically with its
graph distance from `i₀`. -/
structure Labelled (q : Cr) (z : ℝ × ℝ) (X : Set E3) (τ E CS : ℝ) (i₀ : Ix) (m : ℕ)
    (φ₀ Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3) : Prop where
  base : g₀ (pt q z i₀) = φ₀ i₀
  first : ∀ k ∈ star q i₀, Ψ k = φ₀ k
  lab : IsLab q z X τ E i₀ m Ψ
  inj : InjOn Ψ (B q i₀ (m + 1))
  image : ∀ n ≤ m + 1, Ψ '' (B q i₀ n) = XB X (φ₀ i₀) n
  contact : ∀ j ∈ B q i₀ m, ∀ k ∈ B q i₀ (m + 1),
    (dsq3 q j k = 3 ↔ Ψ j ≠ Ψ k ∧ dist (Ψ j) (Ψ k) < 11 / 10)
  strain : ∀ j ∈ B q i₀ m, ∀ k ∈ B q i₀ (m + 1), dsq3 q j k = 3 →
    |dist (Ψ j) (Ψ k) - dist (pt q z j) (pt q z k)| ≤ E
  close : ∀ n ≤ m + 1, ∀ j ∈ B q i₀ n, dist (Ψ j) (g₀ (pt q z j)) ≤ 72 * CS * n ^ 2 * E

/-- Every label of a star is in the domain of a chart at its centre. -/
theorem star_twelve (hk : k ∈ star q j) : dsq3 q j k ≤ 12 := (mem_star.mp hk).trans (by norm_num)

/-- The first chart can be continued to every label of the graph ball, and the centre moves by at
most `1.02` in each step. -/
theorem exists_inv (hc : Ctx q z τ CS) (hE : 0 ≤ E) (h0 : Inv q z X τ E CS g₀ 0 i₀ φ₀ g₀)
    (hR : ∀ y ∈ X, dist y (φ₀ i₀) ≤ 1.02 * (m + 1) → GoodAt q z X τ E y) (hn : n ≤ m + 1)
    (hj : j ∈ B q i₀ n) :
    ∃ ψ g, Inv q z X τ E CS g₀ n j ψ g ∧ dist (ψ j) (φ₀ i₀) ≤ 1.02 * n := by
  induction n generalizing j with
  | zero => rw [mem_B_zero.mp hj]; exact ⟨φ₀, g₀, h0, by simp⟩
  | succ n ih =>
    obtain ⟨j₀, hj₀, hj⟩ := mem_B_succ.mp hj
    obtain ⟨ψ, g, h, hd⟩ := ih (by omega) hj₀
    have h1 := h.chart.dist_star hc.adm hc.t1 hj
    have h2 := dist_triangle (ψ j) (ψ j₀) (φ₀ i₀)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le_succ hn
    obtain ⟨ψ', g', h', he⟩ := one_step hc hE h hj
      (hR _ (h.chart.mem j (star_twelve hj)) (by linarith))
    refine ⟨ψ', g', h', ?_⟩
    rw [he j (self_mem_star q j)]
    push_cast
    linarith

/-- The labels of a star are displaced by at most `1/50` as long as the number of steps is small. -/
theorem Inv.dist_small (hc : Ctx q z τ CS) (hE : 0 ≤ E) (hH : 72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50)
    (h : Inv q z X τ E CS g₀ n j ψ g) (hn : n ≤ m + 1) (hk : k ∈ star q j) :
    dist (ψ k) (g₀ (pt q z k)) ≤ 1 / 50 := by
  have hC : 0 ≤ CS := by linarith [hc.c1]
  have hnm : (n : ℝ) + 1 ≤ m + 2 := by
    have : (n : ℝ) ≤ m + 1 := by exact_mod_cast hn
    linarith
  refine (h.dist_star hc.adm hC hE hk).trans (le_trans ?_ hH)
  gcongr

/-- Two continuations of the first chart to the same label agree on its star. -/
theorem Inv.unique (hc : Ctx q z τ CS) (hE : 0 ≤ E) (hH : 72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50)
    (h : Inv q z X τ E CS g₀ n j ψ g) (h' : Inv q z X τ E CS g₀ n' j ψ' g') (hn : n ≤ m + 1)
    (hn' : n' ≤ m + 1) (hk : k ∈ star q j) : ψ k = ψ' k := by
  have h1 := h.dist_small hc hE hH hn hk
  have h2 := h'.dist_small hc hE hH hn' hk
  have h3 := h.chart.dist_star hc.adm hc.t1 hk
  have h4 := dist_triangle_right (ψ k) (ψ' k) (g₀ (pt q z k))
  have h5 := dist_triangle_left (ψ' k) (ψ j) (ψ k)
  obtain ⟨l, hl, hle⟩ := h.chart.onto (ψ' k) (h'.chart.mem k (star_twelve hk)) (by linarith)
  rw [← hle]
  by_contra hne
  have := h.chart.separated hc.adm hc.t1 (star_twelve hk) (star_twelve hl)
    fun e => hne (by rw [e])
  rw [hle] at this
  linarith

/-- The value of a continuation at its centre depends only on the label. -/
theorem exists_label (hc : Ctx q z τ CS) (hE : 0 ≤ E) (hH : 72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50) :
    ∃ Ψ : Ix → E3, ∀ j n ψ g, n ≤ m + 1 → Inv q z X τ E CS g₀ n j ψ g → ψ j = Ψ j := by
  have hex : ∀ j, ∃ y : E3, ∀ n ψ g, n ≤ m + 1 → Inv q z X τ E CS g₀ n j ψ g → ψ j = y := by
    intro j
    by_cases h : ∃ n ψ g, n ≤ m + 1 ∧ Inv q z X τ E CS g₀ n j ψ g
    · obtain ⟨n, ψ, g, hn, h⟩ := h
      exact ⟨ψ j, fun n' ψ' g' hn' h' => h'.unique hc hE hH h hn' hn (self_mem_star q j)⟩
    · exact ⟨0, fun n ψ g hn h' => absurd ⟨n, ψ, g, hn, h'⟩ h⟩
  choose Ψ hΨ using hex
  exact ⟨Ψ, hΨ⟩

/-- A labelling that agrees with charts on stars maps graph balls onto graph balls. -/
theorem IsLab.image (hz : Adz q (1 / 1000) z) (ht : τ ≤ 1 / 200) (h : IsLab q z X τ E i₀ m Ψ)
    (hn : n ≤ m + 1) : Ψ '' (B q i₀ n) = XB X (Ψ i₀) n := by
  induction n with
  | zero => simp [B, XB]
  | succ n ih =>
    have hnm : n ≤ m := by omega
    ext y
    simp only [XB, ← ih (by omega), mem_ofPred_eq, exists_mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, hk⟩ := mem_B_succ.mp (Finset.mem_coe.mp hk)
      obtain ⟨ψ, hψ, he⟩ := h j (B_mono q i₀ hnm hj)
      rw [← he k hk]
      refine ⟨hψ.mem k (star_twelve hk), j, hj, ?_⟩
      rw [← he j (self_mem_star q j)]
      linarith [hψ.dist_star hz ht hk]
    · rintro ⟨hy, j, hj, hd⟩
      obtain ⟨ψ, hψ, he⟩ := h j (B_mono q i₀ hnm hj)
      rw [← he j (self_mem_star q j)] at hd
      obtain ⟨k, hk, rfl⟩ := hψ.onto y hy hd
      exact ⟨k, Finset.mem_coe.mpr (mem_B_succ.mpr ⟨j, hj, hk⟩), (he k hk).symm⟩

/-- An injective labelling that agrees with charts on stars recognizes contacts. -/
theorem IsLab.contact (hz : Adz q (1 / 1000) z) (ht : τ ≤ 1 / 200) (h : IsLab q z X τ E i₀ m Ψ)
    (hi : InjOn Ψ (B q i₀ (m + 1))) (hj : j ∈ B q i₀ m) (hk : k ∈ B q i₀ (m + 1)) :
    dsq3 q j k = 3 ↔ Ψ j ≠ Ψ k ∧ dist (Ψ j) (Ψ k) < 11 / 10 := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  constructor
  · intro hjk
    have hks : k ∈ star q j := mem_star.mpr hjk.le
    rw [← he k hks, ← he j (self_mem_star q j)]
    have h1 := hψ.dist_star hz ht hks
    have h2 := hψ.separated hz ht (l := k) (k := j) (by simp) (star_twelve hks) (by
      rintro rfl
      simp at hjk)
    refine ⟨fun e => ?_, by rw [dist_comm]; linarith⟩
    rw [e, dist_self] at h2
    norm_num at h2
  · rintro ⟨hne, hd⟩
    obtain ⟨j', hj', hkj'⟩ := mem_B_succ.mp hk
    obtain ⟨ψ', hψ', he'⟩ := h j' hj'
    have hX : Ψ k ∈ X := by rw [← he' k hkj']; exact hψ'.mem k (star_twelve hkj')
    rw [dist_comm, ← he j (self_mem_star q j)] at hd
    obtain ⟨l, hl, hle⟩ := hψ.onto _ hX hd
    rw [he l hl] at hle
    obtain rfl := hi (Finset.mem_coe.mpr (mem_B_succ.mpr ⟨j, hj, hl⟩)) (Finset.mem_coe.mpr hk) hle
    exact (mem_star_iff.mp hl).resolve_left fun e => hne (by rw [e])

/-- On a contact of the labelled ball the length is wrong by at most `E`. -/
theorem IsLab.strain (h : IsLab q z X τ E i₀ m Ψ) (hj : j ∈ B q i₀ m) (hjk : dsq3 q j k = 3) :
    |dist (Ψ j) (Ψ k) - dist (pt q z j) (pt q z k)| ≤ E := by
  obtain ⟨ψ, hψ, he⟩ := h j hj
  have hks : k ∈ star q j := mem_star.mpr hjk.le
  rw [← he k hks, ← he j (self_mem_star q j)]
  exact hψ.strain j k (by simp) (star_twelve hks) hjk

/-- If every point of `X` in a large ball around the centre of a chart is itself the centre of a
chart, then one map labels the graph ball of radius `m + 1`: it is injective, respects contacts in
both directions, and is close to a rigid copy of the crystal. -/
theorem labelling (hc : Ctx q z τ CS) (hE : 0 ≤ E) (hH : 72 * CS * (m + 2) ^ 2 * E ≤ 1 / 50)
    (h0 : IsChart q z X τ E i₀ φ₀)
    (hR : ∀ y ∈ X, dist y (φ₀ i₀) ≤ 1.02 * (m + 1) → GoodAt q z X τ E y) :
    ∃ (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3), Labelled q z X τ E CS i₀ m φ₀ Ψ g₀ := by
  have hC : 0 ≤ CS := by linarith [hc.c1]
  obtain ⟨g₀, hg₀⟩ := inv_start hc hE h0
  obtain ⟨Ψ, hΨ⟩ := exists_label (X := X) (g₀ := g₀) hc hE hH
  have agree : ∀ {n j ψ g}, n ≤ m → Inv q z X τ E CS g₀ n j ψ g →
      dist (ψ j) (φ₀ i₀) ≤ 1.02 * n → ∀ k ∈ star q j, ψ k = Ψ k := by
    intro n j ψ g hn h hd k hk
    have h1 := h.chart.dist_star hc.adm hc.t1 hk
    have h2 := dist_triangle (ψ k) (ψ j) (φ₀ i₀)
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
    obtain ⟨ψ', g', h', he⟩ := one_step hc hE h hk
      (hR _ (h.chart.mem k (star_twelve hk)) (by linarith))
    rw [← he k (self_mem_star q k)]
    exact hΨ k (n + 1) ψ' g' (by omega) h'
  have first : ∀ k ∈ star q i₀, Ψ k = φ₀ k := fun k hk =>
    (agree m.zero_le hg₀ (by simp) k hk).symm
  have lab : IsLab q z X τ E i₀ m Ψ := fun j hj => by
    obtain ⟨ψ, g, h, hd⟩ := exists_inv hc hE hg₀ hR (by omega : m ≤ m + 1) hj
    exact ⟨ψ, h.chart, agree le_rfl h hd⟩
  have close : ∀ n ≤ m + 1, ∀ j ∈ B q i₀ n,
      dist (Ψ j) (g₀ (pt q z j)) ≤ 72 * CS * n ^ 2 * E := fun n hn j hj => by
    obtain ⟨ψ, g, h, -⟩ := exists_inv hc hE hg₀ hR hn hj
    rw [← hΨ j n ψ g hn h]
    exact h.dist_center hC hE
  have inj : InjOn Ψ (B q i₀ (m + 1)) := by
    have small : ∀ j ∈ B q i₀ (m + 1), dist (Ψ j) (g₀ (pt q z j)) ≤ 1 / 50 := fun j hj => by
      refine (close _ le_rfl j hj).trans (le_trans ?_ hH)
      push_cast
      gcongr
      norm_num
    intro j hj k hk hjk
    by_contra hne
    have h1 := small j hj
    have h2 := small k hk
    have h3 := dist_lower hc.adm hne
    rw [← g₀.dist_eq] at h3
    rw [← hjk] at h2
    linarith [dist_triangle_left (g₀ (pt q z j)) (g₀ (pt q z k)) (Ψ j)]
  exact ⟨Ψ, g₀, hg₀.ctr, first, lab, inj,
    fun n hn => by rw [← first i₀ (self_mem_star q i₀)]; exact lab.image hc.adm hc.t1 hn,
    fun j hj k hk => lab.contact hc.adm hc.t1 inj hj hk,
    fun j hj k _ => lab.strain hj, close⟩

end Crystal.Paths
