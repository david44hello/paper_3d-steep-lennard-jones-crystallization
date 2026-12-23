-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.ExactFitTypes

/-!
# Charts with small strain

If all sites near `y` are regular and of one type, and their contact lengths are within `E` of the
lengths in the relaxed crystal of this type, then `y` is the centre of a chart with strain `E`.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set
open Crystal.Branch (Ix Cr hcpH pt off)
open Crystal.Regular (bar q3 dq IsWord Ct isH)
open Crystal.Paths (dsq3)

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model} {x y : Point}

/-- If all sites near `y` are regular, of one type, and have nearly the contact lengths of the
relaxed crystal of this type, then `y` is the centre of a chart with small strain. -/
theorem goodAt_strain (hc : C.valid) (h : K.valid C U) (hy : y ∈ K.Z.sites) {τ E : ℝ}
    (hε : C.ε ≤ τ/2)
    (all : ∀ w ∈ K.Z.sites, dist w y ≤ 2.1 → w ∈ K.G ∧ K.cubic w = K.cubic y ∧
      ∀ v ∈ K.nbr w, |dist w v - Patches.target K A w v| ≤ E)
    (h1 : 0 ≤ (lengths A (K.cubic y)).1) (h2 : 0 ≤ (lengths A (K.cubic y)).2)
    (hz : (lengths A (K.cubic y)).1^2 ≤ 3*(lengths A (K.cubic y)).2^2)
    (near : ∀ k, dsq3 (kind (K.cubic y)) 0 k ≤ 12 →
      dist (pt (kind (K.cubic y)) (1,1) k)
        (pt (kind (K.cubic y)) (lengths A (K.cubic y)) k) ≤ τ/2) :
    Paths.GoodAt (kind (K.cubic y)) (lengths A (K.cubic y)) K.Z.sites τ E y := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  have hyG := (all y hy (by rw [dist_self]; norm_num)).1
  have chart := fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw).2
  have same : ∀ w ∈ K.nbr y, w ∈ K.G ∧ K.cubic w = K.cubic y := fun w hw => by
    obtain ⟨-, e1, e2⟩ := (h.2.2.2.2.2.2.2.2.1 y hy w).mp hw
    have hd : dist w y ≤ 2.1 := by
      rw [dist_comm]
      have h4 := hc.2.1
      have h5 := hc.2.2.1
      by_contra hn
      push Not at hn
      nlinarith
    have := all w ((h.2.2.2.2.2.2.2.2.1 y hy w).mp hw).1 hd
    exact ⟨this.1, this.2.1⟩
  obtain ⟨a, φ, c, ha⟩ := pure_word hc h hyG same
  generalize hq : K.cubic y = cubic at *
  have a0 : a ((0 : Ix).2.2) = off (kind cubic) ((0 : Ix).2.2) := ha 0 (by norm_num)
  have ea : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → a k.2.2 = off (kind cubic) k.2.2 := fun hk =>
    ha _ (layer_le_two hk)
  have dom : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → (q3 a 0 k : ℝ) ≤ 3*2^2 := fun {k} hk => by
    rw [q3_eq_dsq3 a0 (ea hk)]
    have : (dsq3 (kind cubic) 0 k : ℝ) ≤ 12 := by exact_mod_cast hk
    linarith
  have dom' : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → (q3 a 0 k : ℝ) ≤ 3*C.collar^2 := fun hk =>
    Regular.dom_mono (by norm_num) (by linarith) (dom hk)
  refine ⟨φ, ⟨fun k hk => c.mem k (dom' hk), ?_, ?_, ?_⟩, c.base⟩
  · obtain ⟨g, hg⟩ := c.near
    refine ⟨g.symm, fun k hk => ?_⟩
    rw [← g.dist_eq, g.apply_symm_apply]
    have e1 := hg k (dom' hk)
    rw [bar_eq_pt _ (ea hk)] at e1
    linarith [near k hk, dist_triangle (g (φ k)) (pt (kind cubic) (1,1) k)
      (pt (kind cubic) (lengths A cubic) k)]
  · intro w hw hd
    rw [c.base] at hd
    by_cases e : w = y
    · exact ⟨0, Paths.self_mem_star _ _, by rw [c.base, e]⟩
    · have hb := c.contacts_bijOn (by linarith) (by linarith) (i := 0)
        (by rw [Regular.q3_self]; push_cast; positivity)
      rw [c.base] at hb
      obtain ⟨k, hk, rfl⟩ := hb.surjOn (show Ct K.Z.sites y w from
        ⟨hy, hw, Ne.symm e, by rw [dist_comm]; linarith⟩)
      refine ⟨k, Paths.mem_star.mpr ?_, rfl⟩
      have hk' : q3 a 0 k = 3 := hk
      have hl : |k.2.2| ≤ 1 := by
        rcases Regular.table c.word (show q3 a 0 k < 9 by omega) with t | t | t | t
        · omega
        · simpa using t.2
        · omega
        · omega
      rw [← q3_eq_dsq3 a0 (ha _ (hl.trans (by norm_num)))]
      exact hk'.le
  · intro k l hk hl hkl
    have hct : q3 a k l = 3 := by rw [q3_eq_dsq3 (ea hk) (ea hl)]; exact hkl
    have hC := (c.contact_iff (by linarith) (dom' hk) (dom' hl)).mpr hct
    have hdk := c.dist_base_le (by linarith) (by linarith) (by norm_num) (by linarith) (dom hk)
    obtain ⟨kG, kt, kl⟩ := all (φ k) (c.mem k (dom' hk)) (by linarith)
    have hC' : ∀ v, v ∈ K.nbr (φ k) ↔ Ct K.Z.sites (φ k) v := by
      obtain ⟨σ, f, V, ρ, s0, adj, -, fx, φx, VS, full, inj, cod, onto, disp⟩ := chart _ kG
      obtain ⟨ψ, c'⟩ := chart_of_word hc (c.mem k (dom' hk)) fx φx VS full inj cod onto disp
        (word_letters adj) (by simp [s0]) (LinearIsometryEquiv.refl ℝ Point)
        (bar_letters σ)
      exact nbr_iff hc h kG c' (by linarith) (by linarith)
    refine le_of_eq_of_le ?_ (kl (φ l) ((hC' _).mpr hC))
    rw [pt_contact h1 h2 hz hkl, Patches.target, kt]
    cases cubic
    · have hH : isH K.Z.sites (φ k) := by
        by_contra hn
        have := (cubic_iff hc (c.mem k (dom' hk)) (chart _ kG)).mpr hn
        rw [kt] at this
        exact absurd this (by decide)
      have hbas : K.basal (φ k) (φ l) ↔ l.2.2 = k.2.2 := by
        rw [← antipode_iff c (by linarith) small
          (Regular.dom_mono (by norm_num) (by linarith) (dom hk)) hH hct]
        simp only [Cut.basal, hC']
      by_cases e : l.2.2 = k.2.2
      · simp [lengths, hbas, e]
      · simp [lengths, hbas, e]
    · simp [lengths]

end Crystal.Main
