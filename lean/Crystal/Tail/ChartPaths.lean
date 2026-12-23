-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Regular.PathsAndCollars
public import Crystal.Cells.GreedyCharts

/-! Greedy paths through the regular sites: without exceptional sites in a ball around a site, all
sites of the ball are regular and have the same type. -/

@[expose] public section
noncomputable section
open Real Metric Set
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open scoped InnerProductSpace

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {x y p : E3} {r ε ρ : ℝ}
  {a : ℤ → ℤ} {φ : Ix → E3}

/-- The letters of a word modulo `3`. -/
def letter (a : ℤ → ℤ) (j : ℤ) : ZMod 3 := (a j : ZMod 3)

theorem letter_ne (ha : IsWord a) (j : ℤ) : letter a j ≠ letter a (j+1) := fun h =>
  ha j ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 h)

/-- The sites of the unit stacking in the integer coordinates of close-packed layers. -/
theorem bar_one_eq_pos (a : ℤ → ℤ) (i : Ix) :
    bar a (1,1) i = Geo.pos (3*i.1 + a i.2.2, 3*i.2.1 + a i.2.2, i.2.2) := by
  have h : hcpH (1,1) = √(2/3) := by unfold hcpH; norm_num
  ext l
  fin_cases l
  · simp [bar, Geo.pos]; ring
  · simp [bar, Geo.pos]; ring
  · simp [bar, Geo.pos, h]; ring

theorem bar_mem (a : ℤ → ℤ) (i : Ix) : bar a (1,1) i ∈ Geo.Bar (letter a) := by
  rw [bar_one_eq_pos]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> simp [letter] <;>
    exact Or.inl (by decide)

theorem exists_bar {v : E3} (hv : v ∈ Geo.Bar (letter a)) : ∃ i, bar a (1,1) i = v := by
  obtain ⟨P, ⟨h1, h2⟩, rfl⟩ := hv
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 h1.symm
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 h2.symm
  refine ⟨(m, n, P.2.2), ?_⟩
  rw [bar_one_eq_pos]
  congr 1
  ext
  · push_cast at hm; simp; linarith
  · push_cast at hn; simp; linarith
  · rfl

/-- From the base site of a chart some contact makes progress towards any target at distance at
least `1.1`. -/
theorem chart_progress (h : Chart Z y r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/100)
    (hp : 1.1 ≤ dist y p) : ∃ y', Ct Z y y' ∧ dist y' p ≤ dist y p - 0.1 := by
  obtain ⟨g, hg⟩ := h.near
  have h0 : (q3 a 0 0 : ℝ) ≤ 3*r^2 := Chart.zero_mem hr
  obtain ⟨v, hv, hv1, hvn⟩ := Cells.exists_contact_toward (letter_ne h.word) (bar_mem a 0)
    (g p - g y)
  obtain ⟨k, rfl⟩ := exists_bar hv
  have hk : q3 a 0 k = 3 := by
    have h1 := bar_dist_sq_one a k 0
    rw [hv1, q3_comm] at h1
    have h2 : (q3 a 0 k : ℝ) = 3 := by linarith
    exact_mod_cast h2
  have hkr : (q3 a 0 k : ℝ) ≤ 3*r^2 := by rw [hk]; push_cast; nlinarith
  have n0 := hg 0 h0
  have n1 := hg k hkr
  rw [h.base, dist_eq_norm] at n0
  rw [dist_eq_norm] at n1
  have hw : ‖(g (φ k) - g y) - (bar a (1,1) k - bar a (1,1) 0)‖ ≤ 2/100 := by
    rw [show (g (φ k) - g y) - (bar a (1,1) k - bar a (1,1) 0)
      = (g (φ k) - bar a (1,1) k) - (g y - bar a (1,1) 0) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 := Cells.projection_of_close hvn hw
  have h2 : dist (g (φ k)) (g y) ≤ 1.02 := by
    rw [dist_eq_norm] at hv1 ⊢
    have h3 := norm_sub_norm_le (g (φ k) - g y) (bar a (1,1) k - bar a (1,1) 0)
    linarith
  have h3 := Geo.greedy_step (x := g y) (x' := g (φ k)) (y := g p) (by rwa [g.dist_eq]) h2
    (by rwa [dist_eq_norm])
  rw [g.dist_eq, g.dist_eq] at h3
  refine ⟨φ k, ?_, h3⟩
  have h4 := (h.contact_iff (by linarith) h0 hkr).2 hk
  rwa [h.base] at h4

/-- Without exceptional sites within distance `ρ` of a site, all sites within distance `ρ` are
regular and have the type of this site. -/
theorem pure_region (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hε : ε ≤ 1/100) (hx : x ∈ Z)
    (hB : ∀ w ∈ Bad Z G, ρ < dist x w) (hy : y ∈ Z) (hyx : dist y x ≤ ρ) :
    y ∈ G ∧ (isH Z y ↔ isH Z x) := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans hyx
  have hbad : ∀ y ∈ Z, dist y x ≤ ρ → y ∉ Bad Z G := fun y _ hd hb => by
    have := hB y hb
    rw [dist_comm] at this
    linarith
  have hreg : ∀ y ∈ Z, dist y x ≤ ρ → y ∈ G := fun y hy hd => mem_G_of_not_bad hy (hbad y hy hd)
  refine ⟨hreg y hy hyx, ?_⟩
  have hxG : x ∈ G := hreg x hx (by simpa)
  obtain ⟨n, hn⟩ := exists_nat_ge (10*dist y x)
  induction n generalizing y with
  | zero =>
    have h0 : dist y x = 0 := le_antisymm (by simp at hn; linarith) dist_nonneg
    rw [dist_eq_zero.1 h0]
  | succ n ih =>
    rcases eq_or_ne y x with rfl | hne
    · rfl
    have hyG := hreg y hy hyx
    rcases lt_or_ge (dist y x) 1.1 with hlt | hge
    · exact same_type_of_not_bad hyG hxG ⟨hy, hx, hne, hlt⟩ (hbad y hy hyx)
    · obtain ⟨a, φ, hc⟩ := h.cha y hyG
      obtain ⟨y', hct, hd⟩ := chart_progress hc hr hε hge
      have hd' : dist y' x ≤ ρ := by linarith
      have h1 := ih hct.2.1 hd' (by push_cast at hn; linarith)
      exact (same_type_of_not_bad hyG (hreg y' hct.2.1 hd') hct (hbad y hy hyx)).trans h1

end Crystal.Tail
