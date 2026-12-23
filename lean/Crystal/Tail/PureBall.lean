-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.ChartPaths
public import Crystal.Paths.LabelGeometry
public import Crystal.Regular.IdealSum
public import Crystal.Regular.SiteTail

/-! Charts into the relaxed crystal of the type of a site, away from the exceptional sites. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 IsChart GoodAt)

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {x y y' : E3} {r ε τ E L₀ zF : ℝ}
  {zH z : ℝ × ℝ} {q : Cr} {i k l : Ix}

/-- The bond lengths of the relaxed crystal of a given type. -/
def zOf (zF : ℝ) (zH : ℝ × ℝ) : Cr → ℝ × ℝ | .F => (zF, zF) | .H => zH

/-- The integer form of the pure crystal is that of its stacking word. -/
theorem dsq3_eq_q3 (q : Cr) (i k : Ix) : dsq3 q i k = q3 (off q) i k := by
  unfold dsq3 q3 p3; ring

theorem layer_le_two (h : dsq3 q 0 k ≤ 12) : |k.2.2| ≤ 2 := by
  have h1 := Paths.planar_nonneg q 0 k
  simp only [Prod.snd_zero, sub_zero] at h1
  rw [abs_le]
  constructor <;> nlinarith

/-- The length of a contact in a pure crystal: `z.1` inside a layer and `z.2` between layers. -/
theorem dist_contact_eq (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) (h : z.1^2 ≤ 3*z.2^2)
    (hkl : dsq3 q k l = 3) :
    dist (pt q z k) (pt q z l) = if l.2.2 = k.2.2 then z.1 else z.2 := by
  have h3 := Paths.dist_sq_pt_of_le (q := q) h k l
  have h4 := Paths.planar_nonneg q k l
  rw [hkl] at h3 h4
  have h5 : -1 ≤ l.2.2 - k.2.2 ∧ l.2.2 - k.2.2 ≤ 1 := by constructor <;> nlinarith
  refine (sq_eq_sq₀ dist_nonneg (by split_ifs <;> assumption)).1 ?_
  rw [h3]
  split_ifs with h6
  · rw [h6]; push_cast; ring
  · have h7 : (l.2.2 - k.2.2)^2 = 1 := by
      rcases (by omega : l.2.2 - k.2.2 = 1 ∨ l.2.2 - k.2.2 = -1) with e | e <;> rw [e] <;> norm_num
    have h8 : ((l.2.2 : ℝ) - k.2.2)^2 = 1 := by exact_mod_cast h7
    rw [h8]; push_cast; ring

/-- The layer distance depends on the bond lengths in a Lipschitz way. -/
theorem hcpH_near {δ : ℝ} (c1 : |z.1 - 1| ≤ δ) (c2 : |z.2 - 1| ≤ δ) (hδ : δ ≤ 1/1000) :
    |hcpH z - hcpH (1,1)| ≤ 2*δ := by
  have s1 : |z.1^2 - 1| ≤ 2.001*δ := by
    have e : z.1^2 - 1 = (z.1 - 1)*(z.1 - 1 + 2) := by ring
    have h1 : |z.1 - 1 + 2| ≤ 2.001 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_two]; linarith
    rw [e, abs_mul, mul_comm]
    exact mul_le_mul h1 c1 (abs_nonneg _) (by norm_num)
  have s2 : |z.2^2 - 1| ≤ 2.001*δ := by
    have e : z.2^2 - 1 = (z.2 - 1)*(z.2 - 1 + 2) := by ring
    have h1 : |z.2 - 1 + 2| ≤ 2.001 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_two]; linarith
    rw [e, abs_mul, mul_comm]
    exact mul_le_mul h1 c2 (abs_nonneg _) (by norm_num)
  rw [abs_le] at s1 s2
  have hh1 : hcpH (1,1)^2 = 2/3 := by
    unfold hcpH; rw [sq_sqrt (by norm_num)]; norm_num
  have hh : hcpH z^2 = z.2^2 - z.1^2/3 := by
    unfold hcpH; rw [sq_sqrt (by linarith)]
  have p1 : 0 ≤ hcpH (1,1) := sqrt_nonneg _
  have p2 : 0 ≤ hcpH z := sqrt_nonneg _
  have q1 : 0.8 ≤ hcpH (1,1) := by nlinarith only [p1, hh1]
  have q2 : 0.8 ≤ hcpH z := by nlinarith only [p2, hh, s1, s2, hδ]
  have h4 : (hcpH z - hcpH (1,1))*(hcpH z + hcpH (1,1)) = (z.2^2 - 1) - (z.1^2 - 1)/3 := by
    linear_combination hh - hh1
  have h5 : |(z.2^2 - 1) - (z.1^2 - 1)/3| ≤ 3*δ := by rw [abs_le]; constructor <;> linarith
  rw [← h4, abs_mul, abs_of_nonneg (by linarith : 0 ≤ hcpH z + hcpH (1,1))] at h5
  nlinarith only [h5, q1, q2, abs_nonneg (hcpH z - hcpH (1,1))]

/-- Close to the origin the points of a pure crystal depend on the bond lengths in a Lipschitz
way. -/
theorem pt_near {δ : ℝ} (hz : ‖z - (1,1)‖ ≤ δ) (hδ : δ ≤ 1/1000) (hk : dsq3 q 0 k ≤ 12) :
    dist (pt q z k) (pt q (1,1) k) ≤ 9*δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hz
  have c1 : |z.1 - 1| ≤ δ := (norm_fst_le (z - (1,1))).trans hz
  have c2 : |z.2 - 1| ≤ δ := (norm_snd_le (z - (1,1))).trans hz
  have hd := hcpH_near c1 c2 hδ
  have hj := layer_le_two hk
  have hj2 : (k.2.2 : ℝ)^2 ≤ 4 := by
    have h1 : k.2.2^2 ≤ 4 := by rw [abs_le] at hj; nlinarith
    exact_mod_cast h1
  -- the planar part
  set u : ℝ := k.1 + k.2.1/2 + off q k.2.2/2 with hu
  set v : ℝ := √3/2*k.2.1 + √3/6*off q k.2.2 with hv
  have h3 : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
  have huv : u^2 + v^2 ≤ 4 := by
    have h1 : (dsq3 q 0 k : ℝ) ≤ 12 := by exact_mod_cast hk
    have h2 : off q 0 = 0 := by cases q <;> simp [off]
    have h4 : v^2 = 3*(k.2.1/2 + off q k.2.2/6)^2 := by
      have h5 : v = √3*(k.2.1/2 + off q k.2.2/6) := by rw [hv]; ring
      rw [h5, mul_pow, h3]
    have h6 : (dsq3 q 0 k : ℝ) = 3*(u^2 + v^2) + 2*(k.2.2 : ℝ)^2 := by
      rw [h4, hu]
      simp only [dsq3, Prod.fst_zero, Prod.snd_zero, sub_zero, h2]
      push_cast
      ring
    linarith [sq_nonneg (k.2.2 : ℝ)]
  have hd2 : (hcpH z - hcpH (1,1))^2 ≤ 4*δ^2 := by
    calc (hcpH z - hcpH (1,1))^2 = |hcpH z - hcpH (1,1)|^2 := (sq_abs _).symm
      _ ≤ (2*δ)^2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = 4*δ^2 := by ring
  have hz1 : (z.1 - 1)^2 ≤ δ^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [dist_sq_three]
  have e0 : pt q z k 0 - pt q (1,1) k 0 = (z.1 - 1)*u := by simp [pt, hu]; ring
  have e1 : pt q z k 1 - pt q (1,1) k 1 = (z.1 - 1)*v := by simp [pt, hv]; ring
  have e2 : pt q z k 2 - pt q (1,1) k 2 = k.2.2*(hcpH z - hcpH (1,1)) := by simp [pt]; ring
  rw [e0, e1, e2]
  have t1 : (z.1 - 1)^2*(u^2 + v^2) ≤ δ^2*4 :=
    mul_le_mul hz1 huv (by positivity) (by positivity)
  have t2 : (k.2.2 : ℝ)^2*(hcpH z - hcpH (1,1))^2 ≤ 4*(4*δ^2) :=
    mul_le_mul hj2 hd2 (by positivity) (by norm_num)
  nlinarith [sq_nonneg δ]

/-- The rotation by a half turn, or the identity, followed by a translation, is an isometry. -/
def turnIso (c : ℤ) (hc : c*c = 1) (t : E3) : E3 ≃ᵢ E3 where
  toFun v := turn c v + t
  invFun v := turn c (v - t)
  left_inv v := by
    have h : (c:ℝ)*c = 1 := by exact_mod_cast hc
    ext l
    fin_cases l <;> simp [turn, ← mul_assoc, h]
  right_inv v := by
    have h : (c:ℝ)*c = 1 := by exact_mod_cast hc
    ext l
    fin_cases l <;> simp [turn, ← mul_assoc, h]
  isometry_toFun := Isometry.of_dist_eq fun v w => by
    have h : (c:ℝ)*c = 1 := by exact_mod_cast hc
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_three, dist_sq_three]
    simp only [turn, PiLp.add_apply, add_sub_add_right_eq_sub]
    simp
    linear_combination ((v 0 - w 0)^2 + (v 1 - w 1)^2)*h

theorem turnIso_apply (c : ℤ) (hc : c*c = 1) (t v : E3) : turnIso c hc t v = turn c v + t := rfl

/-- The type of a site, as a crystal. -/
theorem crOf_eq_H : crOf Z x = .H ↔ isH Z x := by unfold crOf; split_ifs with h <;> simp [h]

/-- The reference length of a contact far from the exceptional sites. -/
theorem refLen_of_far (hB : ∀ w ∈ Bad Z G, L₀ < dist y w ∧ L₀ < dist y' w) :
    refLen Z G L₀ zF zH y y' =
      if isH Z y then (if isBasal Z y y' then zH.1 else zH.2) else zF := by
  unfold refLen
  rw [ite_eq_right]
  rintro ⟨w, hw, h | h⟩
  · linarith [(hB w hw).1]
  · linarith [(hB w hw).2]

/-- Without exceptional sites nearby, a regular site is the centre of a chart into the relaxed
crystal of its type. The strain of this chart is the largest deviation of a nearby contact from its
reference length. -/
theorem good_at (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hL : 0 ≤ L₀) (hx : x ∈ G)
    (hB : ∀ w ∈ Bad Z G, L₀+3 < dist x w)
    (hE : ∀ y y', Ct Z y y' → dist y x ≤ 2.1 → dist y' x ≤ 2.1 → |dd Z G L₀ zF zH y y'| ≤ E)
    (hε : ε ≤ 1/100) (hετ : ε ≤ τ/2) (hz : ‖zOf zF zH (crOf Z x) - (1,1)‖ ≤ τ/18)
    (hz' : ‖zOf zF zH (crOf Z x) - (1,1)‖ ≤ 1/1000) :
    GoodAt (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E x := by
  obtain ⟨a, φ, hc⟩ := h.cha x hx
  have hε' : ε ≤ 1/50 := by linarith
  obtain ⟨c, hc1, e, he0, hel, he⟩ := pure_patch hc hε' le_rfl (by linarith : (1:ℝ)+4 ≤ r)
    (fun w hw => by linarith [hB w hw]) (J := 1) (by norm_num)
  have hcc : c*c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  set q := crOf Z x with hq
  set z := zOf zF zH q with hzq
  set T := turnIso c hcc (bar a (1,1) 0) with hT
  have heT : ∀ i : Ix, |i.2.2| ≤ 2 → bar a (1,1) (e i) = T (pt q (1,1) i) := fun i hi => by
    rw [hT, turnIso_apply, ← he i (by exact_mod_cast hi) (1,1), sub_add_cancel]
  have hq3 : ∀ i k : Ix, |i.2.2| ≤ 2 → |k.2.2| ≤ 2 → q3 a (e i) (e k) = dsq3 q i k :=
    fun i k hi hk => by
      have h1 := bar_dist_sq_one a (e i) (e k)
      rw [heT i hi, heT k hk, T.dist_eq, Paths.dist_sq_one] at h1
      have h2 : (dsq3 q i k : ℝ) = q3 a (e i) (e k) := by linarith
      exact_mod_cast h2.symm
  have hdom : ∀ k, dsq3 q 0 k ≤ 12 → q3 a 0 (e k) ≤ 12 := fun k hk => by
    have h1 := hq3 0 k (by simp) (layer_le_two hk)
    rw [he0] at h1
    rwa [h1]
  have hdom2 : ∀ k, dsq3 q 0 k ≤ 12 → (q3 a 0 (e k) : ℝ) ≤ 3*2^2 := fun k hk => by
    have h1 : (q3 a 0 (e k) : ℝ) ≤ 12 := by exact_mod_cast hdom k hk
    linarith
  have hdomr : ∀ k, dsq3 q 0 k ≤ 12 → (q3 a 0 (e k) : ℝ) ≤ 3*r^2 := fun k hk =>
    (hdom2 k hk).trans (by nlinarith)
  have hbase : φ (e 0) = x := by rw [he0, hc.base]
  have hz0 : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1^2 ≤ 3*z.2^2 := by
    have c1 : |z.1 - 1| ≤ 1/1000 := (norm_fst_le (z - (1,1))).trans hz'
    have c2 : |z.2 - 1| ≤ 1/1000 := (norm_snd_le (z - (1,1))).trans hz'
    rw [abs_le] at c1 c2
    exact ⟨by linarith, by linarith, by nlinarith⟩
  refine ⟨fun i => φ (e i), ⟨fun k hk => hc.mem _ (hdomr k hk), ?_, ?_, ?_⟩, hbase⟩
  · obtain ⟨g, hg⟩ := hc.near
    refine ⟨T.trans g.symm, fun k hk => ?_⟩
    rw [IsometryEquiv.trans_apply, ← g.dist_eq, g.apply_symm_apply]
    have h1 := hg (e k) (hdomr k hk)
    rw [heT k (layer_le_two hk)] at h1
    have h2 := pt_near (le_refl ‖z - (1,1)‖) hz' hk
    have h3 := dist_triangle (g (φ (e k))) (T (pt q (1,1) k)) (T (pt q z k))
    rw [T.dist_eq, dist_comm (pt q (1,1) k)] at h3
    linarith
  · intro y hy hd
    rw [hbase] at hd
    rcases eq_or_ne y x with rfl | hne
    · exact ⟨0, Paths.mem_star.2 (by simp), hbase⟩
    have h1 : Ct Z x y := ⟨h.sub hx, hy, hne.symm, by rw [dist_comm]; norm_num at hd ⊢; exact hd⟩
    have h2 := (hc.contacts_bijOn hr hε' (i := 0) (by rw [q3_self]; push_cast; positivity)).surjOn
    rw [hc.base] at h2
    obtain ⟨i, hi, rfl⟩ := h2 h1
    change q3 a 0 i = 3 at hi
    have h3 : |i.2.2| ≤ 1 := by
      rcases table hc.word (hi.trans_lt (by norm_num)) with e1 | e1 | e1 | e1
      · omega
      · simpa using e1.2
      · omega
      · omega
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hel] at h3
    refine ⟨k, Paths.mem_star.2 ?_, rfl⟩
    have h4 := hq3 0 k (by simp) (h3.trans (by norm_num))
    rw [he0] at h4
    rw [← h4, hi]
  · intro k l hk hl hkl
    have hk' := layer_le_two hk
    have hl' := layer_le_two hl
    have h1 : q3 a (e k) (e l) = 3 := by rw [hq3 k l hk' hl', hkl]
    have hct : Ct Z (φ (e k)) (φ (e l)) := (hc.contact_iff hε' (hdomr k hk) (hdomr l hl)).2 h1
    have d1 : ∀ k, dsq3 q 0 k ≤ 12 → dist (φ (e k)) x ≤ 2.1 := fun k hk =>
      (hc.dist_base_le hr hε' (by norm_num) (by linarith) (hdom2 k hk)).trans (by norm_num)
    have h2 := hE _ _ hct (d1 k hk) (d1 l hl)
    have hfar : ∀ w ∈ Bad Z G, L₀ < dist (φ (e k)) w ∧ L₀ < dist (φ (e l)) w := fun w hw => by
      have t0 := hB w hw
      have t1 := dist_triangle_left x w (φ (e k))
      have t2 := dist_triangle_left x w (φ (e l))
      have t3 := d1 k hk
      have t4 := d1 l hl
      constructor <;> linarith
    have hty := (pure_region h hr hε (h.sub hx) (ρ := 2.1)
      (fun w hw => by linarith [hB w hw]) hct.1 (d1 k hk)).2
    have hrl : refLen Z G L₀ zF zH (φ (e k)) (φ (e l)) = dist (pt q z k) (pt q z l) := by
      rw [refLen_of_far hfar, dist_contact_eq hz0.1 hz0.2.1 hz0.2.2 hkl]
      by_cases hH : isH Z x
      · have hqH : q = .H := crOf_eq_H.2 hH
        have hzH : z = zH := by rw [hzq, hqH]; rfl
        have hb := hc.isBasal_iff hr hε' (i := e k) (k := e l)
          ((hdom2 k hk).trans (by nlinarith)) (hty.2 hH) h1
        rw [hel, hel] at hb
        rw [ite_eq_left (hty.2 hH), hzH]
        simp only [hb]
      · have hqF : q = .F := by rw [hq]; unfold crOf; rw [ite_eq_right hH]
        have hzF : z = (zF, zF) := by rw [hzq, hqF]; rfl
        rw [ite_eq_right (fun h => hH (hty.1 h)), hzF, ite_self]
    unfold dd at h2
    rwa [hrl] at h2

end Crystal.Tail
