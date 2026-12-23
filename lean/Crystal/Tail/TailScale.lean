-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.SwapRoots
public import Crystal.Tail.TailCoef
public import Crystal.Patch.ResidualDefs

/-! One dyadic piece of the tail, summed over the regular sites of a period. Away from the
exceptional sites and the strongly strained contacts the first variations of the roots add up to the
total coefficients of the pure crystals, and the sites near such defects are counted. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular Crystal.Paths Crystal.Patch

/-- A site function `v` with pure values `w` that has a first-order expansion with the coefficients
`a` at every root whose surroundings up to the distance `R` consist of charts of strain at most
`κ`. -/
structure DyadicPiece (Z : Set E3) (z : Cr → ℝ × ℝ) (τ R κ : ℝ) (m : ℕ)
    (a : Cr → Ix → Ix → Ix → ℝ) (K B₀ M₀ : ℝ) (v : E3 → ℝ) (w : Cr → ℝ) : Prop where
  coef : ∀ q, Coef q m K (a q)
  site : ∀ x, |v x| ≤ B₀
  pure : ∀ q, |w q| ≤ B₀
  expand : ∀ q, ∀ x ∈ Z, ∀ E, 0 ≤ E → E ≤ κ →
    (∀ y ∈ Z, dist y x ≤ R → GoodAt q (z q) Z τ E y) →
    ∃ Ψ, IsLab q (z q) Z τ E 0 m Ψ ∧ Ψ 0 = x ∧
      |v x - w q - ∑ e ∈ EP q 0 m,
        a q 0 e.1 e.2*(dist (Ψ e.1) (Ψ e.2) - dz q (z q) e.1 e.2)| ≤ M₀*E^2

/-- The assumptions on the relaxed crystals and on the tolerance of the charts. -/
structure Tol (zF : ℝ) (zH : ℝ × ℝ) (r ε L₀ τ CS : ℝ) : Prop where
  hr : 5 ≤ r
  hL : 1 ≤ L₀
  hε : ε ≤ 1/100
  hετ : ε ≤ τ/2
  ctx : ∀ q, Ctx q (zOf zF zH q) τ CS
  hz : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ τ/18
  hz' : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ 1/1000

/-- The regular sites at distance more than `R` from all marked sites. -/
def quiet (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (κ R : ℝ) : Set E3 :=
  {x | x ∈ G ∧ ∀ w ∈ Mk Z G L₀ zF zH κ, R < dist x w}

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {r ε L₀ zF τ CS κ R R₁ R₂ ρ : ℝ}
  {zH : ℝ × ℝ} {m : ℕ} {a : Cr → Ix → Ix → Ix → ℝ} {K B₀ M₀ E : ℝ} {v : E3 → ℝ} {w : Cr → ℝ}
  {x y y' : E3} {q : Cr} {k l : Ix}

/-! ### Total and assigned coefficients -/

theorem Coef.bound_nonneg {b : Ix → Ix → Ix → ℝ} (hb : Coef q m K b) : 0 ≤ K :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hb.l1 0)

theorem abs_assigned_le (ha : ∀ q, Coef q m K (a q)) (hm : 1 ≤ m) (y y' : E3) :
    |assigned Z G L₀ m a y y'| ≤ 741*(m:ℝ)^3*K := by
  have h0 := (ha .F).bound_nonneg
  unfold assigned abar
  split_ifs
  · rw [abs_zero]; positivity
  · exact (ha .H).abs_alph_le hm _ _
  · exact (ha .H).abs_alph_le hm _ _
  · exact (ha .F).abs_alph_le hm _ _

/-- Far from the exceptional sites the assigned coefficient is the total coefficient of the
corresponding contact in the pure crystal of the type of the site. -/
theorem assigned_far (ha : ∀ q, Coef q m K (a q)) (hq : crOf Z y = q)
    (hB : ¬ ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist y' w ≤ L₀) (hl : dsq3 q 0 l = 3)
    (hb : q = .H → (isBasal Z y y' ↔ l.2.2 = 0)) :
    assigned Z G L₀ m a y y' = alph q m (a q) 0 l := by
  unfold assigned abar
  rw [ite_eq_right hB]
  cases q with
  | F =>
    have h1 : ¬ isH Z y := fun h => by rw [← crOf_eq_H, hq] at h; cases h
    rw [ite_eq_right h1]
    exact (ha .F).alph_const (by decide) hl fun h => by cases h
  | H =>
    rw [ite_eq_left (crOf_eq_H.1 hq)]
    have h2 := hb rfl
    split_ifs with h3
    · exact (ha .H).alph_const (by decide) hl fun _ => iff_of_true rfl (h2.1 h3).symm
    · exact (ha .H).alph_const (by decide) hl fun _ =>
        iff_of_false (by decide) fun h => h3 (h2.2 h.symm)

/-! ### Strains -/

/-- The reference lengths are close to `1`. -/
theorem abs_refLen_sub_le (h : Tol zF zH r ε L₀ τ CS) (y y' : E3) :
    |refLen Z G L₀ zF zH y y' - 1| ≤ 1/1000 := by
  have h1 := (norm_fst_le (zOf zF zH .F - (1,1))).trans (h.hz' .F)
  have h2 := (norm_fst_le (zOf zF zH .H - (1,1))).trans (h.hz' .H)
  have h3 := (norm_snd_le (zOf zF zH .H - (1,1))).trans (h.hz' .H)
  unfold refLen
  split_ifs
  · norm_num
  · exact h2
  · exact h3
  · exact h1

/-- The strain of a contact is less than `1`. -/
theorem abs_dd_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Tol zF zH r ε L₀ τ CS)
    (hc : Ct Z y y') : |dd Z G L₀ zF zH y y'| ≤ 1 := by
  have h1 := abs_le.1 (abs_refLen_sub_le (Z := Z) (G := G) h y y')
  have h2 := hZ hc.1 hc.2.1 hc.2.2.1
  have h3 := hc.2.2.2
  norm_num at h2 h3
  unfold dd
  rw [abs_le]
  constructor <;> linarith

/-! ### Surroundings without marked sites -/

/-- Without marked sites within distance `ρ`, all sites within this distance are regular, have the
same type and have contacts of strain at most `κ`. -/
theorem clean_near (h : Cfg Λ Z G D r ε) (ht : Tol zF zH r ε L₀ τ CS) (hx : x ∈ Z)
    (hB : ∀ w ∈ Mk Z G L₀ zF zH κ, ρ < dist x w) (hy : y ∈ Z) (hd : dist y x ≤ ρ) :
    y ∈ G ∧ crOf Z y = crOf Z x ∧ ∀ y', tG Z G y y' → |dd Z G L₀ zF zH y y'| ≤ κ := by
  have h1 := pure_region h ht.hr ht.hε hx (fun w hw => hB w (Or.inl hw)) hy hd
  refine ⟨h1.1, by unfold crOf; simp only [h1.2], fun y' hy' => ?_⟩
  by_contra hcon
  have h2 := hB y (Or.inr ⟨y', hy', not_le.1 hcon⟩)
  rw [dist_comm] at h2
  linarith

/-- Without marked sites within distance `ρ`, all sites up to distance `ρ - L₀ - 3` are centres of
charts into the relaxed crystal. -/
theorem good_near (h : Cfg Λ Z G D r ε) (ht : Tol zF zH r ε L₀ τ CS) (hx : x ∈ Z)
    (hB : ∀ w ∈ Mk Z G L₀ zF zH κ, ρ < dist x w) (hy : y ∈ Z) (hd : dist y x ≤ ρ - (L₀+3))
    (hE : ∀ p p', Ct Z p p' → dist p x ≤ ρ - (L₀+3) + 2.1 → |dd Z G L₀ zF zH p p'| ≤ E) :
    GoodAt (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E y := by
  have hL := ht.hL
  obtain ⟨h1, h2, -⟩ := clean_near h ht hx hB hy (by linarith)
  rw [← h2]
  refine good_at h ht.hr (by linarith) h1 (fun w hw => ?_) (fun p p' hc hp _ => ?_) ht.hε ht.hετ
    (ht.hz _) (ht.hz' _)
  · have h3 := hB w (Or.inl hw)
    have h4 := dist_triangle_left x w y
    linarith
  · refine hE p p' hc ?_
    have h4 := dist_triangle p y x
    linarith

theorem quiet_invariant (h : Cfg Λ Z G D r ε) {l : E3} (hl : l ∈ Λ)
    (hx : x ∈ quiet Z G L₀ zF zH κ R) : l + x ∈ quiet Z G L₀ zF zH κ R := by
  refine ⟨h.inv l hl x hx.1, fun w hw => ?_⟩
  have h1 := hx.2 (-l + w) ((Mk_add h (neg_mem hl) w).2 hw)
  rwa [← dist_add_left l, add_neg_cancel_left] at h1

/-- The expansion at a root without marked sites nearby, in terms of the strains of the
configuration. -/
theorem exists_root_lab (h : Cfg Λ Z G D r ε) (ht : Tol zF zH r ε L₀ τ CS)
    (hp : DyadicPiece Z (zOf zF zH) τ R κ m a K B₀ M₀ v w) (hκ : 0 < κ) (hM : 0 ≤ M₀)
    (h1 : R + L₀ + 6 ≤ R₁) (h2 : 1.1*m + L₀ + 2 ≤ R₁) (hR : 0 ≤ R)
    (hx : x ∈ quiet Z G L₀ zF zH κ R₁) :
    ∃ Ψ, IsLab (crOf Z x) (zOf zF zH (crOf Z x)) Z τ κ 0 m Ψ ∧ Ψ 0 = x ∧
      |v x - w (crOf Z x) - ∑ e ∈ EP (crOf Z x) 0 m,
          a (crOf Z x) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)|
        ≤ M₀*∑ᶠ y ∈ Z ∩ closedBall x R₁, strainSq Z G L₀ zF zH y := by
  have hL := ht.hL
  have hxZ := h.sub hx.1
  have hR₁ : 0 ≤ R₁ := by linarith
  set S := ∑ᶠ y ∈ Z ∩ closedBall x R₁, strainSq Z G L₀ zF zH y with hS
  have hS0 : 0 ≤ S := ball_strain_nonneg x
  have hE0 : 0 ≤ min κ √S := le_min hκ.le (sqrt_nonneg _)
  obtain ⟨Ψ, h3, h4, h5⟩ := hp.expand (crOf Z x) x hxZ (min κ √S) hE0 (min_le_left _ _)
    fun y hy hd => good_near h ht hxZ hx.2 hy (by linarith) fun p p' hc hd' => by
      have hd1 : dist p x ≤ R₁ := by linarith
      obtain ⟨h6, -, h7⟩ := clean_near h ht hxZ hx.2 hc.1 hd1
      have h8 : tG Z G p p' := ⟨hc, Or.inl h6⟩
      exact le_min (h7 p' h8) (abs_le_sqrt (dd_sq_le_ball h hR₁ h8 hd1))
  have hc := ht.ctx (crOf Z x)
  refine ⟨Ψ, IsLab_mono (min_le_left _ _) h3, h4, ?_⟩
  rw [Finset.sum_congr rfl fun e he => ?_]
  · refine h5.trans (mul_le_mul_of_nonneg_left ?_ hM)
    calc (min κ √S)^2 ≤ (√S)^2 := pow_le_pow_left₀ hE0 (min_le_right _ _) 2
      _ = S := sq_sqrt hS0
  · obtain ⟨⟨h6, -⟩, h7⟩ := mem_EP.1 he
    have h8 : dist (Ψ e.1) x ≤ 1.1*m := by
      have h9 := h3.image hc.adm hc.t1 m.le_succ
      rw [h4] at h9
      refine XB_dist (Z := Z) ?_
      rw [← h9]
      exact mem_image_of_mem _ (Finset.mem_coe.2 h6)
    have h9 := (label_contact hc.adm hc.t1 h3 h6 h7).2.2.2
    rw [label_dd hc.adm hc.t1 h3 h6 h7 fun w hw => ?_]
    have h10 := hx.2 w (Or.inl hw)
    have h11 := dist_triangle_left x w (Ψ e.1)
    have h12 := dist_triangle (Ψ e.1) (Ψ e.2) w
    norm_num at h9
    constructor <;> linarith

/-! ### The sum over a period -/

theorem finsum_contacts (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {g : E3 → ℝ}
    (hg : ∀ y', g y' ≠ 0 → Ct Z y y') : ∑ᶠ y', g y' = ∑ y' ∈ contacts hZ y, g y' :=
  finsum_eq_sum_of_support_subset _ fun y' hy' => Finset.mem_coe.2 ((mem_contacts hZ).2 (hg y' hy'))

/-- A sum over the contacts of a site is bounded by the largest term. -/
theorem abs_finsum_contacts_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {g : E3 → ℝ}
    (hg : ∀ y', g y' ≠ 0 → Ct Z y y') {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y', |g y'| ≤ M) :
    |∑ᶠ y', g y'| ≤ 125*M := by
  rw [finsum_contacts hZ hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M
    fun y' _ => hb y').trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_contacts hZ y) hM

/-- The linear terms that the configuration assigns to its contacts. -/
def linAt (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (m : ℕ) (a : Cr → Ix → Ix → Ix → ℝ) (y : E3) :
    ℝ :=
  ∑ᶠ y', if tG Z G y y' then assigned Z G L₀ m a y y'*dd Z G L₀ zF zH y y' else 0

/-- At a site without marked sites nearby the exchanged coefficients are the assigned ones. -/
theorem linAt_eq (h : Cfg Λ Z G D r ε) (ht : Tol zF zH r ε L₀ τ CS) (ha : ∀ q, Coef q m K (a q))
    (hκ : 0 < κ) (hs : 72*CS*(2*m+2)^2*κ ≤ 1/50) (h1 : R₁ + 1.1*m ≤ R₂)
    (h2 : 1.02*(2*m+1) + L₀ + 3 ≤ R₂) {ah : E3 → E3 → ℝ}
    (e2 : ∀ y y', ah y y' ≠ 0 → Ct Z y y')
    (e4 : ∀ q, ∀ y ∈ Z, 0 ≤ κ → 72*CS*(2*m+2)^2*κ ≤ 1/50 →
      (∀ w ∈ Z, dist w y ≤ 1.02*(2*m+1) → GoodAt q (zOf zF zH q) Z τ κ w) →
      (∀ x ∈ Z, dist x y ≤ 1.1*m → x ∈ quiet Z G L₀ zF zH κ R₁) → ∀ y', Ct Z y y' →
      ∃ l, dsq3 q 0 l = 3 ∧ ah y y' = alph q m (a q) 0 l ∧
        (q = .H → (isBasal Z y y' ↔ l.2.2 = 0)))
    (hy : y ∈ Z) (hB : ∀ w ∈ Mk Z G L₀ zF zH κ, R₂ < dist y w) :
    ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' = linAt Z G L₀ zF zH m a y := by
  have hL := ht.hL
  have hm : (0:ℝ) ≤ m := m.cast_nonneg
  have hR₂ : 0 ≤ R₂ := by linarith
  have hyG := (clean_near h ht hy hB hy (by rw [dist_self]; exact hR₂)).1
  refine finsum_congr fun y' => ?_
  by_cases hc : Ct Z y y'
  · rw [ite_eq_left (show tG Z G y y' from ⟨hc, Or.inl hyG⟩)]
    obtain ⟨l, h3, h4, h5⟩ := e4 (crOf Z y) y hy hκ.le hs
      (fun w hw hd => good_near h ht hy hB hw (by linarith) fun p p' hpp hd' =>
        have h6 := clean_near h ht hy hB hpp.1 (by linarith)
        h6.2.2 p' ⟨hpp, Or.inl h6.1⟩)
      (fun x hx hd => ⟨(clean_near h ht hy hB hx (by linarith)).1, fun w hw => by
        have h6 := hB w hw
        have h7 := dist_triangle_left y w x
        linarith⟩) y' hc
    rw [h4, assigned_far ha rfl ?_ h3 h5]
    rintro ⟨w, hw, h6⟩
    have h7 := hB w (Or.inl hw)
    have h8 := dist_triangle y y' w
    have h9 := hc.2.2.2
    norm_num at h9
    rcases h6 with h6 | h6 <;> linarith
  · rw [ite_eq_right fun h3 : tG Z G y y' => hc h3.1]
    by_contra hne
    exact hc (e2 y y' (left_ne_zero_of_mul hne))

/-- One piece of the tail summed over the regular sites of a period: the difference from the pure
values is the sum of the assigned linear terms, up to the squared strains and a cost at each marked
site. -/
theorem scale_sum (h : Cfg Λ Z G D r ε) (ht : Tol zF zH r ε L₀ τ CS)
    (hp : DyadicPiece Z (zOf zF zH) τ R κ m a K B₀ M₀ v w) (hκ : 0 < κ) (hM : 0 ≤ M₀) (hR : 0 ≤ R)
    (hm : 1 ≤ m) (hs : 72*CS*(2*m+2)^2*κ ≤ 1/50) (h1 : R + L₀ + 6 ≤ R₁)
    (h2 : 1.1*m + L₀ + 2 ≤ R₁) (h3 : R₁ + 1.1*m ≤ R₂) (h4 : 1.02*(2*m+1) + L₀ + 3 ≤ R₂) :
    |∑ x ∈ D with x ∈ G, (v x - w (crOf Z x)) - ∑ y ∈ D, linAt Z G L₀ zF zH m a y|
      ≤ M₀*((4*R₁+2)^3*(2*Qct Z G L₀ zF zH D))
        + (2*B₀*(4*R₁+2)^3 + 125*(K*(4.4*m+2)^3 + 741*(m:ℝ)^3*K)*(4*R₂+2)^3)
          *(D.filter (· ∈ Mk Z G L₀ zF zH κ)).card := by
  have hL := ht.hL
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  have hR₁ : 0 ≤ R₁ := by linarith
  have hR₂ : 0 ≤ R₂ := by linarith
  have hK : 0 ≤ K := (hp.coef .F).bound_nonneg
  have hB : 0 ≤ B₀ := (abs_nonneg _).trans (hp.pure .F)
  set N := quiet Z G L₀ zF zH κ R₁ with hN
  -- the labellings of the roots
  have hlab : ∀ x, ∃ Ψ : Ix → E3, x ∈ N →
      IsLab (crOf Z x) (zOf zF zH (crOf Z x)) Z τ κ 0 m Ψ ∧ Ψ 0 = x ∧
        |v x - w (crOf Z x) - ∑ e ∈ EP (crOf Z x) 0 m,
          a (crOf Z x) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)|
        ≤ M₀*∑ᶠ y ∈ Z ∩ closedBall x R₁, strainSq Z G L₀ zF zH y := fun x => by
    by_cases hx : x ∈ N
    · obtain ⟨Ψ, hΨ⟩ := exists_root_lab h ht hp hκ hM h1 h2 hR hx
      exact ⟨Ψ, fun _ => hΨ⟩
    · exact ⟨fun _ => 0, fun hx' => absurd hx' hx⟩
  choose Ψ hΨ using hlab
  have hroot : RootLab Λ Z N D (zOf zF zH) τ CS κ m Ψ :=
    ⟨h.sep, h.rep, fun x hx => h.sub hx.1, fun l hl x hx => quiet_invariant h hl hx, ht.ctx,
      fun x hx => (hΨ x hx).1, fun x hx => (hΨ x hx).2.1⟩
  obtain ⟨ah, e1, e2, e3, e4⟩ := swap_roots hroot hp.coef (fun _ => le_rfl) hK
  have e1' := e1 (dd Z G L₀ zF zH) fun l hl y y' => dd_add (h.mem_Z hl) (h.mem_G hl) y y'
  -- the four parts of the sum
  set g : E3 → ℝ := fun x => v x - w (crOf Z x) with hg
  set lin : E3 → ℝ := fun x => ∑ e ∈ EP (crOf Z x) 0 m,
    a (crOf Z x) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ x e.1) (Ψ x e.2) with hlin
  have hsplit : ∑ x ∈ D with x ∈ G, g x
      = ∑ x ∈ D with x ∈ N, g x + ∑ x ∈ D with x ∈ G ∧ x ∉ N, g x := by
    rw [← Finset.sum_filter_add_sum_filter_not (D.filter (· ∈ G)) (· ∈ N), Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hx.2.1, hx.2⟩⟩
  have b1 : |∑ x ∈ D with x ∈ N, g x - ∑ x ∈ D with x ∈ N, lin x|
      ≤ M₀*((4*R₁+2)^3*(2*Qct Z G L₀ zF zH D)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x hx =>
      (hΨ x (Finset.mem_filter.1 hx).2).2.2).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (ball_strain_le h hR₁)) hM
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => ball_strain_nonneg x
  have cnt : ∀ {R : ℝ}, 0 ≤ R →
      ((D.filter fun x => ∃ w ∈ Mk Z G L₀ zF zH κ, dist x w ≤ R).card : ℝ)
        ≤ (4*R+2)^3*(D.filter (· ∈ Mk Z G L₀ zF zH κ)).card := fun hR =>
    near_count_le h hR (Mk_subset h) fun l hl x => Mk_add h hl x
  have b2 : |∑ x ∈ D with x ∈ G ∧ x ∉ N, g x|
      ≤ 2*B₀*((4*R₁+2)^3*(D.filter (· ∈ Mk Z G L₀ zF zH κ)).card) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2*B₀)
      fun x _ => ?_).trans ?_)
    · have h5 := abs_sub (v x) (w (crOf Z x))
      linarith [hp.site x, hp.pure (crOf Z x)]
    · rw [nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (cnt hR₁)) (by positivity)
      refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨h5, ?_⟩
      by_contra hcon
      push Not at hcon
      exact h7 ⟨h6, hcon⟩
  have b3 : |∑ y ∈ D, ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' - ∑ y ∈ D, linAt Z G L₀ zF zH m a y|
      ≤ 125*(K*(4.4*m+2)^3 + 741*(m:ℝ)^3*K)
        *((4*R₂+2)^3*(D.filter (· ∈ Mk Z G L₀ zF zH κ)).card) := by
    set X := 125*(K*(4.4*m+2)^3 + 741*(m:ℝ)^3*K) with hX
    have hX0 : 0 ≤ X := by positivity
    rw [← Finset.sum_sub_distrib]
    have h5 : ∀ y ∈ D, |∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' - linAt Z G L₀ zF zH m a y|
        ≤ if ∃ w ∈ Mk Z G L₀ zF zH κ, dist y w ≤ R₂ then X else 0 := fun y hy => by
      split_ifs with h6
      · have h7 : |∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y'| ≤ 125*(K*(4.4*m+2)^3) := by
          refine abs_finsum_contacts_le h.sep
            (fun y' hy' => (e2 y y' (left_ne_zero_of_mul hy')).1) (by positivity) fun y' => ?_
          rw [abs_mul]
          by_cases hc : Ct Z y y'
          · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_dd_le h.sep ht hc)).trans (e3 y y')
          · have h8 : ah y y' = 0 := by
              by_contra hne
              exact hc (e2 y y' hne).1
            rw [h8, abs_zero, zero_mul]; positivity
        have h8 : |linAt Z G L₀ zF zH m a y| ≤ 125*(741*(m:ℝ)^3*K) := by
          refine abs_finsum_contacts_le (y := y) h.sep (fun y' hy' => ?_) (by positivity)
            fun y' => ?_
          · by_contra hc
            exact hy' (ite_eq_right fun h9 : tG Z G y y' => hc h9.1)
          · split_ifs with h9
            · rw [abs_mul]
              exact (mul_le_of_le_one_right (abs_nonneg _) (abs_dd_le h.sep ht h9.1)).trans
                (abs_assigned_le hp.coef hm y y')
            · rw [abs_zero]; positivity
        have h9 := abs_sub (∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y') (linAt Z G L₀ zF zH m a y)
        rw [hX]
        linarith
      · push Not at h6
        rw [linAt_eq h ht hp.coef hκ hs h3 h4 (fun y y' hne => (e2 y y' hne).1) e4
          (h.rep.sub (Finset.mem_coe.2 hy)) h6, sub_self, abs_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h5).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (cnt hR₂) hX0
  rw [hsplit]
  have e5 : ∑ x ∈ D with x ∈ N, lin x = ∑ y ∈ D, ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y' := e1'
  rw [e5] at b1
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end Crystal.Tail
