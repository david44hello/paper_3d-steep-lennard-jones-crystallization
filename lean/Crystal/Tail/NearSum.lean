-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.NearSumTools

/-! The near part of the residuals, summed over the regular sites of a period. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Adz IsLab GoodAt Ctx)
open Crystal.Patch (assigned atType Variation)

seal B

variable {Z G : Set E3} {x y : E3} {L₀ zF r ε : ℝ} {zH : ℝ × ℝ} {Λ : AddSubgroup E3}
  {D : Finset E3} {W A : ℝ → ℝ} {P K b s : ℝ} {m : ℕ} {q : Cr}

/-! ### Sums over a period -/

/-- A sum of a constant over the sites outside a set that are close to an exceptional site. -/
theorem sum_const_le (h : Cfg Λ Z G D r ε) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) {N : E3 → Prop}
    {T : Finset E3} (hT : T ⊆ D) (hN : ∀ x ∈ T, ¬ N x → ∃ w ∈ Bad Z G, dist x w ≤ L) :
    ∑ x ∈ T, (if N x then 0 else c)
      ≤ c*((4*L+2)^3*((D.filter (· ∉ G)).card + 2*Mcount Z G D)) := by
  have h1 := near_count_le h hL (S := Bad Z G)
    (by rintro y (hy | hy); exacts [hy.1, h.sub hy.1])
    fun l hl x => Bad_add (h.mem_Z hl) (h.mem_G hl) x
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (bad_count_le h) (by positivity))
  have h3 : ∑ x ∈ T, (if N x then 0 else c) = c*(T.filter fun x => ¬ N x).card := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : N x <;> simp [hx]
  rw [h3]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) hc
  exact_mod_cast Finset.card_le_card fun x hx => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hT h4, hN x h4 h5⟩

/-- The bounds at the single sites, summed over a period. -/
theorem period_sum (h : Cfg Λ Z G D r ε) (hL : 0 ≤ L₀) {T Lin as ah : E3 → ℝ} {N Far : E3 → Prop}
    {C₈ c₁₀ σ' η R L₁ L₂ : ℝ} (hR : 0 ≤ R) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hC₈ : 0 ≤ C₈) (hc₁₀ : 0 ≤ c₁₀) (hσ' : 0 ≤ σ') (hη : 0 ≤ η) (hNG : ∀ x, N x → x ∈ G)
    (hN : ∀ x ∈ D, x ∈ G → ¬ N x → ∃ w ∈ Bad Z G, dist x w ≤ L₁)
    (hFar : ∀ y ∈ D, ¬ Far y → ∃ w ∈ Bad Z G, dist y w ≤ L₂)
    (h1 : ∀ x ∈ D, x ∈ G → (if N x then Lin x else 0)
      + K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
      - C₈*((1+P)*ballStrain Z G L₀ zF zH R x + P*ballExt Z G x) - (if N x then 0 else c₁₀)
      - η*extInd Z G x ≤ T x)
    (h2 : ∑ x ∈ D with N x, Lin x = ∑ y ∈ D, ah y)
    (h3 : ∀ y ∈ D, as y - strainSq Z G L₀ zF zH y - (if Far y then 0 else 125*σ') ≤ ah y) :
    ∑ y ∈ D, as y + (K/2 - 2*(C₈*(4*R+2)^3) - 2)*((1+P)*Qct Z G L₀ zF zH D)
      - C₈*P*(5488*Qext Z G D) - η*(17576*(D.filter (· ∉ G)).card)
      - (c₁₀*(4*L₁+2)^3 + 125*σ'*(4*L₂+2)^3)*((D.filter (· ∉ G)).card + 2*Mcount Z G D)
      ≤ ∑ x ∈ D with x ∈ G, T x := by
  have hsub : D.filter (· ∈ G) ⊆ D := Finset.filter_subset _ _
  have hP1 : 0 ≤ 1+P := by linarith
  -- the regular sites
  have a1 := Finset.sum_le_sum fun x (hx : x ∈ D.filter (· ∈ G)) =>
    h1 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at a1
  have a2 := Qct_le_regular (zF := zF) (zH := zH) h hL
  have a3 : ∑ x ∈ D with x ∈ G, ballStrain Z G L₀ zF zH R x
      ≤ (4*R+2)^3*(2*Qct Z G L₀ zF zH D) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ball_strain_nonneg x).trans
      (ball_strain_le h hR)
  have a4 : ∑ x ∈ D with x ∈ G, ballExt Z G x ≤ 5488*Qext Z G D :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ballExt_nonneg x).trans
      (sum_ballExt_le h)
  have a5 : ∑ x ∈ D with x ∈ G, extInd Z G x ≤ 17576*(D.filter (· ∉ G)).card :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => extInd_nonneg x).trans
      (sum_extInd_le h)
  have a6 := sum_const_le h hL₁ hc₁₀ (N := N) hsub fun x hx hn =>
    hN x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2 hn
  have a7 : ∑ x ∈ D with x ∈ G, (if N x then Lin x else 0) = ∑ y ∈ D, ah y := by
    rw [← h2, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    exact ⟨fun hx => hx.2, fun hx => ⟨hNG x hx, hx⟩⟩
  -- the linear terms
  have a8 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← two_Qct] at a8
  have a9 := sum_const_le h hL₂ (by positivity : 0 ≤ 125*σ') (N := Far) subset_rfl hFar
  have hQ : 0 ≤ Qct Z G L₀ zF zH D := by
    have := two_Qct (Z := Z) (G := G) (L₀ := L₀) (zF := zF) (zH := zH) D
    have h4 : 0 ≤ ∑ x ∈ D, strainSq Z G L₀ zF zH x := Finset.sum_nonneg fun x _ => strainSq_nonneg x
    linarith
  rw [a7] at a1
  have c1 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ K/2*(1+P))
  have c2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a3 hP1)
    (mul_le_mul_of_nonneg_left a4 hP)) hC₈
  have c3 := mul_le_mul_of_nonneg_left a5 hη
  have c4 : 2*Qct Z G L₀ zF zH D ≤ 2*((1+P)*Qct Z G L₀ zF zH D) := by
    have := le_mul_of_one_le_left hQ (by linarith : 1 ≤ 1+P)
    linarith
  generalize Qct Z G L₀ zF zH D = Q at *
  generalize Qext Z G D = Qe at *
  generalize Mcount Z G D = M at *
  generalize ((D.filter (· ∉ G)).card : ℝ) = nI at *
  have e1 : (K/2 - 2*(C₈*(4*R+2)^3) - 2)*((1+P)*Q) = K/2*(1+P)*Q
      - C₈*((1+P)*((4*R+2)^3*(2*Q))) - 2*((1+P)*Q) := by ring
  have e2 : C₈*((1+P)*((4*R+2)^3*(2*Q)) + P*(5488*Qe)) = C₈*((1+P)*((4*R+2)^3*(2*Q)))
      + C₈*P*(5488*Qe) := by ring
  have e3 : (c₁₀*(4*L₁+2)^3 + 125*σ'*(4*L₂+2)^3)*(nI + 2*M)
      = c₁₀*((4*L₁+2)^3*(nI + 2*M)) + 125*σ'*((4*L₂+2)^3*(nI + 2*M)) := by ring
  rw [e1, e3]
  rw [e2] at c2
  linarith

theorem variation_mono {q : Cr} {z : ℝ × ℝ} {K K' : ℝ} {F : ℝ × ℝ → ℝ} {a : Ix → Ix → Ix → ℝ}
    (h : Variation q z m K F a) (hK : K ≤ K') : Variation q z m K' F a :=
  ⟨⟨h.coef.supp, h.coef.symm, h.coef.equi, fun x => (h.coef.l1 x).trans hK⟩, h.hom⟩

theorem near_atType (g : Cr → ℝ × ℝ → ℝ) (x : E3) :
    atType Z zF zH g x = g (crOf Z x) (zOf zF zH (crOf Z x)) := by
  unfold atType crOf
  split_ifs <;> rfl

theorem typeSid_eq (W : ℝ → ℝ) (x : E3) :
    (if isH Z x then Sid W (off .H) 0 else Sid W (off .F) 0) = Sid W (off (crOf Z x)) 0 := by
  unfold crOf
  split_ifs <;> rfl

/-! ### One configuration -/

/-- The bounds at the far and at the other regular sites of one configuration, summed over a
period. -/
theorem near_config {τ CS R C₅ C₆ Cr' Cb E₀ K₀ η σ c : ℝ} {a₀ : Cr → Ix → Ix → Ix → ℝ}
    {Kq : Cr → ℝ} (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hε : ε ≤ 1/100) (hL : 0 ≤ L₀)
    (hR : 1.1*m + 10 ≤ R) (hP : 0 ≤ P) (hK : 0 ≤ K) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hCr : 0 ≤ Cr') (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hE₀ : 0 ≤ E₀)
    (hE₀' : 72*CS*(2*m+2)^2*E₀ ≤ 1/50) (hK₀ : 0 ≤ K₀)
    (hcoef : ∀ q, Coef q m (Kq q) (a₀ q)) (hKq : ∀ q, Kq q ≤ K₀)
    (hal : ∀ q k, |alph q m (a₀ q) 0 k| ≤ Cb*K₀) (hc : Cb*K₀ + K₀*(4.4*m+2)^3 ≤ c)
    (hctx : ∀ q, Ctx q (zOf zF zH q) τ CS)
    (hS : ∀ q, |r0 W P q (zOf zF zH q) - Sid W (off q) 0| ≤ Cr'*σ)
    {a : E3 → ℤ → ℤ} {φ : E3 → Ix → E3} (hch : ∀ x ∈ G, Chart Z x r ε (a x) (φ x))
    (hF : ∀ x ∈ G, ((∀ w ∈ Bad Z G, L₀+3 < dist x w) →
        GoodAt (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E₀ x) ∧
      ((∀ w ∈ Bad Z G, L₀+R < dist x w) →
        (∀ a φ, Chart Z x r ε a φ → Sid W a 0 = Sid W (off (crOf Z x)) 0) ∧
        ∃ Ψ, IsLab (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E₀ 0 m Ψ ∧ Ψ 0 = x ∧
          ∑ e ∈ EP (crOf Z x) 0 m, a₀ (crOf Z x) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)
            + K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
            - C₅*(1+P)*ballStrain Z G L₀ zF zH R x
            ≤ Res0 W P Z x - r0 W P (crOf Z x) (zOf zF zH (crOf Z x))))
    (hN : ∀ x ∈ G, ∀ a φ, Chart Z x r ε a φ →
      K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
        - C₆*((1+P)*ballStrain Z G L₀ zF zH 6 x + P*ballExt Z G x + σ)
        - η*extInd Z G x ≤ Res0 W P Z x - Sid W a 0) :
    ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
        assigned Z G L₀ m a₀ y y'*dd Z G L₀ zF zH y y' else 0)
      + (K/2 - 2*((C₅+C₆)*(4*R+2)^3) - 2)*((1+P)*Qct Z G L₀ zF zH D)
      - (C₅+C₆)*P*(5488*Qext Z G D) - η*(17576*(D.filter (· ∉ G)).card)
      - ((C₆+Cr')*σ*(4*(L₀+R)+2)^3 + 125*c^2*(4*(L₀+R+3*m+10)+2)^3)
        *((D.filter (· ∉ G)).card + 2*Mcount Z G D)
      ≤ ∑ x ∈ D with x ∈ G, (Res0 W P Z x - atType Z zF zH (r0 W P) x
        - Sid W (a x) 0 + (if isH Z x then Sid W (off .H) 0 else Sid W (off .F) 0)) := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : 0 ≤ R := by linarith
  have hP1 : 0 ≤ 1+P := by linarith
  -- the far sites and their labellings
  set N : Set E3 := {x | x ∈ G ∧ ∀ w ∈ Bad Z G, L₀+R < dist x w} with hNdef
  have hΨex : ∀ x ∈ N, ∃ Ψ, IsLab (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E₀ 0 m Ψ ∧ Ψ 0 = x ∧
      ∑ e ∈ EP (crOf Z x) 0 m, a₀ (crOf Z x) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)
        + K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
        - C₅*(1+P)*ballStrain Z G L₀ zF zH R x
        ≤ Res0 W P Z x - r0 W P (crOf Z x) (zOf zF zH (crOf Z x)) := fun x hx =>
    ((hF x hx.1).2 hx.2).2
  choose! Ψ hΨ1 hΨ2 hΨ3 using hΨex
  have hbad : ∀ l ∈ Λ, ∀ x, l + x ∈ Bad Z G ↔ x ∈ Bad Z G := fun l hl x =>
    Bad_add (h.mem_Z hl) (h.mem_G hl) x
  have hRL : RootLab Λ Z N D (zOf zF zH) τ CS E₀ m Ψ := by
    refine ⟨h.sep, h.rep, fun x hx => h.sub hx.1, fun l hl x hx => ⟨h.inv l hl x hx.1,
      fun w hw => ?_⟩, hctx, hΨ1, hΨ2⟩
    have h1 := hx.2 (-l+w) ((hbad l hl _).1 (by rwa [add_neg_cancel_left]))
    rwa [← dist_add_left l, add_neg_cancel_left] at h1
  obtain ⟨ah, hex, hsupp, hbd, hfar⟩ := swap_roots hRL hcoef hKq hK₀
  have hex' := hex (dd Z G L₀ zF zH) fun l hl y y' => dd_add (h.mem_Z hl) (h.mem_G hl) y y'
  -- a contact with a nonzero coefficient has a regular end point
  have htG : ∀ y y', ah y y' ≠ 0 → tG Z G y y' := fun y y' hne => by
    obtain ⟨h1, x, hx, h2⟩ := hsupp y y' hne
    refine ⟨h1, Or.inl (mem_G_of_not_bad h1.1 fun hb => ?_)⟩
    have := hx.2 y hb
    linarith
  -- the coefficients far from the exceptional sites
  have hfar' : ∀ y ∈ D, (∀ w ∈ Bad Z G, L₀+R+3*m+10 < dist y w) → ∀ y', Ct Z y y' → tG Z G y y' →
      ah y y' = assigned Z G L₀ m a₀ y y' := fun y hyD hyB y' hct _ => by
    have hy := h.rep.sub (Finset.mem_coe.2 hyD)
    have hreg : ∀ w ∈ Z, dist w y ≤ 1.02*(2*m+1) → w ∈ G ∧ (isH Z w ↔ isH Z y) := fun w hw hd =>
      pure_region h hr hε hy (fun v hv => by have := hyB v hv; linarith) hw hd
    obtain ⟨k, hk1, hk2, hk3⟩ := hfar (crOf Z y) y hy hE₀ hE₀' (fun w hw hd => by
      obtain ⟨h1, h2⟩ := hreg w hw hd
      have h3 : crOf Z w = crOf Z y := by unfold crOf; simp only [h2]
      have h4 := (hF w h1).1 fun v hv => by
        have h5 := hyB v hv
        have h6 := dist_triangle_left y v w
        linarith
      rwa [h3] at h4) (fun x hx hd => by
      refine ⟨mem_G_of_not_bad hx fun hb => ?_, fun v hv => ?_⟩
      · have h5 := hyB x hb
        rw [dist_comm] at h5
        linarith
      · have h5 := hyB v hv
        have h6 := dist_triangle_left y v x
        linarith) y' hct
    rw [hk2]
    refine (near_assigned_far hcoef (fun w hw => ?_) hk1 hk3).symm
    have h5 := hyB w hw
    have h6 := dist_triangle y y' w
    have h7 := hct.2.2.2
    exact ⟨by linarith, by linarith⟩
  have hc2 : ∀ y y', |assigned Z G L₀ m a₀ y y' - ah y y'| ≤ c := fun y y' =>
    ((abs_sub _ _).trans (add_le_add (near_assigned_le ((abs_nonneg _).trans (hal .F 0)) hal y y')
      (hbd y y'))).trans hc
  refine period_sum h hL (N := (· ∈ N)) (Far := fun y => ∀ w ∈ Bad Z G, L₀+R+3*m+10 < dist y w)
    (Lin := fun x => ∑ e ∈ EP (crOf Z x) 0 m, a₀ (crOf Z x) 0 e.1 e.2
      *dd Z G L₀ zF zH (Ψ x e.1) (Ψ x e.2)) (ah := fun y => ∑ᶠ y', ah y y'*dd Z G L₀ zF zH y y')
    hR0 (by linarith) (by linarith) hP hK (by linarith) (by positivity) (sq_nonneg c) hη
    (fun x hx => hx.1) (fun x _ hxG hx => ?_) (fun y _ hy => ?_) (fun x _ hxG => ?_) hex'
    fun y hy => linear_site h.sep (sq_nonneg c) (by nlinarith [sq_nonneg c]) (htG y) (hc2 y)
      (hfar' y hy)
  · by_contra hcon
    push Not at hcon
    exact hx ⟨hxG, hcon⟩
  · push Not at hy
    exact hy
  · rw [near_atType, typeSid_eq]
    have hS0 : 0 ≤ ballStrain Z G L₀ zF zH R x := ball_strain_nonneg x
    have hX0 := ballExt_nonneg (Z := Z) (G := G) x
    have hI0 := extInd_nonneg (Z := Z) (G := G) x
    have k1 : 0 ≤ (1+P)*ballStrain Z G L₀ zF zH R x := mul_nonneg hP1 hS0
    have k2 : 0 ≤ P*ballExt Z G x := mul_nonneg hP hX0
    have k3 : 0 ≤ η*extInd Z G x := mul_nonneg hη hI0
    by_cases hx : x ∈ N
    · rw [ite_eq_left hx, ite_eq_left hx]
      have h1 := hΨ3 x hx
      have h2 := ((hF x hxG).2 hx.2).1 _ _ (hch x hxG)
      rw [h2]
      have k4 := mul_nonneg hC₆ k1
      have k5 := mul_nonneg hC₅ k2
      have k6 := mul_nonneg hC₆ k2
      linarith
    · rw [ite_eq_right hx, ite_eq_right hx]
      have h1 := hN x hxG _ _ (hch x hxG)
      have h2 := (abs_le.1 (hS (crOf Z x))).2
      have h3 := ballStrain_mono (G := G) (L₀ := L₀) (zF := zF) (zH := zH) h.sep hR0
        (by linarith : (6:ℝ) ≤ R) x
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hP1) hC₆
      have k4 := mul_nonneg hC₅ k1
      have k5 := mul_nonneg hC₅ k2
      linarith

/-! ### The lower bound -/

theorem Qext_nonneg (Z G : Set E3) (D : Finset E3) : 0 ≤ Qext Z G D := by
  have h1 := sum_extSq Z G D
  have h2 : 0 ≤ ∑ y ∈ D, extSq Z G y := Finset.sum_nonneg fun y _ => extSq_nonneg y
  linarith

theorem near_wall_nonneg (Z G : Set E3) (D : Finset E3) : 0 ≤ Mcount Z G D := by
  unfold Mcount; positivity

/-- The final comparison of the error terms. -/
theorem near_errors {S Q Qe nI M C₈ B₈ C₁₃ C η σ e₁ RHS : ℝ} (hP : 0 ≤ P) (hQe : 0 ≤ Qe)
    (hnI : 0 ≤ nI) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (h1 : 5488*C₈ ≤ C) (h2 : 2*C₁₃ ≤ C)
    (h3 : C₁₃*σ ≤ η/2) (h4 : e₁ ≤ C₁₃*σ)
    (h : S + ((8 + 4*(C₈*B₈))/2 - 2*(C₈*B₈) - 2)*((1+P)*Q) - C₈*P*(5488*Qe)
      - η/(2*17576)*(17576*nI) - e₁*(nI + 2*M) ≤ RHS) :
    S + 2*(1+P)*Q - C*P*Qe - η*nI - C*σ*M ≤ RHS := by
  have a1 : C₈*P*(5488*Qe) ≤ C*P*Qe := by
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hP hQe)
    linarith
  have a2 : e₁*(nI + 2*M) ≤ C₁₃*σ*(nI + 2*M) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have a3 : C₁₃*σ*nI ≤ η/2*nI := mul_le_mul_of_nonneg_right h3 hnI
  have a4 : 2*C₁₃*(σ*M) ≤ C*(σ*M) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hσ hM)
  have a5 : ((8 + 4*(C₈*B₈))/2 - 2*(C₈*B₈) - 2)*((1+P)*Q) = 2*(1+P)*Q := by ring
  have a6 : η/(2*17576)*(17576*nI) = η/2*nI := by ring
  rw [a5, a6] at h
  linarith

/-- The near part of the residuals at the regular sites, compared with the ideal site sums and the
pure crystals: the linear terms of the contacts, a positive multiple of the squared strains, and
errors at the exceptional sites and at the wall contacts. -/
theorem near_sum {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ ε > 0, ε ≤ 1/100 ∧ ∃ m₀ : ℕ, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ a₀ : Cr → Ix → Ix → Ix → ℝ,
          Variation .F (zF,zF) m₀ (C*s*A T0) (r0 W P .F) (a₀ .F) ∧
          Variation .H zH m₀ (C*s*A T0) (r0 W P .H) (a₀ .H) ∧
          ∀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε →
            ∀ (a : E3 → ℤ → ℤ) (φ : E3 → Ix → E3), (∀ x ∈ G, Chart Z x r ε (a x) (φ x)) →
              ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
                  assigned Z G L₀ m₀ a₀ y y' * dd Z G L₀ zF zH y y' else 0)
                + 2*(1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D - η*(D.filter (· ∉ G)).card
                - C*sig A s*Mcount Z G D
              ≤ ∑ x ∈ D with x ∈ G, (Res0 W P Z x - atType Z zF zH (r0 W P) x
                  - Sid W (a x) 0 + (if isH Z x then Sid W (off .H) 0 else Sid W (off .F) 0)) := by
  have hT := T0_lower
  have hL0 : 0 ≤ L₀ := by linarith
  obtain ⟨τ, CS, m, R, C₅, Ca, E₀, hCS, hm, hR, hC₅, hCa, hE₀, hE₀', HF⟩ := far_root hb C₀
  obtain ⟨C₆, hC₆, HN⟩ := near_root hb C₀
  obtain ⟨Cr', hCr, sr, hsr, HR⟩ := r0_near_S hb C₀
  obtain ⟨Cb, hCb, Hb⟩ := exists_alph_bound m
  obtain ⟨C₂, -, s₂, hs₂, HB⟩ := exists_nearBd hb
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : 0 ≤ R := by linarith
  set B₈ := (4*R+2)^3 with hB₈
  have hB₈0 : 0 ≤ B₈ := by positivity
  obtain ⟨ε₁, hε₁, hε₁', HF⟩ := HF (8 + 4*((C₅+C₆)*B₈)) (by positivity)
  obtain ⟨ε₂, hε₂, hε₂', HN⟩ := HN (8 + 4*((C₅+C₆)*B₈)) (by positivity)
  obtain ⟨s₁, hs₁, HF⟩ := HF (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  have HN := HN (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _)
  set c₁ := Ca*(Cb + (4.4*m+2)^3) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set C₁₃ := (C₆+Cr')*(4*(L₀+R)+2)^3 + 125*c₁^2*(4*(L₀+R+3*m+10)+2)^3 with hC₁₃
  have hC₁₃0 : 0 ≤ C₁₃ := by positivity
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁', m,
    Ca + 2*C₁₃ + 5488*(C₅+C₆), by positivity, fun η hη => ?_⟩
  obtain ⟨s₃, hs₃, HN⟩ := HN (η/(2*17576)) (by positivity)
  obtain ⟨s₄, hs₄, HA⟩ := env_small (b := b) (r := T0-1/16) (ε := min 1 (η/(2*(C₁₃+1)))) hb
    (by linarith) 1 (by positivity)
  refine ⟨max s₁ (max s₂ (max s₃ (max s₄ sr))), by positivity,
    fun s hs W A P h zF zH hF hH => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨t1, t2, t3, t4, t5⟩ := hs
  have hn := HB s t2 W A P h
  have hs1 := hn.s1
  have hs0 : 0 ≤ s := by linarith
  have hA := hn.mid0
  have hsA : 0 ≤ s*A T0 := mul_nonneg hs0 hA
  have hl := hn.low0
  -- the size of `σ`
  have hσ0 : 0 ≤ sig A s := by unfold sig; positivity
  have hσ1 : C₁₃*sig A s ≤ η/2 := by
    have h1 := HA s t4 W A P h
    rw [pow_one, le_min_iff, le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ s*A (T0-1/16) := mul_nonneg hs0 hl
    have h3 : sig A s ≤ s*A (T0-1/16) := by
      calc sig A s = (s*A (T0-1/16))*(s*A (T0-1/16)) := by unfold sig; ring
        _ ≤ (s*A (T0-1/16))*1 := mul_le_mul_of_nonneg_left h1.1 h2
        _ = _ := mul_one _
    have h4 := mul_le_mul_of_nonneg_left h3 hC₁₃0
    linarith [h1.2]
  have hBσ : (s*A T0)^2 ≤ sig A s := by
    calc (s*A T0)^2 ≤ (s*A (T0-1/16))^2 :=
          pow_le_pow_left₀ hsA (mul_le_mul_of_nonneg_left hn.mid hs0) 2
      _ = sig A s := by unfold sig; ring
  have hB2σ : A T0^2 ≤ sig A s := by
    refine le_trans (pow_le_pow_left₀ hA (le_mul_of_one_le_left hA hs1) 2) hBσ
  obtain ⟨a₀, hvar, hctx, HF⟩ := HF s t1 W A P h zF zH hF hH
  have hCle : Ca*s*A T0 ≤ (Ca + 2*C₁₃ + 5488*(C₅+C₆))*s*A T0 := by
    have : Ca ≤ Ca + 2*C₁₃ + 5488*(C₅+C₆) := by
      have : 0 ≤ 5488*(C₅+C₆) := by positivity
      linarith
    gcongr
  refine ⟨a₀, variation_mono (hvar .F) hCle, variation_mono (hvar .H) hCle,
    fun Λ Z G D r hr hcfg a φ hch => ?_⟩
  have hK₀ : 0 ≤ Ca*s*A T0 := by positivity
  have hrel : ∀ q, Relx s W A P C₀ q (zOf zF zH q) := fun q => by cases q; exacts [hF, hH]
  have key := near_config (K := 8 + 4*((C₅+C₆)*B₈)) (Cr' := Cr') (Cb := Cb) (K₀ := Ca*s*A T0)
    (η := η/(2*17576)) (σ := sig A s) (c := c₁*(s*A T0)) (Kq := fun _ => Ca*s*A T0) hcfg
    (by linarith) ((min_le_left _ _).trans hε₁') hL0 hR hn.P0 (by positivity) hC₅.le hC₆.le hCr.le
    (by positivity) hσ0 hE₀.le hE₀' hK₀ (fun q => (hvar q).coef)
    (fun q => le_rfl) (fun q k => Hb q _ _ hK₀ (hvar q).coef k) (le_of_eq (by rw [hc₁]; ring)) hctx
    (fun q => ((HR s t5 W A P h q _ (hrel q)).2).trans (mul_le_mul_of_nonneg_left hB2σ hCr.le))
    hch (HF L₀ hL0 Λ Z G D r hr hcfg) (HN s t3 W A P h zF zH hF hH L₀ Λ Z G D r hr hcfg)
  refine near_errors (C₈ := C₅+C₆) (B₈ := B₈) (C₁₃ := C₁₃) hn.P0 (Qext_nonneg Z G D)
    (Nat.cast_nonneg _) (near_wall_nonneg Z G D) hσ0 (by linarith)
    (by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 5488) (add_nonneg hC₅.le hC₆.le)]) hσ1 ?_ key
  have h1 : (c₁*(s*A T0))^2 ≤ c₁^2*sig A s := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hBσ (sq_nonneg c₁)
  have h2 : 0 ≤ (4*(L₀+R+3*m+10)+2)^3 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  rw [hC₁₃]
  linarith

end Crystal.Tail
