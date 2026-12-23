-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.NearVariation

/-! The truncated residual of a site with a labelling into a pure crystal, to first order in the
strains of the contacts. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Lin Adz Feas mem_EP)

seal B

variable {q : Cr} {z : ℝ × ℝ} {W A : ℝ → ℝ} {P K b s : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {m : ℕ}
  {Z : Set E3} {x : E3} {Ψ : Ix → E3}

/-- The numbers of contacts, labelled cells and far labels of the origin are bounded. -/
theorem exists_card : ∃ N : ℝ, 0 ≤ N ∧ ∀ q, ((fs (ctIx (off q) 0)).card : ℝ) ≤ N ∧
    ((fs (Labs (off q) MT 0)).card : ℝ) ≤ N ∧ ((fs (Labs (off q) MO 0)).card : ℝ) ≤ N ∧
    ((fs (farIx (off q) 0)).card : ℝ) ≤ N := by
  let f : Cr → ℝ := fun q => ((fs (ctIx (off q) 0)).card : ℝ)
    + (fs (Labs (off q) MT 0)).card + (fs (Labs (off q) MO 0)).card + (fs (farIx (off q) 0)).card
  have hf : ∀ q, 0 ≤ f q := fun q => by positivity
  refine ⟨f .F + f .H, add_nonneg (hf _) (hf _), fun q => ?_⟩
  have h1 : f q ≤ f .F + f .H := by cases q <;> linarith [hf .F, hf .H]
  simp only [f] at h1 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine le_trans ?_ h1 <;> linarith [
    Nat.cast_nonneg (α := ℝ) (fs (ctIx (off q) 0)).card,
    Nat.cast_nonneg (α := ℝ) (fs (Labs (off q) MT 0)).card,
    Nat.cast_nonneg (α := ℝ) (fs (Labs (off q) MO 0)).card,
    Nat.cast_nonneg (α := ℝ) (fs (farIx (off q) 0)).card]

/-- A lower bound for a sum over a set of bounded size. -/
theorem sum_lower {α : Type*} (S : Finset α) {f : α → ℝ} {c N : ℝ} (hc : 0 ≤ c)
    (hS : (S.card : ℝ) ≤ N) (hf : ∀ i ∈ S, -c ≤ f i) : -(N*c) ≤ ∑ i ∈ S, f i := by
  have h1 := Finset.card_nsmul_le_sum S f (-c) hf
  rw [nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hS hc
  linarith

/-- A lower bound for a difference of three weighted sums over a set of bounded size. -/
theorem sum_div_lower {α : Type*} (S : Finset α) {f g h : α → ℝ} {c N t : ℝ} (hc : 0 ≤ c)
    (hS : (S.card : ℝ) ≤ N) (ht : 1 ≤ t) (hf : ∀ i ∈ S, -c ≤ f i - g i - h i) :
    -(N*c) ≤ (∑ i ∈ S, f i)/t - (∑ i ∈ S, g i)/t - (∑ i ∈ S, h i)/t := by
  have h1 := sum_lower S hc hS hf
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
  rw [← sub_div, ← sub_div, le_div_iff₀ (by linarith)]
  have hN : 0 ≤ N := (Nat.cast_nonneg _).trans hS
  have h3 : N*c ≤ N*c*t := le_mul_of_one_le_right (mul_nonneg hN hc) ht
  linarith

/-- The strain of a pair of labels. -/
def strain (q : Cr) (z : ℝ × ℝ) (Ψ : Ix → E3) (k l : Ix) : ℝ := dist (Ψ k) (Ψ l) - dz q z k l

theorem strain_comm (k l : Ix) : strain q z Ψ k l = strain q z Ψ l k := by
  unfold strain; rw [dist_comm, dz_comm]

/-! ### One cell -/

section
variable {ι : Type} [Fintype ι] {lt : ι → ι → Prop} [Fintype (Ed lt)] {M : ι → ι → ℤ}
  {D : (Ed lt → ℝ) → ℝ} {c E N : ℝ} {σ : ι → Ix}

omit [Fintype ι] [Fintype (Ed lt)] in
theorem len_strain (σ : ι → Ix) (e : Ed lt) : len lt (Ψ ∘ σ) e - len lt (pt q z ∘ σ) e
    = strain q z Ψ (σ e.1.1) (σ e.1.2) := rfl

theorem len_label (hza : Adz q (1/1000) z) (hM3 : ∀ e : Ed lt, M e.1.1 e.1.2 = 3)
    (hσ : σ ∈ Labs (off q) M 0) (hE : 0 ≤ E)
    (hst : ∀ e : Ed lt, |strain q z Ψ (σ e.1.1) (σ e.1.2)| ≤ E) :
    ‖len lt (Ψ ∘ σ) - 1‖ ≤ ‖z - (1,1)‖ + E := by
  have h1 := len_pure hza lt hσ hM3
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hE)).2 fun e => ?_
  have e1 : (len lt (Ψ ∘ σ) - 1) e = (len lt (pt q z ∘ σ) - 1) e
      + strain q z Ψ (σ e.1.1) (σ e.1.2) := by
    rw [← len_strain, Pi.sub_apply, Pi.sub_apply]; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm _ e).trans h1) ?_)
  rw [Real.norm_eq_abs]
  exact hst e

/-- The remainder of a labelled cell. -/
theorem cell_remainder (hc : 0 ≤ c) (hM3 : ∀ e : Ed lt, M e.1.1 e.1.2 = 3)
    (hT : ∀ l l' : Ed lt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |D l' - D l - fderiv ℝ D l (l' - l)| ≤ c*∑ e, (l' e - l e)^2)
    (hza : Adz q (1/1000) z) (hE : 0 ≤ E) (hzρ : ‖z - (1,1)‖ + E ≤ 2*rhoC)
    (hσ : σ ∈ Labs (off q) M 0) (hst : ∀ e : Ed lt, |strain q z Ψ (σ e.1.1) (σ e.1.2)| ≤ E) :
    -(c*(Fintype.card (Ed lt)*E^2)) ≤ D (len lt (Ψ ∘ σ)) - D (len lt (pt q z ∘ σ))
      - fderiv ℝ D (len lt (pt q z ∘ σ)) fun e => strain q z Ψ (σ e.1.1) (σ e.1.2) := by
  have h1 := len_pure hza lt hσ hM3
  have h2 := len_label hza hM3 hσ hE hst
  have h3 := hT _ _ (h1.trans (by linarith)) (h2.trans hzρ)
  have h4 : len lt (Ψ ∘ σ) - len lt (pt q z ∘ σ)
      = fun e => strain q z Ψ (σ e.1.1) (σ e.1.2) := rfl
  rw [h4] at h3
  have h5 : ∑ e : Ed lt, (len lt (Ψ ∘ σ) e - len lt (pt q z ∘ σ) e)^2
      ≤ Fintype.card (Ed lt)*E^2 := by
    refine (Finset.sum_le_card_nsmul _ _ (E^2) fun e _ => ?_).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ])
    rw [len_strain, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hst e) 2
  exact (neg_le_neg (mul_le_mul_of_nonneg_left h5 hc)).trans (abs_le.1 h3).1

/-- The remainder of all labelled cells of one kind. -/
theorem cells_remainder (hc : 0 ≤ c) (hM : ∀ i j, M i j ≤ 6)
    (hM3 : ∀ e : Ed lt, M e.1.1 e.1.2 = 3) {t : ℝ}
    (hN : ((fs (Labs (off q) M 0)).card : ℝ) ≤ N) (ht : 1 ≤ t)
    (hT : ∀ l l' : Ed lt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |D l' - D l - fderiv ℝ D l (l' - l)| ≤ c*∑ e, (l' e - l e)^2)
    (hza : Adz q (1/1000) z) (hE : 0 ≤ E) (hzρ : ‖z - (1,1)‖ + E ≤ 2*rhoC) (hm : 2 ≤ m)
    (hs : ∀ e ∈ EP q 0 m, |strain q z Ψ e.1 e.2| ≤ E) :
    -(N*(c*(Fintype.card (Ed lt)*E^2)))
      ≤ (∑ σ ∈ fs (Labs (off q) M 0), D (len lt (Ψ ∘ σ)))/t
        - (∑ σ ∈ fs (Labs (off q) M 0), D (len lt (pt q z ∘ σ)))/t
        - (∑ σ ∈ fs (Labs (off q) M 0), fderiv ℝ D (len lt (pt q z ∘ σ))
            fun e => strain q z Ψ (σ e.1.1) (σ e.1.2))/t := by
  have h0 : 0 ≤ c*(Fintype.card (Ed lt)*E^2) := by positivity
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  refine sum_div_lower _ h0 hN ht fun σ hσ => ?_
  have hσ' := (mem_fs (labs_finite (isWord_off q) hM 0)).1 hσ
  have hst : ∀ e : Ed lt, |strain q z Ψ (σ e.1.1) (σ e.1.2)| ≤ E := fun e =>
    hs (σ e.1.1, σ e.1.2) (labs_EP hM hσ' hm (hM3 e))
  exact cell_remainder hc hM3 hT hza hE hzρ hσ' hst

end

/-! ### One far pair -/

theorem slope_le {C₂ : ℝ} (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂) :
    C₂*s*A (T0-1/16) ≤ C₂ := by
  have h0 := hn.low0
  have h1 : s*A (T0-1/16) ≤ s*(s*A (T0-1/16)) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith [hn.s1]) h0) hn.s1
  have h2 : s*(s*A (T0-1/16)) ≤ 1 := by
    calc _ = s^2*A (T0-1/16) := by ring
      _ ≤ 1 := hn.low
  calc _ = C₂*(s*A (T0-1/16)) := by ring
    _ ≤ C₂*1 := mul_le_mul_of_nonneg_left (h1.trans h2) hC₂
    _ = C₂ := mul_one _

/-- The remainder of a far pair whose length is known to first order. -/
theorem pair_remainder {C C₂ E d st lin : ℝ} (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂)
    (hd : T0 - 1/16 ≤ d) (hd' : T0 - 1/16 ≤ d + st) (h1 : |st| ≤ 2*(C*E))
    (h2 : |st - lin| ≤ C*E^2) :
    -(C₂*(4*C^2+C)*E^2) ≤ W0 W (d + st) - W0 W d - deriv (W0 W) d*lin := by
  have h6 := (abs_le.1 (hn.tay _ hd _ hd')).1
  rw [add_sub_cancel_left] at h6
  have h10 : st^2 ≤ (2*(C*E))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h11 : C₂*(s^2*A (T0-1/16))*st^2 ≤ C₂*1*(2*(C*E))^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn.low hC₂) h10 (sq_nonneg _) (by linarith)
  have h12 : |deriv (W0 W) d*(st - lin)| ≤ C₂*(C*E^2) := by
    rw [abs_mul]
    exact mul_le_mul ((hn.d1' _ hd).trans (slope_le hn hC₂)) h2 (abs_nonneg _) hC₂
  have h15 := (abs_le.1 h12).1
  rw [mul_sub] at h15
  have h16 : C₂*1*(2*(C*E))^2 + C₂*(C*E^2) = C₂*(4*C^2+C)*E^2 := by ring
  linarith

/-! ### The expansion -/

/-- The remainder of all far pairs. -/
theorem pairs_remainder {C C₂ E N : ℝ} (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C)
    (hz : ‖z - (1,1)‖ ≤ 1/2000) (n4 : ((fs (farIx (off q) 0)).card : ℝ) ≤ N)
    (hE2 : C*E ≤ 1/200)
    (hdis : ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y| ≤ 2*(C*E))
    (hexp : ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y - ∑ e ∈ EP q 0 m,
      β 0 y e.1 e.2*strain q z Ψ e.1 e.2| ≤ C*E^2) :
    -(N*(C₂*(4*C^2+C)*E^2)) ≤ ∑ y ∈ fs (farIx (off q) 0), W0 W (dist (Ψ 0) (Ψ y))
      - ∑ y ∈ fs (farIx (off q) 0), W0 W (dist (pt q z 0) (pt q z y))
      - ∑ y ∈ fs (farIx (off q) 0), deriv (W0 W) (dz q z 0 y)
          *∑ e ∈ EP q 0 m, β 0 y e.1 e.2*strain q z Ψ e.1 e.2 := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_lower _ (by positivity) n4 fun y hy => ?_
  rw [mem_fs (farIx_finite (isWord_off q) 0)] at hy
  have h1 := far_lower (q := q) (by linarith : ‖z - (1,1)‖ ≤ 1/10) hy
  have hT0 := T0_upper
  have hT1 := T0_lower
  have h0 : T0*‖z - (1,1)‖ ≤ 2*(1/2000) :=
    mul_le_mul (by linarith) hz (norm_nonneg _) (by norm_num)
  have h2 : T0 - 1/100 ≤ dz q z 0 y := by linarith
  have h3 := hdis y hy
  have h3' := abs_le.1 h3
  have h4 : dist (Ψ 0) (Ψ y) = dz q z 0 y + strain q z Ψ 0 y := by unfold strain; ring
  rw [h4]
  exact pair_remainder hn hC₂ (by linarith) (by linarith [h3'.1]) h3 (hexp y hy)

/-- The energies of the contacts, up to the quadratic gain. -/
theorem contacts_remainder
    (hcoe : ∀ k, dsq3 q 0 k = 3 → K*(1+P)*strain q z Ψ 0 k^2 ≤ W (dist (Ψ 0) (Ψ k))
      - W (dz q z 0 k) - deriv W (dz q z 0 k)*strain q z Ψ 0 k) :
    K*(1+P)*∑ k ∈ fs (ctIx (off q) 0), strain q z Ψ 0 k^2
      ≤ ∑ k ∈ fs (ctIx (off q) 0), FF W (dist (Ψ 0) (Ψ k))
        - ∑ k ∈ fs (ctIx (off q) 0), FF W (dist (pt q z 0) (pt q z k))
        - ∑ k ∈ fs (ctIx (off q) 0), (deriv W (dz q z 0 k) - deriv W 1)*strain q z Ψ 0 k := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mem_fs (ctIx_finite (isWord_off q) 0)] at hk
  have h1 := hcoe k (by rw [dsq3_eq_q3]; exact hk)
  refine h1.trans (le_of_eq ?_)
  simp only [FF, strain, dz]
  ring

/-- The truncated residual of a site with a labelling into a pure crystal is at least that of the
pure crystal, plus the first variation in the strains of the contacts, plus a positive multiple of
the squared strains at the site, up to an error of second order that does not depend on this
multiple. -/
theorem far_expand {ε N C C₂ C₃ E : ℝ} (hΨ : Chart Z x 5 ε (off q) Ψ) (hε : ε ≤ 1/50)
    (hε' : ε ≤ rhoC) (hz : ‖z - (1,1)‖ ≤ 1/2000) (hz' : ‖z - (1,1)‖ ≤ rhoC/50)
    (hza : Adz q (1/1000) z) (hm : 2 ≤ m) (hN : 0 ≤ N)
    (n2 : ((fs (Labs (off q) MT 0)).card : ℝ) ≤ N) (n3 : ((fs (Labs (off q) MO 0)).card : ℝ) ≤ N)
    (n4 : ((fs (farIx (off q) 0)).card : ℝ) ≤ N) (hn : NearBd C₂ s W A P) (hC : 0 ≤ C)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hT : ∀ l l' : Ed tetLt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |DT P l' - DT P l - fderiv ℝ (DT P) l (l' - l)|
        ≤ C₃*(P + s^2*A (13/10))*∑ e, (l' e - l e)^2)
    (hO : ∀ l l' : Ed octLt → ℝ, ‖l - 1‖ ≤ 2*rhoC → ‖l' - 1‖ ≤ 2*rhoC →
      |DO W P l' - DO W P l - fderiv ℝ (DO W P) l (l' - l)|
        ≤ C₃*(P + s^2*A (13/10))*∑ e, (l' e - l e)^2)
    (hE : 0 ≤ E) (hE1 : E ≤ rhoC/2) (hE2 : C*E ≤ 1/200)
    (hs : ∀ e ∈ EP q 0 m, |strain q z Ψ e.1 e.2| ≤ E)
    (hcoe : ∀ k, dsq3 q 0 k = 3 → K*(1+P)*strain q z Ψ 0 k^2 ≤ W (dist (Ψ 0) (Ψ k))
      - W (dz q z 0 k) - deriv W (dz q z 0 k)*strain q z Ψ 0 k)
    (hdis : ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y| ≤ 2*(C*E))
    (hexp : ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y - ∑ e ∈ EP q 0 m,
      β 0 y e.1 e.2*strain q z Ψ e.1 e.2| ≤ C*E^2) :
    ∑ e ∈ EP q 0 m, aNear W P q z β 0 e.1 e.2*strain q z Ψ e.1 e.2
      + K/2*(1+P)*∑ k ∈ fs (ctIx (off q) 0), strain q z Ψ 0 k^2
      - N*(C₃*(Fintype.card (Ed tetLt) + Fintype.card (Ed octLt)) + C₂*(4*C^2+C))*(1+P)*E^2
      ≤ Res0 W P Z x - r0 W P q z := by
  have hP := hn.P0
  have hom : P + s^2*A (13/10) ≤ 1 + P := by linarith [hn.om]
  have hom0 : 0 ≤ P + s^2*A (13/10) := add_nonneg hn.P0 hn.om0
  rw [hΨ.res0_labels le_rfl hε hε' W P, r0_labels le_rfl (by linarith) (by linarith) W P,
    sum_aNear hm (strain_comm (q := q) (z := z) (Ψ := Ψ)) 0]
  have b1 := contacts_remainder hcoe
  have hsy : ∀ {ι : Type} [Fintype ι] (M : ι → ι → ℤ), (1:ℝ) ≤ symN M := fun M => by
    exact_mod_cast symN_pos M
  have hc : 0 ≤ C₃*(P + s^2*A (13/10)) := mul_nonneg hC₃ hom0
  have b2 := cells_remainder (t := 4*symN MT) hc MT_le (fun e => (tet_edge e).1) n2
    (by linarith [hsy MT]) hT hza hE (by linarith) hm hs
  have b3 := cells_remainder (t := 6*symN MO) hc MO_le (fun e => (oct_edge e).1) n3
    (by linarith [hsy MO]) hO hza hE (by linarith) hm hs
  have b4 := pairs_remainder hn hC₂ hC hz n4 hE2 hdis hexp
  -- the errors
  have g1 : ∀ n : ℕ, N*(C₃*(P + s^2*A (13/10))*(n*E^2)) ≤ N*(C₃*n)*(1+P)*E^2 := fun n => by
    calc _ = N*C₃*n*E^2*(P + s^2*A (13/10)) := by ring
      _ ≤ N*C₃*n*E^2*(1 + P) := mul_le_mul_of_nonneg_left hom (by positivity)
      _ = _ := by ring
  have g2 : N*(C₂*(4*C^2+C)*E^2) ≤ N*(C₂*(4*C^2+C))*(1+P)*E^2 := by
    calc _ = N*(C₂*(4*C^2+C))*E^2*1 := by ring
      _ ≤ N*(C₂*(4*C^2+C))*E^2*(1+P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have g3 : 0 ≤ N*(C₂*(4*C^2+C))*(1+P)*E^2 := by positivity
  have g4 := g1 (Fintype.card (Ed tetLt))
  have g5 := g1 (Fintype.card (Ed octLt))
  have g6 : N*(C₃*(Fintype.card (Ed tetLt) + Fintype.card (Ed octLt)) + C₂*(4*C^2+C))*(1+P)*E^2
      = N*(C₃*Fintype.card (Ed tetLt))*(1+P)*E^2 + N*(C₃*Fintype.card (Ed octLt))*(1+P)*E^2
        + N*(C₂*(4*C^2+C))*(1+P)*E^2 := by ring
  rw [g6]
  unfold labRes
  linarith

end Crystal.Tail
