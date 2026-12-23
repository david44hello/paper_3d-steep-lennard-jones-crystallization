-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.FarRoot
public import Crystal.Tail.ChartRigidity

/-! The truncated residual at an arbitrary regular site, compared with the ideal site sum. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular

variable {a : ℤ → ℤ} {W A : ℝ → ℝ} {P K b s : ℝ} {Z G : Set E3} {x y : E3} {φ : Ix → E3}
  {L₀ zF r ε : ℝ} {zH : ℝ × ℝ} {Λ : AddSubgroup E3} {D : Finset E3}

/-! ### Numbers of labels, uniformly in the stacking -/

theorem card_eq_ncard {α : Type*} {s : Set α} (h : s.Finite) : (fs s).card = s.ncard := by
  rw [fs, dite_eq_left h, ← ncard_eq_toFinset_card s h]

/-- The number of labelled copies of a model is the number of cells times the number of
symmetries. -/
theorem card_labs {ι : Type*} [Fintype ι] {M : ι → ι → ℤ} (ha : IsWord a)
    (hM6 : ∀ i j, M i j ≤ 6) (hM0 : ∀ i j, M i j = 0 → i = j) {C : Set (Finset Ix)}
    (hC : ∀ T, T ∈ C ↔ ∃ σ ∈ Labs a M 0, Finset.univ.image σ = T) (hf : C.Finite) :
    ((fs (Labs a M 0)).card : ℝ) = C.ncard*symN M := by
  have h1 := sum_labs ha hM6 hM0 hC fun _ => 1
  have hN : (symN M : ℝ) ≠ 0 := by exact_mod_cast (symN_pos M).ne'
  rw [sum_fs hf, Finset.sum_const, Finset.sum_const, card_eq_ncard hf, eq_div_iff hN] at h1
  simpa using h1.symm

theorem card_tets (ha : IsWord a) : ((fs (Labs a MT 0)).card : ℝ) = 8*symN MT := by
  rw [card_labs ha MT_le MT_zero tet_labs (tets_finite ha 0), (ideal_tet ha 0).1]; norm_num

theorem card_octs (ha : IsWord a) : ((fs (Labs a MO 0)).card : ℝ) = 6*symN MO := by
  rw [card_labs ha MO_le MO_zero (oct_labs ha) (octs_finite ha 0), (ideal_oct ha 0).1]; norm_num

theorem card_far (ha : IsWord a) : ((fs (farIx a 0)).card : ℝ) ≤ 2744 := by
  have hinj := bar_one_injective ha
  have hsep : (range (bar a (1,1))).Pairwise fun x y => 0.99 ≤ dist x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne
    have h1 := bar_dist_sq_one a i k
    have h2 : 3 ≤ q3 a i k := by
      by_contra hc
      rcases table ha (show q3 a i k < 9 by omega) with e | e | e | e
      · exact hne (by rw [e.2])
      all_goals omega
    have h3 : (3:ℝ) ≤ q3 a i k := by exact_mod_cast h2
    nlinarith [dist_nonneg (x := bar a (1,1) i) (y := bar a (1,1) k)]
  have h1 := ball_count hsep (bar a (1,1) 0) (by norm_num : (0:ℝ) ≤ 3)
  rw [card_eq_ncard (farIx_finite ha 0)]
  have h2 : (farIx a 0).ncard ≤ (range (bar a (1,1)) ∩ closedBall (bar a (1,1) 0) 3).ncard := by
    refine ncard_le_ncard_of_injOn (bar a (1,1)) (fun k hk => ⟨mem_range_self k, ?_⟩)
      hinj.injOn h1.1
    rw [mem_closedBall, dist_comm]
    refine (dq_le_iff a 0 k (by norm_num)).2 ?_
    have : (q3 a 0 k : ℝ) ≤ 27 := by exact_mod_cast hk.2
    linarith
  calc ((farIx a 0).ncard : ℝ) ≤ _ := by exact_mod_cast h2
    _ ≤ (4*3+2)^3 := h1.2
    _ = 2744 := by norm_num

/-! ### Strains of contacts between exceptional sites -/

/-- The squared length errors of the contacts from an exceptional site to exceptional sites in a
common cell with a regular site. -/
def extSq (Z G : Set E3) (y : E3) : ℝ :=
  if y ∈ G then 0 else ∑ᶠ y' ∈ {y' | Ct Z y y' ∧ y' ∉ G ∧
    ∃ S, (isTet Z S ∨ isOct Z S) ∧ y ∈ S ∧ y' ∈ S ∧ ∃ w ∈ S, w ∈ G}, (dist y y' - 1)^2

theorem extSq_nonneg (y : E3) : 0 ≤ extSq Z G y := by
  unfold extSq
  split_ifs
  · exact le_rfl
  · exact finsum_nonneg fun _ => finsum_nonneg fun _ => sq_nonneg _

/-- The squared length errors of the external contacts near a site. -/
def ballExt (Z G : Set E3) (x : E3) : ℝ := ∑ᶠ y ∈ Z ∩ closedBall x 3, extSq Z G y

theorem ballExt_nonneg (x : E3) : 0 ≤ ballExt Z G x :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => extSq_nonneg _

theorem ext_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {y y' : E3} {S : Finset E3}
    (hS : isTet Z S ∨ isOct Z S) (hy : y ∈ S) (hy' : y' ∈ S) (hw : ∃ w ∈ S, w ∈ G)
    (hc : Ct Z y y') (h1 : y ∉ G) (h2 : y' ∉ G) (hd : dist y x ≤ 3) :
    (dist y y' - 1)^2 ≤ ballExt Z G x := by
  have hf : {y' | Ct Z y y' ∧ y' ∉ G ∧
      ∃ S, (isTet Z S ∨ isOct Z S) ∧ y ∈ S ∧ y' ∈ S ∧ ∃ w ∈ S, w ∈ G}.Finite :=
    (contact_count hZ y).1.subset fun _ h => h.1
  have h3 : (dist y y' - 1)^2 ≤ extSq Z G y := by
    unfold extSq
    rw [ite_eq_right h1, finsum_mem_eq_finite_toFinset_sum _ hf]
    exact Finset.single_le_sum (f := fun y' => (dist y y' - 1)^2) (fun _ _ => sq_nonneg _)
      (hf.mem_toFinset.2 ⟨hc, h2, S, hS, hy, hy', hw⟩)
  exact h3.trans (le_ball_sum hZ extSq_nonneg (by norm_num) hc.1 hd)

/-! ### The length errors at the edges near a regular site -/

/-- An exceptional site lies within distance `6`. -/
def NearExt (Z G : Set E3) (x : E3) : Prop := ∃ w ∈ Z \ G, dist x w ≤ 6

/-- The length errors of the contacts near a site in terms of the strains, of the error of the
reference lengths and of the presence of exceptional sites. -/
theorem edge_error (h : Chart Z x r ε a φ) (hr : 6 ≤ r) (hε : ε ≤ 1/100)
    (hcfg : Cfg Λ Z G D r ε) {t : ℝ} (hF : |zF - 1| ≤ t) (hH : ‖zH - (1,1)‖ ≤ t) {k l : Ix}
    (hk : (q3 a 0 k : ℝ) ≤ 3*5.7^2) (hl : (q3 a 0 l : ℝ) ≤ 3*5.7^2) (hkl : q3 a k l = 3) :
    (tG Z G (φ k) (φ l) ∧ |dist (φ k) (φ l) - 1| ≤ √(ballStrain Z G L₀ zF zH 6 x) + t) ∨
      (φ k ∉ G ∧ φ l ∉ G ∧ NearExt Z G x ∧ |dist (φ k) (φ l) - 1| ≤ 1/50) := by
  have hk' : (q3 a 0 k : ℝ) ≤ 3*r^2 := by nlinarith
  have hl' : (q3 a 0 l : ℝ) ≤ 3*r^2 := by nlinarith
  have hc : Ct Z (φ k) (φ l) := (h.contact_iff (by linarith) hk' hl').2 hkl
  have hd : dist (φ k) x ≤ 6 := (h.dist_base_le (by linarith) (by linarith) (by norm_num)
    (by linarith) hk).trans (by norm_num)
  by_cases ht : φ k ∈ G ∨ φ l ∈ G
  · refine Or.inl ⟨⟨hc, ht⟩, ?_⟩
    have h1 := Real.abs_le_sqrt (dd_sq_le_ball (L₀ := L₀) (zF := zF) (zH := zH) hcfg
      (by norm_num : (0:ℝ) ≤ 6) ⟨hc, ht⟩ hd)
    have h2 := refLen_near (Z := Z) (G := G) (L₀ := L₀) hF hH (φ k) (φ l)
    have e : dist (φ k) (φ l) - 1 = dd Z G L₀ zF zH (φ k) (φ l)
        + (refLen Z G L₀ zF zH (φ k) (φ l) - 1) := by unfold dd; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · push Not at ht
    refine Or.inr ⟨ht.1, ht.2, ⟨φ k, ⟨hc.1, ht.1⟩, by rwa [dist_comm]⟩, ?_⟩
    obtain ⟨g, hg⟩ := h.near
    have h2 := hg k hk'
    have h3 := hg l hl'
    have h4 := dist_dist_dist_le (g (φ k)) (g (φ l)) (bar a (1,1) k) (bar a (1,1) l)
    rw [g.dist_eq, Real.dist_eq] at h4
    have h5 : dist (bar a (1,1) k) (bar a (1,1) l) = 1 := dq_contact hkl
    rw [h5] at h4
    linarith

/-! ### Contacts -/

/-- The energies of the contacts of a regular site. -/
theorem near_contacts (hcfg : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hε : ε ≤ 1/50) (hx : x ∈ G)
    {t δ : ℝ} (hK : 0 ≤ K) (hP : 0 ≤ P) (hF : |zF - 1| ≤ t) (hH : ‖zH - (1,1)‖ ≤ t)
    (hδ : 2*ε ≤ δ) (hcoe : ∀ d : ℝ, |d| ≤ δ → 2*K*(1+P)*d^2 ≤ W (1+d) - W 1 - deriv W 1*d) :
    K*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2 - 250*(K*(1+P)*t^2)
      ≤ ∑ᶠ y ∈ {y | Ct Z x y}, FF W (dist x y) := by
  obtain ⟨hf, hc⟩ := contact_count hcfg.sep x
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have hc' : (hf.toFinset.card : ℝ) ≤ 125 := by
    rw [← ncard_eq_toFinset_card _ hf]; exact_mod_cast hc
  have hKP : 0 ≤ K*(1+P) := by positivity
  have h1 := sum_lower hf.toFinset (N := 125) (c := 2*(K*(1+P)*t^2))
    (f := fun y => FF W (dist x y) - K*(1+P)*dd Z G L₀ zF zH x y^2) (by positivity) hc'
    fun y hy => by
      have hct : Ct Z x y := hf.mem_toFinset.1 hy
      have h2 := contact_len hcfg hr hε ⟨hct, Or.inl hx⟩
      have h3 := hcoe (dist x y - 1) (h2.trans hδ)
      rw [add_sub_cancel] at h3
      have h4 := refLen_near (Z := Z) (G := G) (L₀ := L₀) hF hH x y
      have h5 : (refLen Z G L₀ zF zH x y - 1)^2 ≤ t^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      have h6 : dd Z G L₀ zF zH x y^2 ≤ 2*(dist x y - 1)^2 + 2*t^2 := by
        have e : dd Z G L₀ zF zH x y = (dist x y - 1) - (refLen Z G L₀ zF zH x y - 1) := by
          unfold dd; ring
        rw [e]
        nlinarith [sq_nonneg ((dist x y - 1) + (refLen Z G L₀ zF zH x y - 1))]
      have h7 := mul_le_mul_of_nonneg_left h6 hKP
      change _ ≤ (W (dist x y) - W 1 - deriv W 1*(dist x y - 1)) - _
      linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  linarith

/-! ### Cells -/

/-- The energies of the cells of one kind at a regular site. -/
theorem near_cells {ι : Type} [Fintype ι] {lt : ι → ι → Prop} [Fintype (Ed lt)] {M : ι → ι → ℤ}
    {F : (Ed lt → ℝ) → ℝ} {c V T n : ℝ} (ha : IsWord a) (hM : ∀ i j, M i j ≤ 6)
    (hV : 0 ≤ V) (hT : 0 < T) (hn : ((fs (Labs a M 0)).card : ℝ) = n*T)
    (hF : ∀ l : Ed lt → ℝ, ‖l - 1‖ ≤ 2*rhoC → -(c*∑ e, (l e - 1)^2) ≤ F l)
    (hnear : ∀ σ ∈ Labs a M 0, ‖len lt (φ ∘ σ) - 1‖ ≤ 2*rhoC)
    (hed : ∀ σ ∈ Labs a M 0, ∀ e : Ed lt, c*(dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2 ≤ V) :
    -(n*(Fintype.card (Ed lt)*V)) ≤ (∑ σ ∈ fs (Labs a M 0), F (len lt (φ ∘ σ)))/T := by
  have h1 := sum_lower (fs (Labs a M 0)) (N := n*T) (c := Fintype.card (Ed lt)*V)
    (f := fun σ => F (len lt (φ ∘ σ))) (by positivity) hn.le fun σ hσ => by
      have hσ' := (mem_fs (labs_finite ha hM 0)).1 hσ
      refine le_trans (neg_le_neg ?_) (hF _ (hnear σ hσ'))
      rw [Finset.mul_sum]
      refine (Finset.sum_le_card_nsmul _ _ V fun e _ => hed σ hσ' e).trans_eq ?_
      rw [nsmul_eq_mul, Finset.card_univ]
  rw [le_div_iff₀ hT]
  linarith

/-! ### Remaining pairs -/

/-- The remaining pairs at the centre of a chart, compared with the ideal stacking. -/
theorem near_pairs {C₂ C E : ℝ} (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50)
    (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hrig : ∀ k, (q3 a 0 k : ℝ) ≤ 3*3^2 → |dist (φ 0) (φ k) - dq a 0 k| ≤ C*E) :
    -(2744*(C₂*s*A (T0-1/16)*(C*E))) ≤ ∑ k ∈ fs (farIx a 0), W0 W (dist (φ 0) (φ k))
      - ∑ k ∈ fs (farIx a 0), W0 W (dq a 0 k) := by
  rw [← Finset.sum_sub_distrib]
  have hs := hn.s1
  have hA := hn.low0
  refine sum_lower _ (by positivity) (card_far h.word) fun k hk => ?_
  rw [mem_fs (farIx_finite h.word 0)] at hk
  have h1 : (q3 a 0 k : ℝ) ≤ 27 := by exact_mod_cast hk.2
  have h2 : (8:ℝ) ≤ q3 a 0 k := by exact_mod_cast hk.1
  have h3 : T0 ≤ dq a 0 k := by
    refine le_of_sq_le_sq ?_ (dq_nonneg _ _ _)
    rw [T0_sq, dq_sq]; linarith
  have h4 := (abs_le.1 (h.abs_dist_sub_le hε (base_dom (ρ := r)) (far_dom hr hk))).1
  have h5 := hn.lip (dq a 0 k) (by linarith) (dist (φ 0) (φ k)) (by linarith)
  have h6 := hrig k (by linarith)
  have h7 : C₂*s*A (T0-1/16)*|dist (φ 0) (φ k) - dq a 0 k| ≤ C₂*s*A (T0-1/16)*(C*E) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  exact (abs_le.1 (h5.trans h7)).1

/-! ### All parts together -/

/-- `1` if an exceptional site lies within distance `6`, and `0` otherwise. -/
def extInd (Z G : Set E3) (x : E3) : ℝ := if NearExt Z G x then 1 else 0

theorem extInd_nonneg (x : E3) : 0 ≤ extInd Z G x := by unfold extInd; split_ifs <;> norm_num

/-- The errors of the edges of a labelled cell at a regular site. -/
theorem cell_edges {ι : Type} [Fintype ι] {lt : ι → ι → Prop} [Fintype (Ed lt)] {M : ι → ι → ℤ}
    {c ω t : ℝ} (h : Chart Z x r ε a φ) (hr : 6 ≤ r) (hε : ε ≤ 1/100) (hρ : ε ≤ rhoC)
    (hcfg : Cfg Λ Z G D r ε) (hx : x ∈ G) (hF : |zF - 1| ≤ t) (hH : ‖zH - (1,1)‖ ≤ t)
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hω : 0 ≤ ω) (hM : ∀ i j, M i j ≤ 6)
    (hM3 : ∀ e : Ed lt, M e.1.1 e.1.2 = 3) {σ : ι → Ix} (hσ : σ ∈ Labs a M 0)
    (hcell : isTet Z ((Finset.univ.image σ).image φ) ∨ isOct Z ((Finset.univ.image σ).image φ)) :
    ‖len lt (φ ∘ σ) - 1‖ ≤ 2*rhoC ∧
      ∀ e : Ed lt, c*(P+ω)*(dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2
        ≤ c*((P+ω)*(2*ballStrain Z G L₀ zF zH 6 x + 2*t^2) + P*ballExt Z G x
          + ω*extInd Z G x) := by
  have hdom : ∀ i, (q3 a 0 (σ i) : ℝ) ≤ 6 := fun i => by exact_mod_cast labs_le hM hσ i
  have hS0 : 0 ≤ ballStrain Z G L₀ zF zH 6 x := ball_strain_nonneg x
  have hX0 := ballExt_nonneg (Z := Z) (G := G) x
  have hI0 := extInd_nonneg (Z := Z) (G := G) x
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by linarith [rhoC_pos])).2 fun e => ?_
    obtain ⟨g, hg⟩ := h.near
    have h2 := hg (σ e.1.1) (by nlinarith [hdom e.1.1])
    have h3 := hg (σ e.1.2) (by nlinarith [hdom e.1.2])
    have h4 := dist_dist_dist_le (g (φ (σ e.1.1))) (g (φ (σ e.1.2))) (bar a (1,1) (σ e.1.1))
      (bar a (1,1) (σ e.1.2))
    have h5 : dist (bar a (1,1) (σ e.1.1)) (bar a (1,1) (σ e.1.2)) = 1 :=
      dq_contact (by rw [hσ.1, hM3 e])
    rw [g.dist_eq, h5, Real.dist_eq] at h4
    rw [Real.norm_eq_abs]
    exact h4.trans (by linarith)
  · intro e
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hPω : 0 ≤ P + ω := by linarith
    set S := ballStrain Z G L₀ zF zH 6 x
    rcases edge_error (L₀ := L₀) h hr hε hcfg hF hH (k := σ e.1.1) (l := σ e.1.2)
      (by linarith [hdom e.1.1]) (by linarith [hdom e.1.2]) (by rw [hσ.1, hM3 e])
      with ⟨-, h1⟩ | ⟨h1, h2, h3, h4⟩
    · have ht : 0 ≤ t := (abs_nonneg _).trans hF
      have h5 : (dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2 ≤ 2*S + 2*t^2 := by
        have h6 : (dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2 ≤ (√S + t)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h7 := Real.sq_sqrt hS0
        nlinarith [sq_nonneg (√S - t)]
      have h6 := mul_le_mul_of_nonneg_left h5 hPω
      have h7 := mul_nonneg hP hX0
      have h8 := mul_nonneg hω hI0
      linarith
    · have hmem : ∀ i, φ (σ i) ∈ (Finset.univ.image σ).image φ := fun i =>
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨i₀, hi₀⟩ := hσ.2
      have hx' : x ∈ (Finset.univ.image σ).image φ := by
        have := hmem i₀
        rwa [hi₀, h.base] at this
      have hct : Ct Z (φ (σ e.1.1)) (φ (σ e.1.2)) :=
        (h.contact_iff (by linarith) (by nlinarith [hdom e.1.1]) (by nlinarith [hdom e.1.2])).2
          (by rw [hσ.1, hM3 e])
      have hd : dist (φ (σ e.1.1)) x ≤ 3 :=
        (h.dist_base_le (by linarith) (by linarith) (ρ := 2) (by norm_num) (by linarith)
          (by linarith [hdom e.1.1])).trans (by norm_num)
      have h5 := ext_le hcfg.sep hcell (hmem _) (hmem _) ⟨x, hx', hx⟩ hct h1 h2 hd
      have h6 : (dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2 ≤ 1 := by
        have : (dist (φ (σ e.1.1)) (φ (σ e.1.2)) - 1)^2 ≤ (1/50)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        linarith
      have h7 : extInd Z G x = 1 := ite_eq_left h3
      have h8 := mul_le_mul_of_nonneg_left h5 hP
      have h9 := mul_le_mul_of_nonneg_left h6 hω
      have h10 : 0 ≤ (P+ω)*(2*S + 2*t^2) := by positivity
      rw [h7]
      linarith

/-- The parts of the truncated residual at a regular site, before the errors are sorted. -/
theorem near_parts {C C₂ C₃ t δ : ℝ} (h : Chart Z x r ε a φ) (hr : 6 ≤ r) (hε : ε ≤ 1/100)
    (hρ : ε ≤ rhoC) (hcfg : Cfg Λ Z G D r ε) (hx : x ∈ G) (hF : |zF - 1| ≤ t)
    (hH : ‖zH - (1,1)‖ ≤ t) (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hC₃ : 0 ≤ C₃)
    (hK : 0 ≤ K) (hδ : 2*ε ≤ δ)
    (hcoe : ∀ d : ℝ, |d| ≤ δ → 2*K*(1+P)*d^2 ≤ W (1+d) - W 1 - deriv W 1*d)
    (hT : ∀ l : Ed tetLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      -(C₃*(P + s^2*A (13/10))*∑ e, (l e - 1)^2) ≤ DT P l)
    (hO : ∀ l : Ed octLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      -(C₃*(P + s^2*A (13/10))*∑ e, (l e - 1)^2) ≤ DO W P l)
    (hrig : ∀ E ≥ 0, (∀ k l, (q3 a 0 k : ℝ) ≤ 3*5.7^2 → (q3 a 0 l : ℝ) ≤ 3*5.7^2 → q3 a k l = 3 →
        |dist (φ k) (φ l) - 1| ≤ E) →
      ∀ k, (q3 a 0 k : ℝ) ≤ 3*3^2 → |dist (φ 0) (φ k) - dq a 0 k| ≤ C*E) :
    K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2 - 125*(K*(1+P)*t^2)
      - (2*Fintype.card (Ed tetLt) + Fintype.card (Ed octLt))
          *(C₃*((P + s^2*A (13/10))*(2*ballStrain Z G L₀ zF zH 6 x + 2*t^2) + P*ballExt Z G x
            + s^2*A (13/10)*extInd Z G x))
      - 1372*(C₂*s*A (T0-1/16)*(C*(√(ballStrain Z G L₀ zF zH 6 x) + t + extInd Z G x)))
      ≤ Res0 W P Z x - Sid W a 0 := by
  have ha := h.word
  have ht : 0 ≤ t := (abs_nonneg _).trans hF
  have hI0 := extInd_nonneg (Z := Z) (G := G) x
  have hS0 : 0 ≤ ballStrain Z G L₀ zF zH 6 x := ball_strain_nonneg x
  have hX0 := ballExt_nonneg (Z := Z) (G := G) x
  have hP := hn.P0
  have hω := hn.om0
  have b1 := near_contacts (L₀ := L₀) hcfg (by linarith) (by linarith) hx hK hP hF hH hδ hcoe
  set V := C₃*((P + s^2*A (13/10))*(2*ballStrain Z G L₀ zF zH 6 x + 2*t^2) + P*ballExt Z G x
    + s^2*A (13/10)*extInd Z G x) with hV
  have hV0 : 0 ≤ V := by
    have h1 : 0 ≤ P + s^2*A (13/10) := by linarith
    positivity
  have hc : 0 ≤ C₃*(P + s^2*A (13/10)) := mul_nonneg hC₃ (by linarith)
  have cT : ∀ σ ∈ Labs a MT 0, _ := fun σ hσ => cell_edges (L₀ := L₀) (lt := tetLt) h hr hε hρ hcfg
    hx hF hH hC₃ hP hω MT_le (fun e => (tet_edge e).1) hσ (Or.inl
      ((h.isTet_image (by linarith) fun k hk => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
        exact labs_dom (by linarith) MT_le hσ i).2 ((tet_labs _).2 ⟨σ, hσ, rfl⟩).1))
  have cO : ∀ σ ∈ Labs a MO 0, _ := fun σ hσ => cell_edges (L₀ := L₀) (lt := octLt) h hr hε hρ hcfg
    hx hF hH hC₃ hP hω MO_le (fun e => (oct_edge e).1) hσ (Or.inr
      ((h.isOct_image (by linarith) fun k hk => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
        exact labs_dom (by linarith) MO_le hσ i).2 ((oct_labs ha _).2 ⟨σ, hσ, rfl⟩).1))
  have hNT : (0:ℝ) < symN MT := by exact_mod_cast symN_pos MT
  have hNO : (0:ℝ) < symN MO := by exact_mod_cast symN_pos MO
  have b2 := near_cells (φ := φ) (F := DT P) (n := 2) (T := 4*symN MT) ha MT_le hV0
    (by positivity) (by rw [card_tets ha]; ring) hT (fun σ hσ => (cT σ hσ).1)
    fun σ hσ => (cT σ hσ).2
  have b3 := near_cells (φ := φ) (F := DO W P) (n := 1) (T := 6*symN MO) ha MO_le hV0
    (by positivity) (by rw [card_octs ha]; ring) hO (fun σ hσ => (cO σ hσ).1)
    fun σ hσ => (cO σ hσ).2
  have hE0 : 0 ≤ √(ballStrain Z G L₀ zF zH 6 x) + t + extInd Z G x := by positivity
  have b4 := near_pairs h (by linarith) (by linarith) hn hC₂ hC hE0 (hrig _ hE0
    fun k l hk hl hkl => by
      rcases edge_error (L₀ := L₀) h hr hε hcfg hF hH hk hl hkl with ⟨-, h1⟩ | ⟨-, -, h3, h4⟩
      · linarith
      · have h5 : extInd Z G x = 1 := ite_eq_left h3
        rw [h5]
        linarith [Real.sqrt_nonneg (ballStrain Z G L₀ zF zH 6 x)])
  rw [h.res0_labels (by linarith) (by linarith) hρ W P, Sid_eq_far, sum_fs (farIx_finite ha 0)]
  unfold labRes
  have b5 : ∑ᶠ y ∈ {y | Ct Z x y}, FF W (dist x y)
      = ∑ k ∈ fs (ctIx a 0), FF W (dist (φ 0) (φ k)) := by
    rw [h.contact_part (by linarith) (by linarith) fun y => FF W (dist x y),
      sum_fs (ctIx_finite ha 0), h.base]
  rw [b5] at b1
  linarith

/-! ### Sorting of the errors -/

/-- The errors in terms of the squared strains, the external contacts and `σ = s² A₋²`. -/
theorem near_arith {S X I t c₀ B L ω C₂ C₈ C₉ η σ : ℝ} (hs : 1 ≤ s) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (hI : 0 ≤ I) (hP : 0 ≤ P) (hPs : P ≤ C₂*s) (hω1 : ω ≤ 1) (hC₂ : 0 ≤ C₂)
    (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B) (hBL : B ≤ L) (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hK : 0 ≤ K)
    (ht : t = c₀*B/s) (hσ : σ = s^2*L^2) (hsK : 125*K*((1+C₂)*c₀^2) ≤ s)
    (h1 : C₉*ω ≤ η/2) (h2 : C₈*(s*L) ≤ η/2) :
    125*(K*(1+P)*t^2) + C₉*((P+ω)*(2*S + 2*t^2) + P*X + ω*I) + C₈*(s*L)*(√S + t + I)
      ≤ (3*C₉ + 2 + C₈^2 + C₈*c₀ + 2*C₉*((1+C₂)*c₀^2))*((1+P)*S + P*X + σ) + η*I := by
  have hs0 : 0 < s := by linarith
  have hL : 0 ≤ L := hB.trans hBL
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hBL2 : B^2 ≤ L^2 := pow_le_pow_left₀ hB hBL 2
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
  have hLσ : L^2 ≤ σ := by rw [hσ]; exact le_mul_of_one_le_left (sq_nonneg L) hs2
  set c₁ := (1+C₂)*c₀^2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  -- the error of the reference lengths
  have f1 : (1+P)*t^2*s ≤ c₁*σ := by
    have e1 : 1+P ≤ (1+C₂)*s := by nlinarith
    calc (1+P)*t^2*s ≤ (1+C₂)*s*t^2*s := by gcongr
      _ = c₁*B^2 := by rw [ht, hc₁]; field_simp
      _ ≤ c₁*σ := by gcongr; exact hBL2.trans hLσ
  have f0 : 0 ≤ (1+P)*t^2 := by positivity
  have f2 : (1+P)*t^2 ≤ c₁*σ := (le_mul_of_one_le_right f0 hs).trans f1
  have f3 : 125*(K*(1+P)*t^2) ≤ σ := by
    have e1 : 125*(K*(1+P)*t^2)*s ≤ σ*s := by
      calc 125*(K*(1+P)*t^2)*s = 125*K*((1+P)*t^2*s) := by ring
        _ ≤ 125*K*(c₁*σ) := by gcongr
        _ = 125*K*c₁*σ := by ring
        _ ≤ s*σ := by gcongr
        _ = σ*s := mul_comm _ _
    exact le_of_mul_le_mul_right e1 hs0
  -- the strains against the slope
  have f4 : C₈*(s*L)*√S ≤ S + C₈^2*σ := by
    have e1 := Real.sq_sqrt hS
    have e2 : (C₈*(s*L))^2 = C₈^2*σ := by rw [hσ]; ring
    nlinarith [sq_nonneg (√S - C₈*(s*L)/2), sq_nonneg (C₈*(s*L))]
  have f5 : C₈*(s*L)*t ≤ C₈*c₀*σ := by
    calc C₈*(s*L)*t = C₈*c₀*(L*B) := by rw [ht]; field_simp
      _ ≤ C₈*c₀*(L*L) := by gcongr
      _ = C₈*c₀*L^2 := by ring
      _ ≤ C₈*c₀*σ := by gcongr
  have f6 : C₉*((P+ω)*(2*S + 2*t^2)) ≤ 2*C₉*((1+P)*S) + 2*C₉*(c₁*σ) := by
    calc _ ≤ C₉*((P+1)*(2*S + 2*t^2)) := by gcongr
      _ = 2*C₉*((1+P)*S) + 2*C₉*((1+P)*t^2) := by ring
      _ ≤ _ := by gcongr
  have f7 : C₉*ω*I ≤ η/2*I := mul_le_mul_of_nonneg_right h1 hI
  have f8 : C₈*(s*L)*I ≤ η/2*I := mul_le_mul_of_nonneg_right h2 hI
  have g1 : S ≤ (1+P)*S := le_mul_of_one_le_left hS (by linarith)
  have g2 : 0 ≤ (1+P)*S := by positivity
  have g3 : 0 ≤ P*X := by positivity
  have g4 : 0 ≤ C₉*((1+P)*S) := by positivity
  have g5 : 0 ≤ C₉*(P*X) := by positivity
  have g6 : 0 ≤ C₉*σ := by positivity
  have g7 : 0 ≤ (C₈^2 + C₈*c₀ + 2*C₉*c₁)*((1+P)*S + P*X) := by positivity
  nlinarith

/-- The lower bound at a regular site with sorted errors, for fixed parameters. -/
theorem near_sorted {C C₂ C₃ c₀ δ η : ℝ} (h : Chart Z x r ε a φ) (hr : 6 ≤ r) (hε : ε ≤ 1/100)
    (hρ : ε ≤ rhoC) (hcfg : Cfg Λ Z G D r ε) (hx : x ∈ G) (hF : |zF - 1| ≤ c₀*A T0/s)
    (hH : ‖zH - (1,1)‖ ≤ c₀*A T0/s) (hn : NearBd C₂ s W A P) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C)
    (hC₃ : 0 ≤ C₃) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hδ : 2*ε ≤ δ)
    (hcoe : ∀ d : ℝ, |d| ≤ δ → 2*K*(1+P)*d^2 ≤ W (1+d) - W 1 - deriv W 1*d)
    (hT : ∀ l : Ed tetLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      -(C₃*(P + s^2*A (13/10))*∑ e, (l e - 1)^2) ≤ DT P l)
    (hO : ∀ l : Ed octLt → ℝ, ‖l - 1‖ ≤ 2*rhoC →
      -(C₃*(P + s^2*A (13/10))*∑ e, (l e - 1)^2) ≤ DO W P l)
    (hrig : ∀ E ≥ 0, (∀ k l, (q3 a 0 k : ℝ) ≤ 3*5.7^2 → (q3 a 0 l : ℝ) ≤ 3*5.7^2 → q3 a k l = 3 →
        |dist (φ k) (φ l) - 1| ≤ E) →
      ∀ k, (q3 a 0 k : ℝ) ≤ 3*3^2 → |dist (φ 0) (φ k) - dq a 0 k| ≤ C*E)
    {C₈ C₉ : ℝ} (hC₈ : C₈ = 1372*(C₂*C))
    (hC₉ : C₉ = (2*Fintype.card (Ed tetLt) + Fintype.card (Ed octLt))*C₃)
    (hsK : 125*K*((1+C₂)*c₀^2) ≤ s) (h1 : C₉*(s^2*A (13/10)) ≤ η/2)
    (h2 : C₈*(s*A (T0-1/16)) ≤ η/2) :
    K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
      - (3*C₉ + 2 + C₈^2 + C₈*c₀ + 2*C₉*((1+C₂)*c₀^2))
        *((1+P)*ballStrain Z G L₀ zF zH 6 x + P*ballExt Z G x + sig A s)
      - η*extInd Z G x ≤ Res0 W P Z x - Sid W a 0 := by
  have key := near_parts (L₀ := L₀) h hr hε hρ hcfg hx hF hH hn hC₂ hC hC₃ hK hδ hcoe hT hO hrig
  have hS : 0 ≤ ballStrain Z G L₀ zF zH 6 x := ball_strain_nonneg x
  have hX := ballExt_nonneg (Z := Z) (G := G) x
  have hI := extInd_nonneg (Z := Z) (G := G) x
  have hC₈0 : 0 ≤ C₈ := by rw [hC₈]; positivity
  have hC₉0 : 0 ≤ C₉ := by rw [hC₉]; positivity
  have hσ : sig A s = s^2*A (T0-1/16)^2 := rfl
  generalize ballStrain Z G L₀ zF zH 6 x = S at *
  generalize ballExt Z G x = X at *
  generalize extInd Z G x = I at *
  generalize ∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2 = Q at *
  have h7 := near_arith (S := S) (X := X) (I := I) (K := K) (P := P) (η := η) (C₂ := C₂) (C₈ := C₈)
    (C₉ := C₉) hn.s1 hS hX hI hn.P0 hn.P1 hn.om hC₂ hc₀ hn.mid0 hn.mid hC₈0 hC₉0 hK rfl hσ
    hsK h1 h2
  have h8 : 1372*(C₂*s*A (T0-1/16)*(C*(√S + c₀*A T0/s + I)))
      = C₈*(s*A (T0-1/16))*(√S + c₀*A T0/s + I) := by rw [hC₈]; ring
  have h9 : (2*Fintype.card (Ed tetLt) + Fintype.card (Ed octLt) : ℝ)
      *(C₃*((P + s^2*A (13/10))*(2*S + 2*(c₀*A T0/s)^2) + P*X + s^2*A (13/10)*I))
      = C₉*((P + s^2*A (13/10))*(2*S + 2*(c₀*A T0/s)^2) + P*X + s^2*A (13/10)*I) := by
    rw [hC₉]; ring
  rw [h8, h9] at key
  linarith

/-- At every regular site the truncated residual exceeds the ideal site sum by at least a prescribed
multiple of the squared strains at the site, up to a fixed multiple of the squared strains nearby,
of the squared length errors of the external contacts, and of `σ`, and up to a small error when an
exceptional site is near. The fixed multiple does not depend on the prescribed one. -/
theorem near_root {b : ℝ} (hb : 1 < b) (C₀ : ℝ) :
    ∃ C₆ > 0, ∀ K > 0, ∃ ε₂ > 0, ε₂ ≤ 1/100 ∧ ∀ ε, 0 < ε → ε ≤ ε₂ → ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀,
      ∀ W A P, Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∀ L₀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε → ∀ x ∈ G, ∀ a φ, Chart Z x r ε a φ →
          K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
            - C₆*((1+P)*ballStrain Z G L₀ zF zH 6 x + P*ballExt Z G x + sig A s)
            - η*extInd Z G x ≤ Res0 W P Z x - Sid W a 0 := by
  have hρ := rhoC_pos
  have hT := T0_lower
  obtain ⟨τ, hτ, C, hC, HR⟩ := chart_rigidity
  obtain ⟨C₂, hC₂, s₂, hs₂, HB⟩ := exists_nearBd hb
  obtain ⟨C₃, hC₃, HC⟩ := cell_taylor hb
  have hC₂' : 0 ≤ C₂ := by linarith
  have hc₀ := abs_nonneg C₀
  set C₈ := 1372*(C₂*C) with hC₈
  set C₉ := (2*Fintype.card (Ed tetLt) + Fintype.card (Ed octLt))*C₃ with hC₉
  have hC₈0 : 0 ≤ C₈ := by positivity
  have hC₉0 : 0 ≤ C₉ := by positivity
  refine ⟨3*C₉ + 2 + C₈^2 + C₈*|C₀| + 2*C₉*((1+C₂)*|C₀|^2), by positivity, fun K hK => ?_⟩
  obtain ⟨δ, hδ, HK⟩ := coercive hb (by positivity : 0 < 2*K)
  obtain ⟨sK, hsK, HK⟩ := HK 0 le_rfl
  refine ⟨min (1/100) (min rhoC (min τ (δ/2))), by positivity, min_le_left _ _,
    fun ε hε hε₂ η hη => ?_⟩
  have e1 : ε ≤ 1/100 := hε₂.trans (min_le_left _ _)
  have e2 : ε ≤ rhoC := hε₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ τ := hε₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have e4 : ε ≤ δ/2 := hε₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  obtain ⟨sω, hsω, Hω⟩ := env_small (b := b) (r := 13/10) (ε := η/(2*(C₉+1))) hb (by norm_num) 2
    (by positivity)
  obtain ⟨sA, hsA, HA⟩ := env_small (b := b) (r := T0-1/16) (ε := η/(2*(C₈+1))) hb (by linarith) 1
    (by positivity)
  obtain ⟨CR, -, sR, hsR, HX⟩ := relx_facts hb C₀ one_pos
  refine ⟨max s₂ (max sK (max sω (max sA (max sR (125*K*((1+C₂)*|C₀|^2)))))), by positivity,
    fun s hs W A P h zF zH hF hH L₀ Λ Z G D r hr hcfg x hx a φ hch => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have hn := HB s s1 W A P h
  obtain ⟨T1, T2, -, -⟩ := HC s hn.s1 W A P h
  have hF' := (HX s s5 W A P h _ _ hF).2.2.1
  have hH' := (HX s s5 W A P h _ _ hH).2.2.1
  have hzF : |zF - 1| ≤ |C₀| * A T0/s := (norm_fst_le ((zF,zF) - ((1,1) : ℝ × ℝ))).trans hF'
  have h1ρ : ∀ {E : Type} [Fintype E], ‖(1 : E → ℝ) - 1‖ ≤ 2*rhoC := by
    intro E _; rw [sub_self, norm_zero]; linarith
  have hω := Hω s s3 W A P h
  have hA := HA s s4 W A P h
  rw [pow_one] at hA
  rw [le_div_iff₀ (by positivity)] at hω hA
  have hsA : 0 ≤ s*A (T0-1/16) := mul_nonneg (by linarith [hn.s1]) hn.low0
  have k1 : C₉*(s^2*A (13/10)) ≤ η/2 := by linarith [hn.om0]
  have k2 : C₈*(s*A (T0-1/16)) ≤ η/2 := by linarith
  exact near_sorted (L₀ := L₀) hch hr e1 e2 hcfg hx hzF hH' hn hC₂' hC.le hC₃.le hc₀ hK.le
    (by linarith : 2*ε ≤ δ) (fun d hd => HK s s2 W A P h 1 d (by simp) hd)
    (fun l hl => by
      have := (abs_le.1 (T1 1 l h1ρ hl)).1
      rw [DT_one, fderiv_DT_one hb hn.s1 h] at this
      simpa using this)
    (fun l hl => by
      have := (abs_le.1 (T2 1 l h1ρ hl)).1
      rw [DO_one, fderiv_DO_one hb hn.s1 h] at this
      simpa using this)
    (fun E hE hed => HR Z x r ε a φ hch hr e3 E hE hed) hC₈ hC₉ s6 k1 k2

end Crystal.Tail
