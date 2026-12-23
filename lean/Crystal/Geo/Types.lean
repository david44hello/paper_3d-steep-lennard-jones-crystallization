-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Geo.Shells

/-! Stars of sites, the two types, change of the base point, and the two pure words. -/

@[expose] public section
noncomputable section
open Set Metric
namespace Crystal.Geo

variable {σ : ℤ → ZMod 3} {P : Z3}

/-! ### The star of a site -/

/-- The star of a site is given by the letters of the two neighbouring layers. -/
theorem star_bar (h : Adj σ) (hP : P ∈ Site σ) :
    starOf (Bar σ) (pos P) = pos '' (Star (up σ P) (dn σ P) : Set Z3) := by
  rw [← contacts h hP]
  ext v
  constructor
  · rintro ⟨⟨Q, hQ, he⟩, hv⟩
    have hv' : pos (Q - P) = v := by rw [pos_sub, he, add_sub_cancel_left]
    refine ⟨Q - P, ⟨by rwa [add_sub_cancel], ?_⟩, hv'⟩
    rw [← hv'] at hv
    exact norm_pos_eq_one.mp hv
  · rintro ⟨Δ, ⟨hQ, hN⟩, rfl⟩
    exact ⟨⟨P + Δ, hQ, pos_add P Δ⟩, norm_pos_eq_one.mpr hN⟩

theorem star_bar_ncard (h : Adj σ) (hP : P ∈ Site σ) :
    (starOf (Bar σ) (pos P)).ncard = 12 := by
  rw [star_bar h hP, ncard_image_of_injective _ pos_inj, ncard_coe_finset,
    card_star _ (up_mem σ P) _ (dn_mem σ P)]

/-- The half turn about the vertical axis, as a linear map. -/
def turnLin : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[-x 0, -x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp

theorem turnLin_norm (x : E3) : ‖turnLin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_three, norm_sq_three]
  change (-x 0)^2 + (-x 1)^2 + (x 2)^2 = _
  ring

/-- The half turn about the vertical axis. -/
def turn : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometry.toLinearIsometryEquiv ⟨turnLin, turnLin_norm⟩ rfl

/-- The half turn in integer coordinates. -/
def turnZ (P : Z3) : Z3 := (-P.1, -P.2.1, P.2.2)

theorem turn_pos (P : Z3) : turn (pos P) = pos (turnZ P) := by
  refine ext_three ?_ ?_ ?_
  · change -pos P 0 = _
    simp only [pos_zero_apply, turnZ]; push_cast; ring
  · change -pos P 1 = _
    simp only [pos_one_apply, turnZ]; push_cast; ring
  · change pos P 2 = _
    simp only [pos_two_apply, turnZ]

theorem turnZ_turnZ (P : Z3) : turnZ (turnZ P) = P := by simp [turnZ]

theorem turnZ_star : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ),
    (Star ε ε').image turnZ = Star (-ε) (-ε') := by decide +kernel

theorem turn_star {ε ε' : ℤ} (hε : ε ∈ ({1, -1} : Finset ℤ)) (hε' : ε' ∈ ({1, -1} : Finset ℤ)) :
    turn '' (pos '' (Star ε ε' : Set Z3)) = pos '' (Star (-ε) (-ε') : Set Z3) := by
  rw [← turnZ_star ε hε ε' hε', Finset.coe_image, image_image, image_image]
  exact image_congr fun P _ => turn_pos P

theorem unit_letters : ∀ a ∈ ({1, -1} : Finset ℤ), ∀ b ∈ ({1, -1} : Finset ℤ),
    (a : ZMod 3) = b → a = b := by decide

/-- The two caps agree exactly if the two neighbouring layers have the same letter. -/
theorem up_eq_dn_iff (h : Adj σ) (P : Z3) :
    dn σ P = up σ P ↔ σ (P.2.2 + 1) = σ (P.2.2 - 1) := by
  constructor
  · intro he
    have h1 := cast_dn h P
    rw [he, cast_up h, ← sub_eq_add_neg] at h1
    exact sub_left_injective h1
  · intro he
    refine unit_letters _ (dn_mem σ P) _ (up_mem σ P) ?_
    rw [cast_dn h, cast_up h, ← sub_eq_add_neg, he]

theorem dn_eq_neg_up (h : Adj σ) (hne : σ (P.2.2 + 1) ≠ σ (P.2.2 - 1)) : dn σ P = -up σ P := by
  have h1 := mt (up_eq_dn_iff h P).mp hne
  rcases up_eq σ P with h2 | h2 <;> rcases dn_eq σ P with h3 | h3
  · exact absurd (h3.trans h2.symm) h1
  · rw [h2, h3]
  · rw [h2, h3]; rfl
  · exact absurd (h3.trans h2.symm) h1

/-- The star of a site is the hexagonal star or the cubic star, up to a half turn. -/
theorem star_type (h : Adj σ) (hP : P ∈ Site σ) :
    ∃ k : E3 ≃ₗᵢ[ℝ] E3, (k = LinearIsometryEquiv.refl ℝ E3 ∨ k = turn) ∧
      (σ (P.2.2 + 1) = σ (P.2.2 - 1) → starOf (Bar σ) (pos P) = k '' starH) ∧
      (σ (P.2.2 + 1) ≠ σ (P.2.2 - 1) → starOf (Bar σ) (pos P) = k '' starF) := by
  rw [star_bar h hP]
  rcases up_eq σ P with hu | hu
  · refine ⟨_, Or.inl rfl, fun he => ?_, fun he => ?_⟩
    · rw [(up_eq_dn_iff h P).mpr he, hu]; simp [starH]
    · rw [dn_eq_neg_up h he, hu]; simp [starF]
  · refine ⟨_, Or.inr rfl, fun he => ?_, fun he => ?_⟩
    · rw [(up_eq_dn_iff h P).mpr he, hu, starH, turn_star (by decide) (by decide)]
    · rw [dn_eq_neg_up h he, hu, starF, turn_star (by decide) (by decide)]

/-- In a star, the antipode of a contact is a contact for basal vectors and in the cubic case. -/
theorem star_antipode : ∀ ε ∈ ({1, -1} : Finset ℤ), ∀ ε' ∈ ({1, -1} : Finset ℤ), ∀ Δ ∈ Star ε ε',
    (-Δ ∈ Star ε ε' ↔ Δ ∈ Hex ∨ ε' = -ε) := by decide +kernel

theorem starF_neg {v : E3} (hv : v ∈ starF) : -v ∈ starF := by
  obtain ⟨Δ, hΔ, rfl⟩ := hv
  exact ⟨-Δ, (star_antipode 1 (by decide) (-1) (by decide) Δ hΔ).mpr (Or.inr rfl), pos_neg Δ⟩

/-- No linear isometry carries the cubic star to the hexagonal star. -/
theorem starF_ne_starH (g : E3 ≃ₗᵢ[ℝ] E3) : g '' starF ≠ starH := by
  intro h
  have h1 : pos (1, 1, 1) ∈ starH := ⟨_, by decide, rfl⟩
  rw [← h] at h1
  obtain ⟨w, hw, he⟩ := h1
  have h2 : g (-w) ∈ g '' starF := ⟨_, starF_neg hw, rfl⟩
  rw [h, map_neg, he, ← pos_neg] at h2
  obtain ⟨Δ, hΔ, he'⟩ := h2
  rw [pos_inj he'] at hΔ
  exact absurd hΔ (by decide)

/-! ### Change of the base point -/

theorem rebase_adj (h : Adj σ) (i : ℤ) : Adj fun j => σ (i + j) - σ i := by
  intro j he
  refine h (i + j) ?_
  have := sub_left_injective he
  rwa [← add_assoc] at this

theorem rebase_zero (σ : ℤ → ZMod 3) (i : ℤ) : (fun j => σ (i + j) - σ i) 0 = 0 := by simp

theorem rebase_site (hP : P ∈ Site σ) {Q : Z3} :
    Q ∈ Site (fun j => σ (P.2.2 + j) - σ P.2.2) ↔ P + Q ∈ Site σ := (site_add_iff hP).symm

/-- A packing of layers seen from one of its sites is again a packing of layers. -/
theorem rebase (hP : P ∈ Site σ) : (fun y => y - pos P) '' Bar σ
    = Bar (fun j => σ (P.2.2 + j) - σ P.2.2) := by
  ext x
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    exact ⟨Q - P, (rebase_site hP).mpr (by rwa [add_sub_cancel]), pos_sub Q P⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨_, ⟨_, (rebase_site hP).mp hQ, rfl⟩, by simp only [pos_add, add_sub_cancel_left]⟩

/-! ### Pure words -/

theorem neg_adj (h : Adj σ) : Adj fun j => -σ j := fun i he => h i (neg_injective he)

/-- The half turn changes the sign of all letters. -/
theorem turn_bar (σ : ℤ → ZMod 3) : turn '' Bar σ = Bar fun j => -σ j := by
  have hs : ∀ (τ : ℤ → ZMod 3) (P : Z3), P ∈ Site τ → turnZ P ∈ Site fun j => -τ j :=
    fun τ P hP => ⟨by simp only [turnZ]; rw [Int.cast_neg, hP.1],
      by simp only [turnZ]; rw [Int.cast_neg, hP.2]⟩
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨_, hs σ P hP, (turn_pos P).symm⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨_, ⟨turnZ P, ?_, rfl⟩, by rw [turn_pos, turnZ_turnZ]⟩
    have := hs _ P hP
    simpa only [neg_neg] using this

theorem letter_unit : ∀ a : ZMod 3, 0 ≠ a → a = 1 ∨ a = -1 := by decide

/-- A word of period two is determined by its letters at zero and one. -/
theorem period_two (h0 : σ 0 = 0) (h : ∀ j, σ (j + 1) = σ (j - 1)) (j : ℤ) :
    σ j = if Even j then 0 else σ 1 := by
  have hp : Function.Periodic σ 2 := fun i => by
    have := h (i + 1)
    rwa [add_assoc, add_sub_cancel_right] at this
  rcases Int.even_or_odd' j with ⟨m, hm | hm⟩
  · rw [ite_eq_left (by simp [hm]), hm, ← h0]
    simpa [mul_comm] using hp.int_mul m 0
  · rw [ite_eq_right (by simp [hm]), hm]
    simpa [mul_comm, add_comm] using hp.int_mul m 1

theorem letters_distinct : ∀ a b c : ZMod 3, a ≠ b → b ≠ c → c ≠ a → c - b = b - a := by decide

/-- If all neighbouring letters differ in all triples, the word advances by a constant. -/
theorem period_three (hA : Adj σ) (h0 : σ 0 = 0) (h : ∀ j, σ (j + 1) ≠ σ (j - 1)) (j : ℤ) :
    σ j = j * σ 1 := by
  have hstep : ∀ i, σ (i + 1) - σ i = σ i - σ (i - 1) := fun i =>
    letters_distinct _ _ _ (by simpa using hA (i - 1)) (hA i) (h i)
  have hd : ∀ i, σ (i + 1) - σ i = σ 1 := fun i => by
    induction i using Int.induction_on with
    | zero => simp [h0]
    | succ i ih =>
      have := hstep (i + 1)
      rw [add_sub_cancel_right] at this
      rw [this, ih]
    | pred i ih =>
      have := hstep (-i)
      rw [ih] at this
      rw [sub_add_cancel]
      exact this.symm
  induction j using Int.induction_on with
  | zero => simp [h0]
  | succ i ih =>
    have := hd i
    rw [ih] at this
    rw [sub_eq_iff_eq_add.mp this]; push_cast; ring
  | pred i ih =>
    have := hd (-i - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination (-1 : ZMod 3) * this

/-- If every layer lies between equal letters, the packing is the pure hexagonal one. -/
theorem pure_wH (hA : Adj σ) (h0 : σ 0 = 0) (h : ∀ j, σ (j + 1) = σ (j - 1)) :
    ∃ k : E3 ≃ₗᵢ[ℝ] E3, (k = LinearIsometryEquiv.refl ℝ E3 ∨ k = turn) ∧ Bar σ = k '' Bar wH := by
  have h01 := hA 0
  rw [h0, zero_add] at h01
  rcases letter_unit _ h01 with h1 | h1
  · refine ⟨_, Or.inl rfl, ?_⟩
    have : σ = wH := funext fun j => by rw [period_two h0 h j, h1]; rfl
    rw [this]; simp
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [turn_bar]
    congr 1
    funext j
    rw [period_two h0 h j, h1, wH]
    split_ifs <;> simp

/-- If every layer lies between different letters, the packing is the pure cubic one. -/
theorem pure_wF (hA : Adj σ) (h0 : σ 0 = 0) (h : ∀ j, σ (j + 1) ≠ σ (j - 1)) :
    ∃ k : E3 ≃ₗᵢ[ℝ] E3, (k = LinearIsometryEquiv.refl ℝ E3 ∨ k = turn) ∧ Bar σ = k '' Bar wF := by
  have h01 := hA 0
  rw [h0, zero_add] at h01
  rcases letter_unit _ h01 with h1 | h1
  · refine ⟨_, Or.inl rfl, ?_⟩
    have : σ = wF := funext fun j => by rw [period_three hA h0 h j, h1, mul_one]; rfl
    rw [this]; simp
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [turn_bar]
    congr 1
    funext j
    rw [period_three hA h0 h j, h1, wF]; ring

theorem adj_wF : Adj wF := fun i => by
  have : ∀ a : ZMod 3, a ≠ a + 1 := by decide
  simp only [wF]; push_cast; exact this _

theorem adj_wH : Adj wH := fun i => by
  simp only [wH, Int.even_add_one]
  split_ifs <;> simp_all

/-! ### Words that agree near the base point -/

/-- Words that agree on the layers that meet a ball give the same sites in the ball. -/
theorem bar_agree {τ : ℤ → ZMod 3} {r : ℝ} (h : ∀ j : ℤ, |(j : ℝ)| * √(2/3) ≤ r → σ j = τ j) :
    Bar σ ∩ closedBall 0 r = Bar τ ∩ closedBall 0 r := by
  have hs : ∀ {α β : ℤ → ZMod 3}, (∀ j : ℤ, |(j : ℝ)| * √(2/3) ≤ r → α j = β j) →
      Bar α ∩ closedBall 0 r ⊆ Bar β ∩ closedBall 0 r := by
    rintro α β hab _ ⟨⟨P, hP, rfl⟩, hr⟩
    have hn := layer_le_norm P
    have hr' := mem_closedBall_zero_iff.mp hr
    have he := hab P.2.2 (hn.trans hr')
    exact ⟨⟨P, ⟨hP.1.trans he, hP.2.trans he⟩, rfl⟩, hr⟩
  exact Subset.antisymm (hs h) (hs fun j hj => (h j hj).symm)

/-- On a fixed ball there are only finitely many patterns of layers. -/
theorem bar_patterns_finite (r : ℝ) :
    (range fun σ : ℤ → ZMod 3 => Bar σ ∩ closedBall (0 : E3) r).Finite := by
  set M : ℤ := ⌈r/√(2/3)⌉ with hM
  let F : (Finset.Icc (-M) M → ZMod 3) → Set E3 := fun f =>
    Bar (fun j => if hj : j ∈ Finset.Icc (-M) M then f ⟨j, hj⟩ else 0) ∩ closedBall 0 r
  refine (finite_range F).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨fun j => σ j, bar_agree fun j hj => ?_⟩
  have h1 : |(j : ℝ)| ≤ M :=
    ((le_div_iff₀ sqrt_two_thirds_pos).mpr hj).trans (Int.le_ceil _)
  have h2 : |j| ≤ M := by exact_mod_cast h1
  rw [dite_eq_left (Finset.mem_Icc.mpr (abs_le.mp h2))]

end Crystal.Geo
