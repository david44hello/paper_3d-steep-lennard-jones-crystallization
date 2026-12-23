-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.TailScale
public import Crystal.Tail.OneScale
public import Crystal.Tail.PureSiteValues
public import Crystal.Tail.PieceVariation
public import Crystal.Paths.Inputs

/-! The tail of the residuals, summed over the regular sites of a period and over all dyadic
scales. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular Crystal.Paths Crystal.Patch

/-! ### Constants -/

/-- The radii and the strain bound at the scale `t` satisfy the assumptions of the estimate for one
scale. -/
theorem scale_radii {C₁ C₂ L₀ CS t c₃ : ℝ} {m : ℕ} (hC₂ : 1 < C₂) (hC₁ : C₂ < C₁) (hL : 1 ≤ L₀)
    (hCS : 1 ≤ CS) (ht : 2 ≤ t) (hm : (m:ℝ) ≤ C₂*t + 1) (h0 : 0 < c₃)
    (h3 : c₃ ≤ 1/(7200*CS*(C₂+1)^2)) :
    72*CS*(2*m+2)^2*(c₃/t^3) ≤ 1/50 ∧ C₁*t + L₀ + 6 ≤ (C₁+2*C₂+L₀+10)*t ∧
      1.1*m + L₀ + 2 ≤ (C₁+2*C₂+L₀+10)*t ∧
      (C₁+2*C₂+L₀+10)*t + 1.1*m ≤ (C₁+5*C₂+L₀+20)*t ∧
      1.02*(2*m+1) + L₀ + 3 ≤ (C₁+5*C₂+L₀+20)*t := by
  have e1 : 2*C₂ ≤ C₂*t := by nlinarith
  have e2 : 2*L₀ ≤ L₀*t := by nlinarith
  have e3 : 2*C₁ ≤ C₁*t := by nlinarith
  refine ⟨?_, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  have h4 : (2*(m:ℝ)+2)^2 ≤ (2*(C₂+1)*t)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hpos : 0 < 7200*CS*(C₂+1)^2 := by positivity
  rw [le_div_iff₀ hpos] at h3
  calc 72*CS*(2*m+2)^2*(c₃/t^3) ≤ 72*CS*(2*(C₂+1)*t)^2*(c₃/t^3) := by gcongr
    _ = c₃*(7200*CS*(C₂+1)^2)/(25*t) := by field_simp; ring
    _ ≤ 1/(25*t) := by gcongr
    _ ≤ 1/50 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The cubes that count sites and roots are at most multiples of the cube of the scale. -/
theorem scale_cubes {C₂ C₃ C₄ t : ℝ} {m : ℕ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (ht : 2 ≤ t) (hm : (m:ℝ) ≤ C₂*t + 1) :
    (4*(C₃*t)+2)^3 ≤ (4*C₃+1)^3*t^3 ∧ (4*(C₄*t)+2)^3 ≤ (4*C₄+1)^3*t^3 ∧
      (4.4*(m:ℝ)+2)^3 ≤ (5*C₂+4)^3*t^3 ∧ (m:ℝ)^3 ≤ (C₂+1)^3*t^3 := by
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  have h1 : 0 ≤ C₂*t := by positivity
  have h2 : 0 ≤ C₃*t := by positivity
  have h3 : 0 ≤ C₄*t := by positivity
  simp only [← mul_pow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine pow_le_pow_left₀ (by positivity) ?_ 3 <;> nlinarith

/-- The bound for one scale in terms of the envelope. -/
theorem scale_total {Cm Cb Cv a₁ a₂ a₃ a₄ d t μ T Q N p₁ p₂ p₃ p₄ : ℝ} (hCm : 0 ≤ Cm)
    (hCb : 0 ≤ Cb) (hCv : 0 ≤ Cv) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hd : 0 ≤ d) (ht : 1 ≤ t) (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (hQT : Q ≤ T) (hN : 0 ≤ N)
    (hNT : N ≤ d*t^6*T) (hp₂ : 0 ≤ p₂) (h1 : p₁ ≤ a₁*t^3) (h2 : p₂ ≤ a₂*t^3)
    (h3 : p₃ ≤ a₃*t^3) (h4 : p₄ ≤ a₄*t^3) :
    Cm*t^9*μ*(p₁*(2*Q))
        + (2*(Cb*t^3*μ)*p₁ + 125*(Cv*t^5*μ*p₃ + 741*p₄*(Cv*t^5*μ))*p₂)*N
      ≤ (2*Cm*a₁ + (2*Cb*a₁ + 125*Cv*(a₃+741*a₄)*a₂)*d)*T*(t^17*μ) := by
  have hT : 0 ≤ T := hQ.trans hQT
  have ht0 : 0 ≤ t := by linarith
  have e1 : t^12 ≤ t^17 := pow_le_pow_right₀ ht (by norm_num)
  calc _ ≤ Cm*t^9*μ*(a₁*t^3*(2*T))
        + (2*(Cb*t^3*μ)*(a₁*t^3) + 125*(Cv*t^5*μ*(a₃*t^3) + 741*(a₄*t^3)*(Cv*t^5*μ))*(a₂*t^3))
          *(d*t^6*T) := by gcongr
    _ = (2*Cm*a₁ + 2*Cb*a₁*d)*T*μ*t^12 + 125*Cv*(a₃+741*a₄)*a₂*d*T*μ*t^17 := by ring
    _ ≤ (2*Cm*a₁ + 2*Cb*a₁*d)*T*μ*t^17 + 125*Cv*(a₃+741*a₄)*a₂*d*T*μ*t^17 := by gcongr
    _ = _ := by ring

/-! ### One scale -/

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {r ε L₀ zF τ CS : ℝ} {zH : ℝ × ℝ}
  {Cm Cb Cv C₁ C₂ c₃ : ℝ}

/-- The number of exceptional sites, the wall contacts and the squared strains per period. -/
def defects (Z G : Set E3) (D : Finset E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) : ℝ :=
  (D.filter (· ∉ G)).card + Mcount Z G D + Qct Z G L₀ zF zH D

theorem Mcount_nonneg (Z G : Set E3) (D : Finset E3) : 0 ≤ Mcount Z G D := by
  unfold Mcount; positivity

theorem Qct_nonneg (Z G : Set E3) (D : Finset E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) :
    0 ≤ Qct Z G L₀ zF zH D := by
  have h1 := two_Qct (Z := Z) (G := G) (L₀ := L₀) (zF := zF) (zH := zH) D
  have h2 : 0 ≤ ∑ x ∈ D, strainSq Z G L₀ zF zH x := Finset.sum_nonneg fun x _ => strainSq_nonneg x
  linarith

theorem defects_nonneg (Z G : Set E3) (D : Finset E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) :
    0 ≤ defects Z G D L₀ zF zH := by
  have h1 := Mcount_nonneg Z G D
  have h2 := Qct_nonneg Z G D L₀ zF zH
  unfold defects; positivity

/-- The constant of the estimate for one scale. -/
def scaleConst (Cm Cb Cv C₁ C₂ L₀ c₃ : ℝ) : ℝ :=
  2*Cm*(4*(C₁+2*C₂+L₀+10)+1)^3 + (2*Cb*(4*(C₁+2*C₂+L₀+10)+1)^3
    + 125*Cv*((5*C₂+4)^3+741*(C₂+1)^3)*(4*(C₁+5*C₂+L₀+20)+1)^3)*(2/c₃^2)

/-- The number of marked sites at the scale `t`. -/
theorem marks_scale_le {t : ℝ} (h : Cfg Λ Z G D r ε) (ht : 1 ≤ t) (h0 : 0 < c₃) (h1 : c₃ ≤ 1) :
    ((D.filter (· ∈ Mk Z G L₀ zF zH (c₃/t^3))).card : ℝ)
      ≤ 2/c₃^2*t^6*defects Z G D L₀ zF zH := by
  have ht0 : 0 < t := by linarith
  refine (marks_le h (by positivity)).trans ?_
  have hM := Mcount_nonneg Z G D
  have hn : (0:ℝ) ≤ (D.filter (· ∉ G)).card := Nat.cast_nonneg _
  have e1 : 1 ≤ t^6 := one_le_pow₀ ht
  have e2 : 1 ≤ 1/c₃^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ h0.le h1
  have e3 : 1 ≤ 1/c₃^2*t^6 := one_le_mul_of_one_le_of_one_le e2 e1
  have e4 : 2*Qct Z G L₀ zF zH D/(c₃/t^3)^2 = 2*(1/c₃^2*t^6)*Qct Z G L₀ zF zH D := by
    field_simp
  have e5 : 2/c₃^2*t^6*defects Z G D L₀ zF zH = 2*(1/c₃^2*t^6)*defects Z G D L₀ zF zH := by ring
  rw [e4, e5]
  unfold defects
  nlinarith [mul_le_mul_of_nonneg_right e3 hn, mul_le_mul_of_nonneg_right e3 hM]

/-- One dyadic piece summed over the regular sites: the error is at most a constant times the
defects, the seventeenth power of the scale and the size of the piece. -/
theorem scale_bound {t μ : ℝ} {a : Cr → Ix → Ix → Ix → ℝ} {v : E3 → ℝ} {w : Cr → ℝ}
    (h : Cfg Λ Z G D r ε) (htol : Tol zF zH r ε L₀ τ CS) (hCm : 0 ≤ Cm) (hCb : 0 ≤ Cb)
    (hCv : 0 ≤ Cv) (hC₂ : 1 < C₂) (hC₁ : C₂ < C₁) (ht : 2 ≤ t) (hμ : 0 ≤ μ) (h0 : 0 < c₃)
    (h1 : c₃ ≤ 1) (h3 : c₃ ≤ 1/(7200*CS*(C₂+1)^2))
    (hp : DyadicPiece Z (zOf zF zH) τ (C₁*t) (c₃/t^3) ⌈C₂*t⌉₊ a (Cv*t^5*μ) (Cb*t^3*μ) (Cm*t^9*μ) v w) :
    |∑ x ∈ D with x ∈ G, (v x - w (crOf Z x)) - ∑ y ∈ D, linAt Z G L₀ zF zH ⌈C₂*t⌉₊ a y|
      ≤ scaleConst Cm Cb Cv C₁ C₂ L₀ c₃*defects Z G D L₀ zF zH*(t^17*μ) := by
  have hL := htol.hL
  have ht0 : 0 < t := by linarith
  have hC20 : 0 < C₂ := by linarith
  have hC10 : 0 < C₁ := by linarith
  have hm1 : 1 ≤ ⌈C₂*t⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hm2 : (⌈C₂*t⌉₊ : ℝ) ≤ C₂*t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨r1, r2, r3, r4, r5⟩ := scale_radii hC₂ hC₁ hL (htol.ctx .F).c1 ht hm2 h0 h3
  refine (scale_sum h htol hp (by positivity) (by positivity) (by positivity) hm1 r1 r2 r3 r4
    r5).trans ?_
  have hC₃ : 0 ≤ C₁+2*C₂+L₀+10 := by positivity
  have hC₄ : 0 ≤ C₁+5*C₂+L₀+20 := by positivity
  obtain ⟨q1, q2, q3, q4⟩ := scale_cubes hC20.le hC₃ hC₄ ht hm2
  have hQ := Qct_nonneg Z G D L₀ zF zH
  have hQT : Qct Z G L₀ zF zH D ≤ defects Z G D L₀ zF zH := by
    have h4 := Mcount_nonneg Z G D
    have h5 : (0:ℝ) ≤ (D.filter (· ∉ G)).card := Nat.cast_nonneg _
    unfold defects
    linarith
  exact scale_total hCm hCb hCv (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith) hμ hQ hQT (Nat.cast_nonneg _)
    (marks_scale_le h (by linarith) h0 h1) (by positivity) q1 q2 q3 q4

/-! ### All scales -/

/-- The sum over all scales: if every scale has an error of at most `X` times a summable sequence,
the error of the whole tail is at most `X` times its sum. -/
theorem sum_scales {g : ℕ → E3 → ℝ} {m : ℕ → ℕ} {a : ℕ → Cr → Ix → Ix → Ix → ℝ} {u : ℕ → ℝ}
    {X : ℝ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hu : Summable u)
    (h1 : ∀ x, Summable fun n => g n x)
    (h2 : ∀ y y', Summable fun n => assigned Z G L₀ (m n) (a n) y y')
    (hb : ∀ n, |∑ x ∈ D with x ∈ G, g n x - ∑ y ∈ D, linAt Z G L₀ zF zH (m n) (a n) y| ≤ X*u n) :
    |∑ x ∈ D with x ∈ G, ∑' n, g n x
      - ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
          ∑' n, assigned Z G L₀ (m n) (a n) y y' * dd Z G L₀ zF zH y y' else 0)| ≤ X*∑' n, u n := by
  have hlin : ∀ y, HasSum (fun n => linAt Z G L₀ zF zH (m n) (a n) y)
      (∑ᶠ y', (if tG Z G y y' then
        ∑' n, assigned Z G L₀ (m n) (a n) y y' * dd Z G L₀ zF zH y y' else 0)) := fun y => by
    have hct : ∀ (u : E3 → ℝ) y', (if tG Z G y y' then u y' else 0) ≠ 0 → Ct Z y y' :=
      fun u y' hne => by
        by_contra hcon
        exact hne (ite_eq_right fun h1 : tG Z G y y' => hcon h1.1)
    unfold linAt
    simp only [finsum_contacts hZ (hct _)]
    refine hasSum_sum fun y' _ => ?_
    split_ifs
    · exact ((h2 y y').mul_right _).hasSum
    · exact hasSum_zero
  have htot := (hasSum_sum fun x (_ : x ∈ D.filter (· ∈ G)) => (h1 x).hasSum).sub
    (hasSum_sum fun y (_ : y ∈ D) => hlin y)
  have hbd := tsum_of_norm_bounded (hu.hasSum.mul_left X) fun n => by
    rw [norm_eq_abs]; exact hb n
  rwa [htot.tsum_eq, norm_eq_abs] at hbd

theorem atType_eq (Z : Set E3) (zF : ℝ) (zH : ℝ × ℝ) (g : Cr → ℝ × ℝ → ℝ) (x : E3) :
    atType Z zF zH g x = g (crOf Z x) (zOf zF zH (crOf Z x)) := by
  unfold atType crOf
  split_ifs <;> rfl

/-- The estimate for the whole tail, for given expansions of all pieces. -/
theorem tail_of_pieces {W A : ℝ → ℝ} {s : ℝ} {a : ℕ → Cr → Ix → Ix → Ix → ℝ}
    (h : Cfg Λ Z G D r ε) (htol : Tol zF zH r ε L₀ τ CS) (hCm : 0 ≤ Cm) (hCb : 0 ≤ Cb)
    (hCv : 0 ≤ Cv) (hC₂ : 1 < C₂) (hC₁ : C₂ < C₁) (hμ : ∀ n, 0 ≤ mD A s n) (h0 : 0 < c₃)
    (h1 : c₃ ≤ 1) (h3 : c₃ ≤ 1/(7200*CS*(C₂+1)^2))
    (hp : ∀ n, DyadicPiece Z (zOf zF zH) τ (C₁*dy n) (c₃/dy n^3) ⌈C₂*dy n⌉₊ (a n)
      (Cv*dy n^5*mD A s n) (Cb*dy n^3*mD A s n) (Cm*dy n^9*mD A s n) (RV (WD W n) Z)
      (fun q => rD W q (zOf zF zH q) n))
    (hs : Summable fun n => dy n^17*mD A s n) :
    |∑ x ∈ D with x ∈ G, ∑' n, (RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x)
      - ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
          ∑' n, assigned Z G L₀ ⌈C₂*dy n⌉₊ (a n) y y' * dd Z G L₀ zF zH y y' else 0)|
      ≤ scaleConst Cm Cb Cv C₁ C₂ L₀ c₃*defects Z G D L₀ zF zH*∑' n, dy n^17*mD A s n := by
  have hC20 : 0 < C₂ := by linarith
  have hdy : ∀ n, 1 ≤ dy n := fun n => by linarith [two_le_dy n]
  have hpow : ∀ k ≤ 17, ∀ n, dy n^k*mD A s n ≤ dy n^17*mD A s n := fun k hk n =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hdy n) hk) (hμ n)
  refine sum_scales (m := fun n => ⌈C₂*dy n⌉₊) (u := fun n => dy n^17*mD A s n)
    (X := scaleConst Cm Cb Cv C₁ C₂ L₀ c₃*defects Z G D L₀ zF zH)
    (g := fun n x => RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x) h.sep hs
    (fun x => ?_) (fun y y' => ?_) fun n => ?_
  · refine Summable.of_norm_bounded (hs.mul_left (2*Cb)) fun n => ?_
    rw [atType_eq, norm_eq_abs]
    have e1 := abs_sub (RV (WD W n) Z x) (rD W (crOf Z x) (zOf zF zH (crOf Z x)) n)
    have e2 := mul_le_mul_of_nonneg_left (hpow 3 (by norm_num) n) (by positivity : 0 ≤ 2*Cb)
    have e3 := (hp n).site x
    have e4 := (hp n).pure (crOf Z x)
    linarith
  · refine Summable.of_norm_bounded (hs.mul_left (Cv*(741*(C₂+1)^3))) fun n => ?_
    rw [norm_eq_abs]
    have hμn := hμ n
    have ht0 := dy_pos n
    have hm1 : 1 ≤ ⌈C₂*dy n⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm2 : (⌈C₂*dy n⌉₊ : ℝ) ≤ C₂*dy n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have q4 := (scale_cubes hC20.le le_rfl le_rfl (two_le_dy n) hm2).2.2.2
    calc _ ≤ 741*(⌈C₂*dy n⌉₊ : ℝ)^3*(Cv*dy n^5*mD A s n) := abs_assigned_le (hp n).coef hm1 y y'
      _ ≤ 741*((C₂+1)^3*dy n^3)*(Cv*dy n^5*mD A s n) := by gcongr
      _ = Cv*(741*(C₂+1)^3)*(dy n^8*mD A s n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 8 (by norm_num) n) (by positivity)
  · have e1 := scale_bound (t := dy n) (μ := mD A s n) h htol hCm hCb hCv hC₂ hC₁ (two_le_dy n)
      (hμ n) h0 h1 h3 (hp n)
    rw [Finset.sum_congr rfl fun x _ => by rw [atType_eq]]
    exact e1

/-- The tail of the residuals at the regular sites is that of the pure crystals, up to the linear
terms of the contacts and an error that is small compared with the envelope at `√6`. -/
theorem tail_sum {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ ε > 0, ∃ C₂ > 0, ∃ K : ℝ, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ a : ℕ → Cr → Ix → Ix → Ix → ℝ,
          (∀ n, Variation .F (zF,zF) ⌈C₂*dy n⌉₊ (K*dy n^5*mD A s n) (fun y => rD W .F y n)
            (a n .F)) ∧
          (∀ n, Variation .H zH ⌈C₂*dy n⌉₊ (K*dy n^5*mD A s n) (fun y => rD W .H y n)
            (a n .H)) ∧
          ∀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε →
            |∑ x ∈ D with x ∈ G, ∑' n, (RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x)
              - ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
                  ∑' n, assigned Z G L₀ ⌈C₂*dy n⌉₊ (a n) y y' * dd Z G L₀ zF zH y y' else 0)|
            ≤ η*A √6*((D.filter (· ∉ G)).card + Mcount Z G D + Qct Z G L₀ zF zH D) := by
  obtain ⟨τ, κ₀, CS, CI, hτ0, hτ1, hκ0, hκ1, hCS, hCI, hS, hX⟩ := inputs
  obtain ⟨C₁, C₂, c, CL, hC2, hC12, hc, hCL, hLP⟩ :=
    long_pairs ⟨hτ0.le, hτ1⟩ hκ1 hCS hCI hS hX (by norm_num : (1:ℝ) ≤ 4)
  have hC20 : 0 < C₂ := by linarith
  have hC10 : 0 < C₁ := by linarith
  obtain ⟨Cm, hCm, Hone⟩ := one_scale hb hCL
  obtain ⟨Cv, hCv, Hvar⟩ := piece_variation hb hCL hC20
  obtain ⟨Ca, hCa, Hrv⟩ := RV_WD_bound hb
  obtain ⟨Cd, hCd, Hrd⟩ := rD_bounds hb
  obtain ⟨_, -, s₁, hs₁, Hbox⟩ := r0_near_S hb C₀
  -- the constants
  obtain ⟨c₃, h0, h1, h3, h3'⟩ : ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ ≤ 1 ∧ c₃ ≤ 1/(7200*CS*(C₂+1)^2) ∧
      c₃ ≤ min c (1/CL) :=
    ⟨min (min c (1/CL)) (min 1 (1/(7200*CS*(C₂+1)^2))), by positivity,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      min_le_left _ _⟩
  obtain ⟨Cb, hCb, hCb1, hCb2⟩ : ∃ Cb : ℝ, 0 < Cb ∧ Ca ≤ Cb ∧ Cd ≤ Cb :=
    ⟨max Ca Cd, lt_max_of_lt_left hCa, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨X, hX', hX0⟩ : ∃ X : ℝ, X = scaleConst Cm Cb Cv C₁ C₂ L₀ c₃ ∧ 0 < X :=
    ⟨_, rfl, by unfold scaleConst; positivity⟩
  obtain ⟨ρ₀, hρ0, hρ1, hρ2⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ τ/18 ∧ ρ₀ ≤ κ₀ :=
    ⟨min (τ/18) κ₀, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hcb : 0 < cb b := by unfold cb; positivity
  refine ⟨min (τ/2) (1/100), by positivity, C₂, hC20, Cv, fun η hη => ?_⟩
  obtain ⟨s₂, hs₂, Ht⟩ := tail_small hb 17 (show 0 < η/X by positivity)
  refine ⟨max (max 125 s₁) (max s₂ (cb b/ρ₀)), by positivity, fun s hs W A P h zF zH hF hH => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  -- the two relaxed crystals
  have hzq : ∀ q, Relx s W A P C₀ q (zOf zF zH q) := by rintro (_ | _); exacts [hF, hH]
  have hnear : ∀ q, ‖zOf zF zH q - (1,1)‖ < ρ₀ := fun q => by
    have e1 := (Hbox s k2 W A P h q _ (hzq q)).1
    unfold box at e1
    rw [mem_ball, dist_eq_norm] at e1
    refine e1.trans_le ?_
    rw [div_le_iff₀ hs0]
    rwa [div_le_iff₀ hρ0, mul_comm] at k4
  have hzn : ∀ q, ‖zOf zF zH q - (1,1)‖ < 1/1000 := fun q =>
    (hnear q).trans_le (hρ2.trans hκ1)
  have hadz : ∀ q, Adz q κ₀ (zOf zF zH q) := fun q =>
    ⟨(norm_fst_le _).trans ((hnear q).le.trans hρ2),
      (norm_snd_le _).trans ((hnear q).le.trans hρ2), (hzq q).diag⟩
  have hadz' : ∀ q, Adz q (1/1000) (zOf zF zH q) := fun q =>
    ⟨(hadz q).1.trans hκ1, (hadz q).2.1.trans hκ1, (hadz q).2.2⟩
  have hctx : ∀ q, Ctx q (zOf zF zH q) τ CS := fun q =>
    ⟨hadz' q, hτ0.le, hτ1, hCS, (hS q _ (hadz q)).1, hX q⟩
  have hβ : ∀ n q, ∃ β, LongAt q (zOf zF zH q) τ CS 4 C₁ C₂ c CL (dy n) β := fun n q =>
    exists_longAt (hLP q _ (hadz q)) (by linarith [two_le_dy n])
  choose β hβ using hβ
  have hvar : ∀ n q, Variation q (zOf zF zH q) ⌈C₂*dy n⌉₊ (Cv*dy n^5*mD A s n)
      (fun y => rD W q y n) (aD W q (zOf zF zH q) n ⌈C₂*dy n⌉₊ (β n q)) := fun n q =>
    Hvar s hs1 W A P h q _ τ CS C₁ c n (β n q) (hadz' q) (hzn q) (hβ n q)
  refine ⟨fun n q => aD W q (zOf zF zH q) n ⌈C₂*dy n⌉₊ (β n q), fun n => hvar n .F,
    fun n => hvar n .H, fun Λ Z G D r hr hcfg => ?_⟩
  have htol : Tol zF zH r (min (τ/2) (1/100)) L₀ τ CS :=
    ⟨by linarith, hL, min_le_right _ _, min_le_left _ _, hctx,
      fun q => (hnear q).le.trans hρ1, fun q => (hzn q).le⟩
  have hμ : ∀ n, 0 ≤ mD A s n := mD_nonneg h
  obtain ⟨t1, t2⟩ := Ht s k3 W A P h
  have key := tail_of_pieces (W := W) hcfg htol hCm.le hCb.le hCv.le hC2 hC12 hμ h0 h1 h3
    (fun n => ⟨fun q => (hvar n q).coef, fun x =>
        (Hrv s hs1 W A P h Z x hcfg.sep n).trans (by
          have := hμ n; have := dy_pos n; gcongr),
      fun q => (Hrd s hs1 W A P h q n _ (hzn q)).1.trans (by
          have := hμ n; have := dy_pos n; gcongr),
      fun q x hx E hE0 hE hG => by
        obtain ⟨Ψ, e1, e2, -, e3⟩ := Hone s hs1 W A P h q _ τ CS C₁ C₂ c n (β n q) (hadz' q)
          hC10.le (hβ n q) Z x E hx hE0
          (hE.trans (div_le_div_of_nonneg_right h3' (pow_pos (dy_pos n) 3).le)) hG
        exact ⟨Ψ, e1, e2, e3⟩⟩) t1
  refine key.trans ?_
  rw [← hX']
  have hT0 := defects_nonneg Z G D L₀ zF zH
  calc X*defects Z G D L₀ zF zH*∑' n, dy n^17*mD A s n
      ≤ X*defects Z G D L₀ zF zH*(η/X*A √6) := by gcongr
    _ = η*A √6*defects Z G D L₀ zF zH := by field_simp
    _ = _ := rfl

end Crystal.Tail
