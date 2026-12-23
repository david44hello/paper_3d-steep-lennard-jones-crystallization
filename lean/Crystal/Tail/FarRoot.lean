-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.FarExpansion
public import Crystal.Tail.SwapRoots
public import Crystal.Paths.Inputs

/-! The truncated residual at regular sites far from all exceptional sites: comparison with the
relaxed crystal of the type of the site. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular
open Crystal.Paths (dsq3 star B EP Sym Lin Adz Feas mem_EP IsChart IsLab GoodAt Ctx LongPairs
  Labelled XB)
open Crystal.Patch (Variation)

seal B

variable {q : Cr} {z : ℝ × ℝ} {W A : ℝ → ℝ} {P K b s : ℝ} {β : Ix → Ix → Ix → Ix → ℝ} {m : ℕ}
  {Z G : Set E3} {x y : E3} {Ψ : Ix → E3} {τ E E' L₀ zF r ε : ℝ} {zH : ℝ × ℝ}
  {Λ : AddSubgroup E3} {D : Finset E3}

/-! ### Charts with a larger strain -/

theorem isChart_mono {i : Ix} {φ : Ix → E3} (h : IsChart q z Z τ E i φ) (hE : E ≤ E') :
    IsChart q z Z τ E' i φ :=
  ⟨h.mem, h.near, h.onto, fun k l h1 h2 h3 => (h.strain k l h1 h2 h3).trans hE⟩

theorem isLab_mono {i : Ix} {n : ℕ} (h : IsLab q z Z τ E i n Ψ) (hE : E ≤ E') :
    IsLab q z Z τ E' i n Ψ := fun j hj => by
  obtain ⟨ψ, h1, h2⟩ := h j hj
  exact ⟨ψ, isChart_mono h1 hE, h2⟩

/-! ### Strains near a site -/

/-- The squared strains of the contacts with one end within distance `R` of `x`. -/
def ballStrain (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (R : ℝ) (x : E3) : ℝ :=
  ∑ᶠ y ∈ Z ∩ closedBall x R, strainSq Z G L₀ zF zH y

/-- The reference lengths are close to `1`. -/
theorem refLen_near {t : ℝ} (h1 : |zF - 1| ≤ t) (h2 : ‖zH - (1,1)‖ ≤ t) (y y' : E3) :
    |refLen Z G L₀ zF zH y y' - 1| ≤ t := by
  have h3 : |zH.1 - 1| ≤ t := (norm_fst_le (zH - (1,1))).trans h2
  have h4 : |zH.2 - 1| ≤ t := (norm_snd_le (zH - (1,1))).trans h2
  unfold refLen
  split_ifs
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans h1
  · exact h3
  · exact h4
  · exact h1

/-- A contact with a regular end point has length close to `1`. -/
theorem contact_len (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {y y' : E3}
    (ht : tG Z G y y') : |dist y y' - 1| ≤ 2*ε := by
  have key : ∀ {y y'}, y ∈ G → Ct Z y y' → |dist y y' - 1| ≤ 2*ε := fun {y y'} hy hc => by
    obtain ⟨a, φ, hch⟩ := h.cha y hy
    have h1 := (hch.contacts_bijOn hr hε (i := 0) base_dom).surjOn
    rw [hch.base] at h1
    obtain ⟨k, hk, rfl⟩ := h1 hc
    obtain ⟨g, hg⟩ := hch.near
    have hk' : (q3 a 0 k : ℝ) ≤ 3*r^2 := by
      have : q3 a 0 k = 3 := hk
      rw [this]; push_cast; nlinarith
    have h2 := hg 0 base_dom
    have h3 := hg k hk'
    rw [hch.base] at h2
    have h4 := dist_dist_dist_le (g y) (g (φ k)) (bar a (1,1) 0) (bar a (1,1) k)
    rw [g.dist_eq, Real.dist_eq] at h4
    have h5 : dist (bar a (1,1) 0) (bar a (1,1) k) = 1 := dq_contact hk
    rw [h5] at h4
    linarith
  rcases ht.2 with hy | hy
  · exact key hy ht.1
  · rw [dist_comm]; exact key hy (Ct_symm ht.1)

/-- The strain of a contact with a regular end point is small. -/
theorem dd_small (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {t : ℝ}
    (h1 : |zF - 1| ≤ t) (h2 : ‖zH - (1,1)‖ ≤ t) {y y' : E3} (ht : tG Z G y y') :
    |dd Z G L₀ zF zH y y'| ≤ 2*ε + t := by
  have h3 := contact_len h hr hε ht
  have h4 := refLen_near (Z := Z) (G := G) (L₀ := L₀) h1 h2 y y'
  have e : dd Z G L₀ zF zH y y' = (dist y y' - 1) - (refLen Z G L₀ zF zH y y' - 1) := by
    unfold dd; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h3 h4)

/-- The squared strains near a site are small when all strains are small. -/
theorem ballStrain_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {R t : ℝ} (hR : 0 ≤ R)
    (h : ∀ y y', tG Z G y y' → |dd Z G L₀ zF zH y y'| ≤ t) (x : E3) :
    ballStrain Z G L₀ zF zH R x ≤ (4*R+2)^3*(125*t^2) := by
  have h1 : ∀ y, strainSq Z G L₀ zF zH y ≤ 125*t^2 := fun y => by
    have hf := tG_finite (G := G) hZ y
    unfold strainSq
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    refine (Finset.sum_le_card_nsmul _ _ (t^2) fun y' hy' => ?_).trans ?_
    · rw [Finite.mem_toFinset] at hy'
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h y y' hy') 2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
      have h2 := contact_count hZ y
      have h3 : hf.toFinset.card ≤ 125 := by
        rw [← ncard_eq_toFinset_card _ hf]
        exact (ncard_le_ncard (fun y' hy' => hy'.1) h2.1).trans h2.2
      exact_mod_cast h3
  obtain ⟨hf, hc⟩ := ball_count hZ x hR
  unfold ballStrain
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  refine (Finset.sum_le_card_nsmul _ _ (125*t^2) fun y _ => h1 y).trans ?_
  rw [nsmul_eq_mul, ← ncard_eq_toFinset_card _ hf]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### From a labelling to a chart -/

/-- A labelling of a large graph ball that is close to a rigid copy of the crystal is a chart. -/
theorem labelled_chart {t δ : ℝ} {g₀ : E3 ≃ᵢ E3} (hz : ‖z - (1,1)‖ ≤ t) (ht : t ≤ 1/1000)
    (hδ : δ ≤ 1/100) (h0 : Ψ 0 = x)
    (hmem : ∀ k ∈ B q 0 m, Ψ k ∈ Z) (hinj : InjOn Ψ (B q 0 m))
    (hcov : ∀ k, dist (pt q z 0) (pt q z k) ≤ 6 → k ∈ B q 0 m)
    (hsurj : ∀ y ∈ Z, dist y x ≤ 6 → ∃ k ∈ B q 0 m, Ψ k = y)
    (hd : ∀ k ∈ B q 0 m, dist (Ψ k) (g₀ (pt q z k)) ≤ δ) :
    Chart Z x 5 (δ + 25*t) (off q) Ψ := by
  have hz' : ‖z - (1,1)‖ ≤ 1/1000 := hz.trans ht
  have hq : ∀ i, (q3 (off q) 0 i : ℝ) = 3*nn q i := fun i => by
    have e1 := bar_dist_sq_one (off q) 0 i
    rw [← pt_eq_bar, pt_origin, dist_zero_left, norm_pt_one, Real.sq_sqrt (nn_nonneg q i)] at e1
    linarith
  have hdom : ∀ i, (q3 (off q) 0 i : ℝ) ≤ 3*5^2 → i ∈ B q 0 m := fun i hi => by
    refine hcov i ?_
    rw [pt_origin, dist_zero_left, norm_pt_eq hz' i]
    rw [hq] at hi
    have h1 := (sqd_bounds (q := q) hz' i).2
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  refine ⟨isWord_off q, h0, fun i hi => hmem i (hdom i hi),
    fun i hi k hk h => hinj (hdom i hi) (hdom k hk) h, fun y hy hyx => ?_,
    g₀.symm, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hsurj y hy (by linarith)
    refine ⟨k, ?_, rfl⟩
    have h1 := hd k hk
    have h2 := hd 0 (Paths.self_mem_B q 0 m)
    have h3 := dist_triangle4_left (g₀ (pt q z k)) (g₀ (pt q z 0)) (Ψ k) (Ψ 0)
    rw [g₀.dist_eq, pt_origin, dist_zero_right, norm_pt_eq hz' k] at h3
    rw [← h0] at hyx
    rw [pt_origin] at h2
    have h4 : √(sqd q k z) ≤ 4.1 := by
      have h5 : dist (g₀ 0) (Ψ 0) ≤ δ := by rw [dist_comm]; exact h2
      have h6 := dist_triangle4 (g₀ (pt q z k)) (Ψ k) (Ψ 0) (g₀ 0)
      rw [g₀.dist_eq, dist_zero_right, norm_pt_eq hz' k, dist_comm _ (Ψ k)] at h6
      linarith
    have h5 := (Real.sqrt_le_left (by norm_num)).1 h4
    have h6 := (sqd_bounds (q := q) hz' k).1
    rw [hq]
    linarith
  · have h1 := hd i (hdom i hi)
    have h2 := pt_near_unit hz (by linarith) hi
    have h3 : dist (g₀.symm (Ψ i)) (pt q z i) ≤ δ := by
      rw [← g₀.dist_eq, g₀.apply_symm_apply]; exact h1
    exact (dist_triangle _ _ _).trans (add_le_add h3 h2)

/-! ### Constants of the relaxed crystals -/

/-- The long-pair estimates at the scale of the first shells, with common constants for both
crystals. -/
theorem long_constants : ∃ τ κ CS C₁ C : ℝ, ∃ m : ℕ, 0 < τ ∧ 0 < κ ∧ κ ≤ 1/1000 ∧ 1 ≤ CS ∧
    0 < C₁ ∧ 0 < C ∧ 2 ≤ m ∧ ∃ c > 0, ∀ q z, Adz q κ z → Ctx q z τ CS ∧
      ∃ β : Ix → Ix → Ix → Ix → ℝ, (∀ x y k l, β x y k l = β x y l k) ∧
        (∀ π ∈ Sym q, ∀ x y k l, β (π x) (π y) (π k) (π l) = β x y k l) ∧ FarFeas q z m C β ∧
        ∀ (Z : Set E3) (E : ℝ) (φ₀ : Ix → E3), 0 ≤ E → E ≤ c → IsChart q z Z τ E 0 φ₀ →
          (∀ y ∈ Z, dist y (φ₀ 0) ≤ C₁ → GoodAt q z Z τ E y) →
          ∃ (Ψ : Ix → E3) (g₀ : E3 ≃ᵢ E3), Labelled q z Z τ E CS 0 m φ₀ Ψ g₀ ∧
            (∀ k, dist (pt q z 0) (pt q z k) ≤ 6 → k ∈ B q 0 m) ∧
            (∀ y ∈ Z, dist y (φ₀ 0) ≤ 6 → ∃ k ∈ B q 0 m, Ψ k = y) ∧
            (∀ j ∈ B q 0 m, dist (Ψ j) (g₀ (pt q z j)) ≤ C*E) ∧
            ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y - ∑ e ∈ EP q 0 m,
              β 0 y e.1 e.2*strain q z Ψ e.1 e.2| ≤ C*E^2 := by
  obtain ⟨τ, κ, CS, CI, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Paths.inputs
  obtain ⟨C₁, C₂, c, C, g1, g2, g3, g4, H⟩ := Paths.long_pairs ⟨h1.le, h2⟩ h4 h5 h6 h7 h8
    (by norm_num : (1:ℝ) ≤ 6)
  have hm : 2 ≤ ⌈C₂⌉₊ := by
    have : 1 < ⌈C₂⌉₊ := by rw [Nat.lt_ceil]; exact_mod_cast g1
    omega
  refine ⟨τ, κ, CS, C₁, C, ⌈C₂⌉₊, h1, h3, h4, h5, by linarith, g4, hm, c, g3,
    fun q z hz => ⟨⟨hz.mono h4, h1.le, h2, h5, (h7 q z hz).1, h8 q⟩, ?_⟩⟩
  obtain ⟨β, b1, b2, b3, b4⟩ := H q z hz 1 le_rfl
  simp only [mul_one, one_pow, div_one] at b3 b4
  have hza := hz.mono h4
  have hfar : ∀ x, ∀ y ∈ farIx (off q) x, y ≠ x ∧ dist (pt q z x) (pt q z y) ≤ 6 :=
    fun x y hy => by
      refine ⟨(far_ne hy).symm, ?_⟩
      have e1 := (abs_le.1 (Paths.dist_compare hza x y)).2
      have e2 : dist (pt q (1,1) x) (pt q (1,1) y) ≤ 3 := by
        have e3 := (dq_le_iff (off q) x y (by norm_num : (0:ℝ) ≤ 3)).2 (by
          have : (q3 (off q) x y : ℝ) ≤ 27 := by exact_mod_cast hy.2
          linarith)
        exact e3
      linarith
  refine ⟨β, b1, b2, fun x y hy => b3 x y (hfar x y hy).1 (hfar x y hy).2,
    fun Z E φ₀ hE hEc h0 hg => ?_⟩
  obtain ⟨Ψ, g₀, c1, c2, c3, c4, c5⟩ := b4 Z E 0 φ₀ hE hEc h0 hg
  refine ⟨Ψ, g₀, c1, c2, c3, c4, fun y hy => ?_⟩
  have := c5 y (hfar 0 y hy).1 (hfar 0 y hy).2
  rwa [dist_comm (Ψ y), dist_comm (pt q z y)] at this

/-! ### Good sites -/

/-- Without exceptional sites nearby, all sites near a regular site are centres of charts into the
relaxed crystal of its type. -/
theorem near_good (h : Cfg Λ Z G D r ε) (hr : 5 ≤ r) (hL : 0 ≤ L₀) (hε : ε ≤ 1/100)
    (hετ : ε ≤ τ/2) (hz : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ τ/18)
    (hz' : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ 1/1000) (hx : x ∈ G) {ρ : ℝ}
    (hB : ∀ w ∈ Bad Z G, L₀+ρ+3 < dist x w) (hy : y ∈ Z) (hyx : dist y x ≤ ρ)
    (hE : ∀ y' y'', tG Z G y' y'' → dist y' x ≤ ρ+2.1 → |dd Z G L₀ zF zH y' y''| ≤ E) :
    y ∈ G ∧ crOf Z y = crOf Z x ∧ GoodAt (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E y := by
  have hreg : ∀ w ∈ Z, dist w x ≤ ρ+2.1 → w ∈ G ∧ (isH Z w ↔ isH Z x) := fun w hw hd =>
    pure_region h hr hε (h.sub hx) (fun v hv => by have := hB v hv; linarith) hw hd
  obtain ⟨h1, h2⟩ := hreg y hy (by linarith)
  have h3 : crOf Z y = crOf Z x := by unfold crOf; simp only [h2]
  refine ⟨h1, h3, ?_⟩
  have h4 := good_at (zF := zF) (zH := zH) (E := E) (τ := τ) h hr hL h1 (fun w hw => by
      have e1 := hB w hw
      have e2 := dist_triangle_left x w y
      linarith) (fun y' y'' hc hd _ => by
      have e1 : dist y' x ≤ ρ+2.1 := by
        have := dist_triangle y' y x
        linarith
      exact hE y' y'' ⟨hc, Or.inl (hreg y' hc.1 e1).1⟩ e1) hε hετ (hz _) (hz' _)
  rwa [h3] at h4

/-- The images of the labels of a graph ball are close to the root. -/
theorem label_near (hc : Ctx q z τ s) (h : IsLab q z Z τ E 0 m Ψ) {k : Ix} (hk : k ∈ B q 0 m) :
    dist (Ψ k) (Ψ 0) ≤ 1.1*m := by
  have h1 := h.image hc.adm hc.t1 m.le_succ
  have h2 : Ψ k ∈ XB Z (Ψ 0) m := by rw [← h1]; exact mem_image_of_mem _ (Finset.mem_coe.2 hk)
  exact XB_dist h2

/-! ### Regular sites far from all exceptional sites -/

/-- At a regular site far from all exceptional sites the ideal site sum is that of the crystal of
its type. The truncated residual exceeds the value of the relaxed crystal by at least the first
variation in the strains of the contacts plus a prescribed multiple of the squared strains at the
site, up to a fixed multiple of the squared strains nearby. The fixed multiple does not depend on
the prescribed one. -/
theorem far_root {b : ℝ} (hb : 1 < b) (C₀ : ℝ) :
    ∃ (τ CS : ℝ) (m : ℕ) (R C₅ Ca E₀ : ℝ), 1 ≤ CS ∧ 2 ≤ m ∧ 1.1*m + 10 ≤ R ∧ 0 < C₅ ∧ 0 < Ca ∧
      0 < E₀ ∧ 72*CS*(2*m+2)^2*E₀ ≤ 1/50 ∧
      ∀ K > 0, ∃ ε₁ > 0, ε₁ ≤ 1/100 ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
        Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ a₀ : Cr → Ix → Ix → Ix → ℝ,
          (∀ q, Variation q (zOf zF zH q) m (Ca*s*A T0) (r0 W P q) (a₀ q)) ∧
          (∀ q, Ctx q (zOf zF zH q) τ CS) ∧
          ∀ L₀ ≥ 0, ∀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε → ∀ x ∈ G,
            ((∀ w ∈ Bad Z G, L₀+3 < dist x w) →
              GoodAt (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E₀ x) ∧
            ((∀ w ∈ Bad Z G, L₀+R < dist x w) →
              (∀ a φ, Chart Z x r ε a φ → Sid W a 0 = Sid W (off (crOf Z x)) 0) ∧
              ∃ Ψ, IsLab (crOf Z x) (zOf zF zH (crOf Z x)) Z τ E₀ 0 m Ψ ∧ Ψ 0 = x ∧
                ∑ e ∈ EP (crOf Z x) 0 m, a₀ (crOf Z x) 0 e.1 e.2
                    *dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)
                  + K/2*(1+P)*∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
                  - C₅*(1+P)*ballStrain Z G L₀ zF zH R x
                  ≤ Res0 W P Z x - r0 W P (crOf Z x) (zOf zF zH (crOf Z x))) := by
  have hρ := rhoC_pos
  obtain ⟨τ, κ, CS, C₁, C, m, hτ, hκ, hκ1, hCS, hC₁, hC, hm, c, hc, HL⟩ := long_constants
  obtain ⟨Ca, hCa, sa, hsa, HV⟩ := near_variation hb C₀ hC.le hm
  obtain ⟨N, hN, HN⟩ := exists_card
  obtain ⟨C₂, hC₂, s₂, hs₂, HB⟩ := exists_nearBd hb
  obtain ⟨C₃, hC₃, HC⟩ := cell_taylor hb
  have hC₂' : 0 ≤ C₂ := by linarith
  set Cq := N*(C₃*(Fintype.card (Ed tetLt) + Fintype.card (Ed octLt)) + C₂*(4*C^2+C)) with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  set R := C₁ + 1.1*m + 10 with hR
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set E₀ := min c (1/(3600*CS*(2*m+2)^2)) with hE₀
  have hE₀0 : 0 < E₀ := by positivity
  have hE₀1 : 72*CS*(2*m+2)^2*E₀ ≤ 1/50 := by
    have h1 : E₀ ≤ 1/(3600*CS*(2*m+2)^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨τ, CS, m, R, Cq+1, Ca, E₀, hCS, hm, by rw [hR]; linarith, by linarith, hCa, hE₀0,
    hE₀1, fun K hK => ?_⟩
  obtain ⟨δ, hδ, HK⟩ := coercive hb hK
  obtain ⟨sK, hsK, HK⟩ := HK (|C₀|) (abs_nonneg _)
  set Em := min E₀ (min δ (min (rhoC/2) (min (1/(200*C)) (rhoC/(2*C))))) with hEm
  have hEm0 : 0 < Em := by positivity
  have m1 : Em ≤ E₀ := min_le_left _ _
  have m2 : Em ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : Em ≤ rhoC/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : Em ≤ 1/(200*C) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have m5 : Em ≤ rhoC/(2*C) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  set Bn := (4*R+2)^3*125 with hBn
  have hBn1 : 1 ≤ Bn := by
    have : (1:ℝ) ≤ (4*R+2)^3 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨min (1/100) (min (τ/2) (Em/(3*Bn))), by positivity, min_le_left _ _,
    fun ε hε hε₁ => ?_⟩
  have e1 : ε ≤ 1/100 := hε₁.trans (min_le_left _ _)
  have e2 : ε ≤ τ/2 := hε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : 3*ε*Bn ≤ Em := by
    have := hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have e4 : 3*ε ≤ Em := (le_mul_of_one_le_right (by linarith) hBn1).trans e3
  have e5 : Bn*(3*ε)^2 ≤ Em^2 := by
    calc Bn*(3*ε)^2 = (3*ε*Bn)*(3*ε) := by ring
      _ ≤ Em*Em := mul_le_mul e3 e4 (by linarith) hEm0.le
      _ = Em^2 := by ring
  obtain ⟨CR, -, sR, hsR, HR⟩ := relx_facts hb C₀
    (κ := min κ (min (τ/18) (min (1/2000) (min (rhoC/50) ε)))) (by positivity)
  refine ⟨max sa (max s₂ (max sK sR)), by positivity, fun s hs W A P h zF zH hF hH => ?_⟩
  have s1 : sa ≤ s := (le_max_left _ _).trans hs
  have s2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have s3 : sK ≤ s := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs
  have s4 : sR ≤ s := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs
  have hrel : ∀ q, Relx s W A P C₀ q (zOf zF zH q) := fun q => by cases q; exacts [hF, hH]
  have hz := fun q => (HR s s4 W A P h q _ (hrel q)).1
  have hzA := fun q => (HR s s4 W A P h q _ (hrel q)).2.1
  have hzn := fun q => (HR s s4 W A P h q _ (hrel q)).2.2.1
  have t1 : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ τ/18 := fun q =>
    (hz q).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t2 : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ 1/2000 := fun q =>
    (hz q).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t3 : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ rhoC/50 := fun q => (hz q).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have t4 : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ ε := fun q => (hz q).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hzκ : ∀ q, Adz q κ (zOf zF zH q) := fun q => (hzA q).mono (min_le_left _ _)
  have hctx := fun q => (HL q _ (hzκ q)).1
  choose β b1 b2 b3 b4 using fun q => (HL q _ (hzκ q)).2
  refine ⟨fun q => aNear W P q (zOf zF zH q) (β q),
    fun q => HV s s1 W A P h q _ (hrel q) (β q) (b1 q) (b2 q) (b3 q), hctx,
    fun L₀ hL Λ Z G D r hr hcfg x hx => ?_⟩
  have hr5 : 5 ≤ r := by linarith
  have hzF : |zF - 1| ≤ ε := (norm_fst_le ((zF,zF) - ((1,1) : ℝ × ℝ))).trans (t4 .F)
  have hdd : ∀ y y', tG Z G y y' → |dd Z G L₀ zF zH y y'| ≤ 3*ε := fun y y' ht => by
    have := dd_small (L₀ := L₀) (zH := zH) hcfg hr5 (by linarith) hzF (t4 .H) ht
    linarith
  have hz' : ∀ q, ‖zOf zF zH q - (1,1)‖ ≤ 1/1000 := fun q => (t2 q).trans (by norm_num)
  refine ⟨fun hB => (near_good (ρ := 0) hcfg hr5 hL e1 e2 t1 hz' hx
    (fun w hw => by have := hB w hw; linarith) (hcfg.sub hx) (by simp)
    fun y y' ht _ => (hdd y y' ht).trans (e4.trans m1)).2.2, fun hB => ?_⟩
  set q := crOf Z x with hq
  set z := zOf zF zH q with hzq
  -- the strain near the site
  set S := ballStrain Z G L₀ zF zH R x with hS
  have hS0 : 0 ≤ S := ball_strain_nonneg x
  have hS1 : S ≤ Em^2 := by
    refine (ballStrain_le hcfg.sep hR0 hdd x).trans (le_trans (le_of_eq ?_) e5)
    rw [hBn]; ring
  set E := √S with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hE2 : E^2 = S := Real.sq_sqrt hS0
  have hEEm : E ≤ Em := by rw [hE, Real.sqrt_le_left hEm0.le]; exact hS1
  have hnear : ∀ y y', tG Z G y y' → dist y x ≤ R → |dd Z G L₀ zF zH y y'| ≤ E :=
    fun y y' ht hd => Real.abs_le_sqrt (dd_sq_le_ball hcfg hR0 ht hd)
  have hgood : ∀ y ∈ Z, dist y x ≤ C₁ → GoodAt q z Z τ E y := fun y hy hd =>
    (near_good hcfg hr5 hL e1 e2 t1 hz' hx
      (fun w hw => by have := hB w hw; rw [hR] at this; linarith) hy hd
      fun y y' ht hd' => hnear y y' ht (hd'.trans (by rw [hR]; linarith))).2.2
  obtain ⟨φ₀, hφ, hφ0⟩ := hgood x (hcfg.sub hx) (by rw [dist_self]; exact hC₁.le)
  obtain ⟨Ψ, g₀, hL1, hcov, hsurj, hdisp, hexp⟩ := b4 q Z E φ₀ hE0
    (hEEm.trans (m1.trans (min_le_left _ _))) hφ (by rw [hφ0]; exact hgood)
  rw [hφ0] at hsurj
  have hΨ0 : Ψ 0 = x := by rw [hL1.first 0 (Paths.self_mem_star q 0), hφ0]
  have hza := (hctx q).adm
  have hCE : C*E ≤ C*Em := mul_le_mul_of_nonneg_left hEEm hC.le
  have hCE1 : C*E ≤ 1/200 := by
    have := (le_div_iff₀ (by positivity)).1 m4
    linarith
  have hCE2 : C*E ≤ rhoC/2 := by
    have := (le_div_iff₀ (by positivity)).1 m5
    linarith
  -- the labelling as a chart
  have hmem : ∀ k ∈ B q 0 m, Ψ k ∈ Z := fun k hk => by
    obtain ⟨ψ, h1, h2⟩ := hL1.lab k hk
    rw [← h2 k (Paths.self_mem_star q k)]
    exact h1.mem k (by simp)
  have hBm : B q 0 m ⊆ B q 0 (m+1) := Paths.B_mono q 0 m.le_succ
  have hchart := labelled_chart (t := ‖z - (1,1)‖) (δ := C*E) le_rfl (hz' q) (by linarith)
    hΨ0 hmem (hL1.inj.mono fun k hk => Finset.mem_coe.2 (hBm hk)) hcov hsurj hdisp
  have hch1 : C*E + 25*‖z - (1,1)‖ ≤ 1/50 := by linarith [t2 q]
  have hch2 : C*E + 25*‖z - (1,1)‖ ≤ rhoC := by linarith [t3 q]
  refine ⟨fun a φ hch => Sid_eq_of_charts hch hchart hr5 le_rfl (by linarith) hch1 W,
    Ψ, isLab_mono hL1.lab (hEEm.trans m1), hΨ0, ?_⟩
  -- strains and reference lengths
  have hlab : ∀ k ∈ B q 0 m, dist (Ψ k) x ≤ 1.1*m := fun k hk => by
    rw [← hΨ0]; exact label_near (hctx q) hL1.lab hk
  have hfarB : ∀ y, dist y x ≤ 1.1*m → ∀ w ∈ Bad Z G, L₀ < dist y w := fun y hy w hw => by
    have h1 := hB w hw
    have h2 := dist_triangle_left x w y
    rw [hR] at h1
    linarith
  have hst : ∀ k ∈ B q 0 m, ∀ l ∈ B q 0 m, dsq3 q k l = 3 →
      dd Z G L₀ zF zH (Ψ k) (Ψ l) = strain q z Ψ k l ∧ tG Z G (Ψ k) (Ψ l) := fun k hk l hl hkl => by
    have h1 := label_contact hza (hctx q).t1 hL1.lab hk hkl
    refine ⟨label_dd hza (hctx q).t1 hL1.lab hk hkl fun w hw =>
      ⟨hfarB _ (hlab k hk) w hw, hfarB _ (hlab l hl) w hw⟩, h1, Or.inl ?_⟩
    exact mem_G_of_not_bad h1.1 fun hb' => by
      have := hfarB _ (hlab k hk) _ hb'
      rw [dist_self] at this
      linarith
  have hsE : ∀ e ∈ EP q 0 m, |strain q z Ψ e.1 e.2| ≤ E := fun e he => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_EP.1 he
    obtain ⟨h4, h5⟩ := hst e.1 h1 e.2 h2 h3
    rw [← h4]
    exact hnear _ _ h5 ((hlab _ h1).trans (by rw [hR]; linarith))
  have h0B := Paths.self_mem_B q 0 m
  have hct : ∀ k, dsq3 q 0 k = 3 → k ∈ B q 0 m ∧ (0,k) ∈ EP q 0 m := fun k hk => by
    have h1 := mem_ball_two (m := m) (show dsq3 q 0 k ≤ 6 by omega) hm
    exact ⟨h1, mem_EP.2 ⟨⟨h0B, h1⟩, hk⟩⟩
  have hdis : ∀ y ∈ farIx (off q) 0, |strain q z Ψ 0 y| ≤ 2*(C*E) := fun y hy => by
    have h1 : y ∈ B q 0 m := by
      refine hcov y ?_
      have h2 := (abs_le.1 (Paths.dist_compare hza 0 y)).2
      have h3 : dist (pt q (1,1) 0) (pt q (1,1) y) ≤ 3 :=
        (dq_le_iff (off q) 0 y (by norm_num : (0:ℝ) ≤ 3)).2 (by
          have : (q3 (off q) 0 y : ℝ) ≤ 27 := by exact_mod_cast hy.2
          linarith)
      linarith
    have h2 := hdisp y h1
    have h3 := hdisp 0 h0B
    have h4 := dist_dist_dist_le (Ψ 0) (Ψ y) (g₀ (pt q z 0)) (g₀ (pt q z y))
    rw [g₀.dist_eq, Real.dist_eq] at h4
    refine h4.trans ?_
    linarith
  obtain ⟨T1, T2, -, -⟩ := HC s (HB s s2 W A P h).s1 W A P h
  have hcoe : ∀ k, dsq3 q 0 k = 3 → K*(1+P)*strain q z Ψ 0 k^2 ≤ W (dist (Ψ 0) (Ψ k))
      - W (dz q z 0 k) - deriv W (dz q z 0 k)*strain q z Ψ 0 k := fun k hk => by
    have h1 := HK s s3 W A P h (dz q z 0 k) (strain q z Ψ 0 k)
      ((contact_near hza hk).trans (hzn q)) ((hsE _ (hct k hk).2).trans (hEEm.trans m2))
    have h2 : dz q z 0 k + strain q z Ψ 0 k = dist (Ψ 0) (Ψ k) := by unfold strain; ring
    rwa [h2] at h1
  have key := far_expand (K := K) hchart hch1 hch2 (t2 q) (t3 q) hza hm hN (HN q).2.1
    (HN q).2.2.1 (HN q).2.2.2 (HB s s2 W A P h) hC.le hC₂' hC₃.le T1 T2 hE0 (hEEm.trans m3) hCE1
    hsE hcoe hdis hexp
  -- back to the strains of the configuration
  have f1 : ∑ e ∈ EP q 0 m, aNear W P q z (β q) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2)
      = ∑ e ∈ EP q 0 m, aNear W P q z (β q) 0 e.1 e.2*strain q z Ψ e.1 e.2 :=
    Finset.sum_congr rfl fun e he => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_EP.1 he
      rw [(hst e.1 h1 e.2 h2 h3).1]
  have f2 : ∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
      = ∑ k ∈ fs (ctIx (off q) 0), strain q z Ψ 0 k^2 := by
    rw [hchart.contact_part le_rfl hch1 fun y => dd Z G L₀ zF zH x y^2,
      sum_fs (ctIx_finite (isWord_off q) 0)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_fs (ctIx_finite (isWord_off q) 0)] at hk
    have hk' : dsq3 q 0 k = 3 := by rw [dsq3_eq_q3]; exact hk
    rw [← (hst 0 h0B k (hct k hk').1 hk').1, hΨ0]
  have hP := (HB s s2 W A P h).P0
  have f3 : 0 ≤ (1+P)*S := mul_nonneg (by linarith) hS0
  change ∑ e ∈ EP q 0 m, aNear W P q z (β q) 0 e.1 e.2*dd Z G L₀ zF zH (Ψ e.1) (Ψ e.2) + _ - _ ≤ _
  rw [f1, f2]
  rw [hE2, ← hCq] at key
  linarith

end Crystal.Tail
