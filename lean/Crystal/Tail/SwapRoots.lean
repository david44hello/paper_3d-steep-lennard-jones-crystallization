-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.SwapTools
public import Crystal.Tail.IndexTransport
public import Crystal.Tail.Relabel

/-! Exchange of roots and contacts in a configuration: linear expressions in the contacts, summed
over the roots, are linear expressions in the contacts, and far from all defects their coefficients
are the total coefficients of the pure crystal. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Regular Crystal.Paths

/-- Labellings `Ψ x` of strain at most `E` around the sites `x` of an invariant set `N`, each into
the crystal of the type of the site. -/
structure RootLab (Λ : AddSubgroup E3) (Z N : Set E3) (D : Finset E3) (z : Cr → ℝ × ℝ)
    (τ CS E : ℝ) (m : ℕ) (Ψ : E3 → Ix → E3) : Prop where
  sep : Z.Pairwise fun x y => 0.99 ≤ dist x y
  rep : Regular.Reps Λ Z D
  sub : N ⊆ Z
  inv : ∀ l ∈ Λ, ∀ x ∈ N, l + x ∈ N
  ctx : ∀ q, Ctx q (z q) τ CS
  lab : ∀ x ∈ N, IsLab (crOf Z x) (z (crOf Z x)) Z τ E 0 m (Ψ x)
  base : ∀ x ∈ N, Ψ x 0 = x

/-- The coefficient of the pair `(y, y')` in the linear expression of the root `x`. -/
def rootCoef (Z N : Set E3) (m : ℕ) (a : Cr → Ix → Ix → Ix → ℝ) (Ψ : E3 → Ix → E3)
    (x y y' : E3) : ℝ :=
  if x ∈ N then ∑ e ∈ EP (crOf Z x) 0 m,
    a (crOf Z x) 0 e.1 e.2 * (if Ψ x e.1 = y ∧ Ψ x e.2 = y' then 1 else 0) else 0

/-- The coefficient of the pair `(y, y')` summed over all roots. -/
def totalCoef (Z N : Set E3) (m : ℕ) (a : Cr → Ix → Ix → Ix → ℝ) (Ψ : E3 → Ix → E3)
    (y y' : E3) : ℝ := ∑ᶠ x, rootCoef Z N m a Ψ x y y'

variable {Λ : AddSubgroup E3} {Z N : Set E3} {D : Finset E3} {z : Cr → ℝ × ℝ} {τ CS E : ℝ}
  {m : ℕ} {Ψ : E3 → Ix → E3} {a : Cr → Ix → Ix → Ix → ℝ} {K : Cr → ℝ} {x y y' : E3}

theorem RootLab.invariant (h : RootLab Λ Z N D z τ CS E m Ψ) : Invariant Λ Z :=
  invariant_of h.rep.inv

theorem RootLab.invariant_roots (h : RootLab Λ Z N D z τ CS E m Ψ) : Invariant Λ N :=
  invariant_of h.inv

/-! ### Support, size and invariance -/

/-- A pair with a nonzero coefficient at a root is a contact in the graph ball of the root. -/
theorem RootLab.rootCoef_support (h : RootLab Λ Z N D z τ CS E m Ψ)
    (hne : rootCoef Z N m a Ψ x y y' ≠ 0) : x ∈ N ∧ y ∈ XB Z x m ∧ Ct Z y y' := by
  unfold rootCoef at hne
  split_ifs at hne with hx
  · obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hc : Ψ x e.1 = y ∧ Ψ x e.2 = y' := by
      by_contra hcon
      rw [ite_eq_right hcon, mul_zero] at hne
      exact hne rfl
    obtain ⟨⟨h1, -⟩, h2⟩ := mem_EP.1 he
    have hc' := h.ctx (crOf Z x)
    refine ⟨hx, ?_, ?_⟩
    · have h3 := (h.lab x hx).image hc'.adm hc'.t1 m.le_succ
      rw [h.base x hx] at h3
      rw [← h3, ← hc.1]
      exact mem_image_of_mem _ (Finset.mem_coe.2 h1)
    · rw [← hc.1, ← hc.2]
      exact label_contact hc'.adm hc'.t1 (h.lab x hx) h1 h2
  · exact absurd rfl hne

theorem RootLab.root_near (h : RootLab Λ Z N D z τ CS E m Ψ)
    (hne : rootCoef Z N m a Ψ x y y' ≠ 0) : x ∈ ballPts h.sep y (1.1*m) := by
  obtain ⟨h1, h2, -⟩ := h.rootCoef_support hne
  refine mem_ballPts.2 ⟨h.sub h1, ?_⟩
  rw [dist_comm]
  exact XB_dist h2

theorem abs_rootCoef_le (ha : ∀ q, Coef q m (K q) (a q)) {K₀ : ℝ} (hK : ∀ q, K q ≤ K₀)
    (h0 : 0 ≤ K₀) : |rootCoef Z N m a Ψ x y y'| ≤ K₀ := by
  unfold rootCoef
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun e _ => ?_)
      (((ha _).l1 0).trans (hK _)))
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs <;> simp
  · simpa using h0

theorem RootLab.totalCoef_eq_sum (h : RootLab Λ Z N D z τ CS E m Ψ) :
    totalCoef Z N m a Ψ y y' = ∑ x ∈ ballPts h.sep y (1.1*m), rootCoef Z N m a Ψ x y y' :=
  finsum_eq_sum_of_support_subset _ fun _ hx => Finset.mem_coe.2 (h.root_near hx)

/-- The coefficients at the roots are invariant under the translations. -/
theorem RootLab.rootCoef_translate (h : RootLab Λ Z N D z τ CS E m Ψ)
    (ha : ∀ q, Coef q m (K q) (a q)) {l : E3} (hl : l ∈ Λ) (x y y' : E3) :
    rootCoef Z N m a Ψ (l + x) (l + y) (l + y') = rootCoef Z N m a Ψ x y y' := by
  unfold rootCoef
  by_cases hx : x ∈ N
  · have hlx := h.inv l hl x hx
    have h1 := h.lab _ hlx
    have h2 := h.lab x hx
    have h3 := crOf_translate h.invariant hl x
    rw [h3] at h1
    rw [ite_eq_left hlx, ite_eq_left hx, h3]
    have h4 := relabel (h.ctx _) (ha _) h1 (IsLab.translate (h.invariant l hl) h2)
      (by rw [h.base _ hlx, h.base x hx]) fun v v' => if v = l + y ∧ v' = l + y' then (1:ℝ) else 0
    rw [h4]
    simp only [add_right_inj]
  · rw [ite_eq_right hx, ite_eq_right (mt (h.invariant_roots l hl x).1 hx)]

/-! ### The exchange -/

/-- The linear expression of one root in terms of its coefficients. -/
theorem RootLab.root_sum (h : RootLab Λ Z N D z τ CS E m Ψ) (f : E3 → E3 → ℝ) (x : E3) :
    ∑ᶠ y, ∑ y' ∈ contacts h.sep y, rootCoef Z N m a Ψ x y y' * f y y'
      = if x ∈ N then ∑ e ∈ EP (crOf Z x) 0 m,
          a (crOf Z x) 0 e.1 e.2 * f (Ψ x e.1) (Ψ x e.2) else 0 := by
  by_cases hx : x ∈ N
  · have hc' := h.ctx (crOf Z x)
    rw [ite_eq_left hx, finsum_eq_sum_of_support_subset
      (s := (EP (crOf Z x) 0 m).image fun e => Ψ x e.1)]
    · unfold rootCoef
      simp only [ite_eq_left hx, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨⟨h1, -⟩, h2⟩ := mem_EP.1 he
      rw [Finset.sum_eq_single_of_mem (Ψ x e.1) (Finset.mem_image.2 ⟨e, he, rfl⟩),
        Finset.sum_eq_single_of_mem (Ψ x e.2)]
      · simp
      · exact (mem_contacts h.sep).2 (label_contact hc'.adm hc'.t1 (h.lab x hx) h1 h2)
      · intro y' _ hne
        rw [ite_eq_right fun hcon => hne hcon.2.symm]
        ring
      · intro y _ hne
        refine Finset.sum_eq_zero fun y' _ => ?_
        rw [ite_eq_right fun hcon => hne hcon.1.symm]
        ring
    · intro y hy
      obtain ⟨y', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have h2 : rootCoef Z N m a Ψ x y y' ≠ 0 := left_ne_zero_of_mul h1
      unfold rootCoef at h2
      rw [ite_eq_left hx] at h2
      obtain ⟨e, he, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨e, he, ?_⟩
      by_contra hcon
      rw [ite_eq_right fun hh => hcon hh.1, mul_zero] at h3
      exact h3 rfl
  · rw [ite_eq_right hx]
    unfold rootCoef
    simp only [ite_eq_right hx, zero_mul, Finset.sum_const_zero, finsum_zero]

/-- Exchange of the sum over the roots of a period and the sum over the contacts of a period. -/
theorem RootLab.exchange (h : RootLab Λ Z N D z τ CS E m Ψ) (ha : ∀ q, Coef q m (K q) (a q))
    {f : E3 → E3 → ℝ} (hf : ∀ l ∈ Λ, ∀ y y', f (l + y) (l + y') = f y y') :
    ∑ x ∈ D with x ∈ N, ∑ e ∈ EP (crOf Z x) 0 m,
        a (crOf Z x) 0 e.1 e.2 * f (Ψ x e.1) (Ψ x e.2)
      = ∑ y ∈ D, ∑ᶠ y', totalCoef Z N m a Ψ y y' * f y y' := by
  set u : E3 → E3 → ℝ := fun x y => ∑ y' ∈ contacts h.sep y, rootCoef Z N m a Ψ x y y' * f y y'
    with hu
  have hne : ∀ x y, u x y ≠ 0 → x ∈ ballPts h.sep y (1.1*m) ∧ x ∈ Z ∧ y ∈ Z := fun x y hxy => by
    obtain ⟨y', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have h2 := left_ne_zero_of_mul h1
    have h3 := h.rootCoef_support h2
    exact ⟨h.root_near h2, h.sub h3.1, h3.2.2.1⟩
  have hinv : ∀ l ∈ Λ, ∀ x y, u (l + x) (l + y) = u x y := fun l hl x y => by
    simp only [hu]
    symm
    refine Finset.sum_bij (fun y' _ => l + y') (fun y' hy' => ?_) (fun y' _ y'' _ he => ?_)
      (fun y' hy' => ?_) fun y' _ => ?_
    · rw [mem_contacts] at hy' ⊢
      exact (h.invariant.ct hl _ _).2 hy'
    · exact add_left_cancel he
    · refine ⟨-l + y', ?_, by simp⟩
      rw [mem_contacts] at hy' ⊢
      rwa [← h.invariant.ct hl, add_neg_cancel_left]
    · rw [h.rootCoef_translate ha hl, hf l hl]
  have key := (Geo.mass_transport_of_finite (u := u) ⟨h.rep.sub, h.rep.inv, h.rep.rep⟩ hinv
    (fun x y hxy => (hne x y hxy).2) fun x _ => ?_).2
  · rw [Finset.sum_filter]
    calc _ = ∑ x ∈ D, ∑ᶠ y, u x y :=
          Finset.sum_congr rfl fun x _ => (h.root_sum f x).symm
      _ = ∑ y ∈ D, ∑ᶠ x, u x y := key
      _ = _ := Finset.sum_congr rfl fun y _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := ballPts h.sep y (1.1*m)) _
      fun x hx => Finset.mem_coe.2 (hne x y hx).1,
      finsum_eq_sum_of_support_subset (s := contacts h.sep y)]
    · simp only [hu]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y' _ => by rw [h.totalCoef_eq_sum, Finset.sum_mul]
    · intro y' hy'
      have h1 := left_ne_zero_of_mul (Function.mem_support.1 hy')
      rw [h.totalCoef_eq_sum] at h1
      obtain ⟨x, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact Finset.mem_coe.2 ((mem_contacts h.sep).2 (h.rootCoef_support h2).2.2)
  · refine (finite_ball h.sep x (1.1*m)).subset fun y hy => ?_
    have h1 := hne x y hy
    refine ⟨h1.2.2, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact (mem_ballPts.1 h1.1).2

/-! ### Far from the defects -/

/-- If all sites near `y` are centres of charts and all roots near `y` contribute, then the total
coefficient of a contact of `y` is that of the pure crystal at the corresponding contact of `0`. -/
theorem RootLab.totalCoef_far (h : RootLab Λ Z N D z τ CS E m Ψ) (ha : ∀ q, Coef q m (K q) (a q))
    (hE : 0 ≤ E) (hH : 72*CS*(2*m+2)^2*E ≤ 1/50) {q : Cr} (hy : y ∈ Z)
    (hg : ∀ w ∈ Z, dist w y ≤ 1.02*(2*m+1) → GoodAt q (z q) Z τ E w)
    (hN : ∀ x ∈ Z, dist x y ≤ 1.1*m → x ∈ N) (hc : Ct Z y y') :
    ∃ l, dsq3 q 0 l = 3 ∧ totalCoef Z N m a Ψ y y' = alph q m (a q) 0 l ∧
      (q = .H → (isBasal Z y y' ↔ l.2.2 = 0)) := by
  have hq := h.ctx q
  obtain ⟨φ₀, h0, hφ⟩ := hg y hy (by rw [dist_self]; positivity)
  obtain ⟨Φ, g₀, hL⟩ := labelling (m := 2*m) hq hE (by push_cast; exact hH) h0
    fun w hw hd => hg w hw (by rw [hφ] at hd; push_cast at hd; exact hd)
  have hΦ : Φ 0 = y := by rw [hL.first 0 (self_mem_star q 0), hφ]
  have h0m : (0 : Ix) ∈ B q 0 (2*m) := self_mem_B q 0 _
  -- the contact in labels
  obtain ⟨k, hk, hkw⟩ := chart_exists_contact hq.adm hq.t1 h0 (by rw [hφ]; exact hc)
  have hΦk : Φ k = y' := by rw [hL.first k (Paths.mem_star.2 hk.le), hkw]
  have hkB : k ∈ B q 0 (2*m+1) := mem_B_succ.2 ⟨0, h0m, Paths.mem_star.2 hk.le⟩
  have hB : B q 0 m ⊆ B q 0 (2*m) := B_mono q 0 (by omega)
  have hB1 : B q 0 (2*m) ⊆ B q 0 (2*m+1) := B_mono q 0 (by omega)
  refine ⟨k, hk, ?_, fun hqH => ?_⟩
  swap
  · subst hqH
    have h1 := label_isBasal hq.adm hq.t1 hL.lab h0m hk
    rw [hΦ, hΦk] at h1
    simpa using h1
  -- the roots that contribute are the images of a graph ball
  have himg : Φ '' (B q 0 m) = XB Z y m := by
    have h1 := hL.image m (by omega)
    rwa [hφ] at h1
  have hsupp : Function.support (fun x => rootCoef Z N m a Ψ x y y')
      ⊆ ((B q 0 m).image Φ : Finset E3) := fun x hx => by
    obtain ⟨h1, h2, -⟩ := h.rootCoef_support hx
    rw [Finset.coe_image, himg]
    exact XB_symm (h.sub h1) h2
  rw [totalCoef, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun i hi j hj hij =>
    hL.inj (Finset.mem_coe.2 (hB1 (hB hi))) (Finset.mem_coe.2 (hB1 (hB hj))) hij, alph]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hxX : Φ i ∈ XB Z y m := by rw [← himg]; exact mem_image_of_mem _ (Finset.mem_coe.2 hi)
  have hxN : Φ i ∈ N := hN _ (XB_sub hy m hxX) (XB_dist hxX)
  have hxq : crOf Z (Φ i) = q := label_crOf hq.adm hq.t1 hL.lab (hB hi)
  have hiB : B q i m ⊆ B q 0 (2*m) := by
    have := B_subset hi m
    rwa [← two_mul] at this
  have h1 := h.lab _ hxN
  rw [hxq] at h1
  unfold rootCoef
  rw [ite_eq_left hxN, hxq]
  have h2 := relabel hq (ha q) h1 (hL.lab.restrict hiB) (by rw [h.base _ hxN])
    fun v v' => if v = y ∧ v' = y' then (1:ℝ) else 0
  rw [h2]
  -- by injectivity only one pair of labels is left
  have hiff : ∀ e ∈ EP q i m, (Φ e.1 = y ∧ Φ e.2 = y') ↔ e = (0, k) := fun e he => by
    obtain ⟨⟨h3, h4⟩, -⟩ := mem_EP.1 he
    rw [← hΦ, ← hΦk, hL.inj.eq_iff (Finset.mem_coe.2 (hB1 (hiB h3))) (Finset.mem_coe.2 (hB1 h0m)),
      hL.inj.eq_iff (Finset.mem_coe.2 (hB1 (hiB h4))) (Finset.mem_coe.2 hkB)]
    exact (Prod.ext_iff (x := e) (y := (0, k))).symm
  rw [Finset.sum_congr rfl fun e he => by rw [if_congr (hiff e he) rfl rfl]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · exact ((ha q).supp i 0 k h5).symm

/-- Exchange of roots and contacts. The linear expressions of the roots in `N` add up to one linear
expression in the contacts of a period. Its coefficients vanish except on contacts near a root, they
are bounded, and at a site far from all defects they are the total coefficients of the pure
crystal. -/
theorem swap_roots (h : RootLab Λ Z N D z τ CS E m Ψ) (ha : ∀ q, Coef q m (K q) (a q)) {K₀ : ℝ}
    (hK : ∀ q, K q ≤ K₀) (h0 : 0 ≤ K₀) : ∃ ah : E3 → E3 → ℝ,
    (∀ f : E3 → E3 → ℝ, (∀ l ∈ Λ, ∀ y y', f (l + y) (l + y') = f y y') →
      ∑ x ∈ D with x ∈ N, ∑ e ∈ EP (crOf Z x) 0 m,
          a (crOf Z x) 0 e.1 e.2 * f (Ψ x e.1) (Ψ x e.2)
        = ∑ y ∈ D, ∑ᶠ y', ah y y' * f y y') ∧
    (∀ y y', ah y y' ≠ 0 → Ct Z y y' ∧ ∃ x ∈ N, dist x y ≤ 1.1*m) ∧
    (∀ y y', |ah y y'| ≤ K₀*(4.4*m+2)^3) ∧
    ∀ q, ∀ y ∈ Z, 0 ≤ E → 72*CS*(2*m+2)^2*E ≤ 1/50 →
      (∀ w ∈ Z, dist w y ≤ 1.02*(2*m+1) → GoodAt q (z q) Z τ E w) →
      (∀ x ∈ Z, dist x y ≤ 1.1*m → x ∈ N) → ∀ y', Ct Z y y' →
      ∃ l, dsq3 q 0 l = 3 ∧ ah y y' = alph q m (a q) 0 l ∧
        (q = .H → (isBasal Z y y' ↔ l.2.2 = 0)) := by
  refine ⟨totalCoef Z N m a Ψ, fun f hf => h.exchange ha hf, fun y y' hne => ?_, fun y y' => ?_,
    fun q y hy hE hH hg hN y' hc => h.totalCoef_far ha hE hH hy hg hN hc⟩
  · rw [h.totalCoef_eq_sum] at hne
    obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h2 := h.rootCoef_support h1
    exact ⟨h2.2.2, x, h2.1, (mem_ballPts.1 hx).2⟩
  · rw [h.totalCoef_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ K₀
      fun x _ => abs_rootCoef_le ha hK h0).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ((card_ballPts h.sep y (by positivity)).trans_eq ?_) h0
    ring

end Crystal.Tail
