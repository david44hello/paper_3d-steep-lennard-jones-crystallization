-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.ExactFitChart
public import Crystal.Paths.LabelGeometry
public import Crystal.Proofs.PurePatches

/-!
# Types, neighbours and lengths near a regular site

Near a site whose neighbours have its own type, the chart is a chart onto the pure crystal of this
type. The neighbours are the contacts of the chart, and the basal neighbours are the contacts in
the layer of the site.
-/

@[expose] public section
noncomputable section
namespace Crystal.Main
open Set
open Crystal.Branch (Ix Cr hcpH pt off)
open Crystal.Regular (bar q3 dq IsWord Ct isH)
open Crystal.Paths (dsq3)

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model} {x y : Point}

/-- The pure crystal of a type. -/
def kind (cubic : Bool) : Cr := if cubic then .F else .H

/-- The spacings of the relaxed crystal of a type. -/
def lengths (A : Model) (cubic : Bool) : ℝ × ℝ := if cubic then (A.zF, A.zF) else (A.z₁, A.z₂)

/-! ### Words -/

theorem word_of_congr {a b : ℤ → ℤ} (hb : IsWord b) (h : ∀ j, (3:ℤ) ∣ a j - b j) : IsWord a := by
  intro j hd
  have h1 := h j
  have h2 := h (j+1)
  exact hb j (by omega)

theorem word_of_neg {a b : ℤ → ℤ} (hb : IsWord b) (h : ∀ j, (3:ℤ) ∣ a j + b j) : IsWord a := by
  intro j hd
  have h1 := h j
  have h2 := h (j+1)
  exact hb j (by omega)

/-- The letters of the hexagonal crystal on the central layers. -/
theorem off_hex : off .H (-2) = 0 ∧ off .H (-1) = 1 ∧ off .H 0 = 0 ∧ off .H 1 = 1 ∧
    off .H 2 = 0 := by
  decide

/-- The two forms of the squared distance agree when the letters agree. -/
theorem q3_eq_dsq3 {a : ℤ → ℤ} {q : Cr} {i k : Ix} (hi : a i.2.2 = off q i.2.2)
    (hk : a k.2.2 = off q k.2.2) : q3 a i k = dsq3 q i k := by
  simp only [q3, Regular.p3, dsq3, hi, hk]

/-- The two forms of the sites agree when the letters agree. -/
theorem bar_eq_pt {a : ℤ → ℤ} {q : Cr} (z : ℝ × ℝ) {k : Ix} (hk : a k.2.2 = off q k.2.2) :
    bar a z k = pt q z k := by
  simp only [bar, pt, hk]

/-- Labels at unit distance at most two lie in the five central layers. -/
theorem layer_le_two {q : Cr} {k : Ix} (h : dsq3 q 0 k ≤ 12) : |k.2.2| ≤ 2 := by
  have h1 := Paths.planar_nonneg q 0 k
  simp only [Prod.snd_zero, sub_zero] at h1
  by_contra hn
  have h2 : 3 ≤ |k.2.2| := by omega
  nlinarith [sq_abs k.2.2]

/-! ### The type of a site -/

/-- The type of a chart is read off from the contacts of its centre. -/
theorem cubic_iff (hc : C.valid) {S : Set Point} (hx : x ∈ S) {cubic : Bool}
    (h : chartAt C S x cubic) : cubic = true ↔ ¬ isH S x := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  obtain ⟨σ, f, V, φ, s0, adj, typ, fx, φx, VS, full, inj, cod, onto, disp⟩ := h
  obtain ⟨ψ, c⟩ := chart_of_word hc hx fx φx VS full inj cod onto disp (word_letters adj)
    (by simp [s0]) (LinearIsometryEquiv.refl ℝ Point)
    (bar_letters σ)
  have e := c.isH_iff (by linarith) (by linarith) (i := 0)
    (by rw [Regular.q3_self]; push_cast; positivity)
  rw [c.base] at e
  rw [typ, e, not_iff_not]
  have h1 := (σ 1).isLt
  have h2 := (σ (-1)).isLt
  change σ (-1) = σ 1 ↔ (3:ℤ) ∣ ((σ (0+1)).val : ℤ) - ((σ (0-1)).val : ℤ)
  rw [zero_add, zero_sub, Fin.ext_iff]
  omega

/-- The neighbours of a regular site are its contacts. -/
theorem nbr_iff (hc : C.valid) (h : K.valid C U) (hy : y ∈ K.G) {a : ℤ → ℤ} {φ : Ix → Point}
    {r ε : ℝ} (c : Regular.Chart K.Z.sites y r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) (w : Point) :
    w ∈ K.nbr y ↔ Ct K.Z.sites y w := by
  have hyS := h.2.2.2.2.2.2.1 hy
  have hb := c.contacts_bijOn hr hε (i := 0) (by rw [Regular.q3_self]; push_cast; positivity)
  rw [c.base] at hb
  have card : {w | Ct K.Z.sites y w}.ncard = 12 := by
    rw [← hb.image_eq, hb.injOn.ncard_image, Regular.ncard_contacts c.word]
  have sub : (K.nbr y : Set Point) ⊆ {w | Ct K.Z.sites y w} := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := (h.2.2.2.2.2.2.2.2.1 y hyS v).mp hv
    refine ⟨hyS, h1, h2, ?_⟩
    have h4 := hc.1
    have h5 := hc.2.1
    have h6 := hc.2.2.1
    by_contra hn
    push Not at hn
    nlinarith
  have eq := eq_of_subset_of_ncard_le sub
    (by rw [card, ncard_coe_finset, (h.2.2.2.2.2.2.2.2.2.2.1 y hy).1])
    (finite_of_ncard_pos (by rw [card]; norm_num))
  exact Set.ext_iff.mp eq w

/-- If the neighbours of a regular site are regular of the same type, the site has a chart whose
word is the word of the pure crystal of this type on the five central layers. -/
theorem pure_word (hc : C.valid) (h : K.valid C U) (hy : y ∈ K.G)
    (same : ∀ w ∈ K.nbr y, w ∈ K.G ∧ K.cubic w = K.cubic y) :
    ∃ a φ, Regular.Chart K.Z.sites y C.collar C.ε a φ ∧
      ∀ j, |j| ≤ 2 → a j = off (kind (K.cubic y)) j := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  have site := h.2.2.2.2.2.2.1
  have hyS := site hy
  have chart := fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw).2
  obtain ⟨σ, f, V, φ, s0, adj, -, fx, φx, VS, full, inj, cod, onto, disp⟩ := chart y hy
  set b : ℤ → ℤ := fun j => ((σ j).val : ℤ) with hbdef
  have hbw : IsWord b := word_letters adj
  have b0 : b 0 = 0 := by simp [hbdef, s0]
  have bd : ∀ j, 0 ≤ b j ∧ b j ≤ 2 := fun j => by
    have := (σ j).isLt
    simp only [hbdef]
    omega
  obtain ⟨ψ, c⟩ := chart_of_word hc hyS fx φx VS full inj cod onto disp hbw b0
    (LinearIsometryEquiv.refl ℝ Point) (bar_letters σ)
  have dom : ∀ k, q3 b 0 k ≤ 3 → (q3 b 0 k : ℝ) ≤ 3*(C.collar-3)^2 := fun k hk => by
    have : (q3 b 0 k : ℝ) ≤ 3 := by exact_mod_cast hk
    nlinarith
  have t0 := c.isH_iff (by linarith) (by linarith) (dom 0 (by rw [Regular.q3_self]; norm_num))
  rw [c.base] at t0
  have w0 := hbw 0
  have w1 := hbw 1
  have w2 := hbw (-1)
  have w3 := hbw (-2)
  have near : ∀ k, q3 b 0 k = 3 → (isH K.Z.sites y ↔ (3:ℤ) ∣ b (k.2.2+1) - b (k.2.2-1)) := by
    intro k hk
    rw [← c.isH_iff (by linarith) (by linarith) (dom k hk.le)]
    have hct := (c.contacts_bijOn (by linarith) (by linarith)
      (dom 0 (by rw [Regular.q3_self]; norm_num))).mapsTo hk
    rw [c.base] at hct
    obtain ⟨h1, h2⟩ := same _ ((nbr_iff hc h hy c (by linarith) (by linarith) _).mpr hct)
    have e1 := cubic_iff hc hyS (chart y hy)
    have e2 := cubic_iff hc (site h1) (chart _ h1)
    rw [h2, e1] at e2
    exact not_iff_not.mp e2
  have bone : b 1 = 1 ∨ b 1 = 2 := by have := bd 1; norm_num at w0; omega
  have bneg : b (-1) = 1 ∨ b (-1) = 2 := by have := bd (-1); norm_num at w2; omega
  have t1 := near (-1, 0, 1) (by
    simp only [q3, Regular.p3, Prod.fst_zero, Prod.snd_zero, b0]
    rcases bone with e | e <;> rw [e] <;> norm_num)
  have t2 := near (-1, 0, -1) (by
    simp only [q3, Regular.p3, Prod.fst_zero, Prod.snd_zero, b0]
    rcases bneg with e | e <;> rw [e] <;> norm_num)
  have typ := cubic_iff hc hyS (chart y hy)
  have b2 := bd 2
  have b3 := bd (-2)
  norm_num at t0 t1 t2 w0 w1 w2 w3
  have split : ∀ j : ℤ, |j| ≤ 2 → j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := fun j hj => by
    rw [abs_le] at hj; omega
  rw [b0] at t1 t2 w0 w2
  have letters : (b 1 = 1 ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ off (kind (K.cubic y)) j - b j) ∨
      (b 1 = 2 ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ off (kind (K.cubic y)) j + b j) := by
    obtain ⟨o1, o2, o3, o4, o5⟩ := off_hex
    cases hq : K.cubic y
    · have hH : isH K.Z.sites y := by
        by_contra hn
        rw [typ.mpr hn] at hq
        exact absurd hq (by decide)
      have d0 := t0.mp hH
      have d1 := t1.mp hH
      have d2 := t2.mp hH
      change (_ ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ off .H j - b j) ∨
        (_ ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ off .H j + b j)
      refine bone.imp (fun e => ⟨e, fun j hj => ?_⟩) fun e => ⟨e, fun j hj => ?_⟩ <;>
        rcases split j hj with rfl | rfl | rfl | rfl | rfl <;> omega
    · have hH : ¬ isH K.Z.sites y := typ.mp hq
      have d0 := mt t0.mpr hH
      have d1 := mt t1.mpr hH
      have d2 := mt t2.mpr hH
      change (_ ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ j - b j) ∨ (_ ∧ ∀ j, |j| ≤ 2 → (3:ℤ) ∣ j + b j)
      refine bone.imp (fun e => ⟨e, fun j hj => ?_⟩) fun e => ⟨e, fun j hj => ?_⟩ <;>
        rcases split j hj with rfl | rfl | rfl | rfl | rfl <;> omega
  have o0 : off (kind (K.cubic y)) 0 = 0 := by cases K.cubic y <;> decide
  rcases letters with ⟨-, hl⟩ | ⟨-, hl⟩
  · let a : ℤ → ℤ := fun j => if |j| ≤ 2 then off (kind (K.cubic y)) j else b j
    have ha : ∀ j, (3:ℤ) ∣ a j - b j := fun j => by
      by_cases hj : |j| ≤ 2
      · simp only [a, ite_eq_left hj]; exact hl j hj
      · simp only [a, ite_eq_right hj, sub_self, dvd_zero]
    obtain ⟨ψ', c'⟩ := chart_of_word hc hyS fx φx VS full inj cod onto disp
      (word_of_congr hbw ha) (by simp [a, o0]) (LinearIsometryEquiv.refl ℝ Point)
      (by rw [bar_layers ha]; simp)
    exact ⟨a, ψ', c', fun j hj => ite_eq_left hj⟩
  · let a : ℤ → ℤ := fun j => if |j| ≤ 2 then off (kind (K.cubic y)) j else -b j
    have ha : ∀ j, (3:ℤ) ∣ a j + b j := fun j => by
      by_cases hj : |j| ≤ 2
      · simp only [a, ite_eq_left hj]; exact hl j hj
      · simp only [a, ite_eq_right hj, neg_add_cancel, dvd_zero]
    obtain ⟨ψ', c'⟩ := chart_of_word hc hyS fx φx VS full inj cod onto disp
      (word_of_neg hbw ha) (by simp [a, o0]) Geo.turn (bar_layers_turn ha)
    exact ⟨a, ψ', c', fun j hj => ite_eq_left hj⟩

/-! ### Basal contacts -/

/-- In a hexagonal star only contacts in the central layer have a contact at distance two. -/
theorem check_antipode : ∀ x ∈ ({1,2} : Finset ℤ), ∀ p ∈ Regular.star x x,
    ∀ p' ∈ Regular.star x x, 12 ≤ q3 (Regular.cw x x) p p' → p.2.2 = 0 := by decide +kernel

/-- In a hexagonal star the contacts in the central layer have an antipode. -/
theorem check_opposite : ∀ x ∈ ({1,2} : Finset ℤ), ∀ p ∈ Regular.star x x, p.2.2 = 0 →
    ∃ p' ∈ Regular.star x x, q3 (Regular.cw x x) p p' = 12 := by decide +kernel

/-- In a hexagonal layer the contacts with an antipode are those inside the layer. -/
theorem ideal_antipode {a : ℤ → ℤ} (ha : IsWord a) {i k : Ix}
    (ht : (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1)) (hk : q3 a i k = 3) :
    (k.2.2 = i.2.2 → ∃ m, q3 a i m = 3 ∧ q3 a k m = 12) ∧
      ∀ m, q3 a i m = 3 → 12 ≤ q3 a k m → k.2.2 = i.2.2 := by
  have h := Regular.isNormal_red ha i
  have hsub := (Regular.check_star_card _ h.one _ h.neg).2.2.1
  rw [Regular.contact_mv_iff ha] at hk
  rw [← Regular.red_eq_iff] at ht
  have h2 : ∀ q ∈ Regular.star (Regular.red a i 1) (Regular.red a i (-1)), |q.2.2| ≤ 1 :=
    fun q hq => Regular.layer_of_nearBox (hsub hq)
  rw [← ht] at hk h2
  constructor
  · intro hl
    obtain ⟨p, hp, e⟩ := check_opposite _ h.one _ hk (by rw [Regular.mv_layer, hl, sub_self])
    refine ⟨(Regular.mv a i).symm p, ?_, ?_⟩
    · rw [Regular.contact_mv_iff ha, Equiv.apply_symm_apply, ← ht]; exact hp
    · rw [← Regular.q3_mv a i, Equiv.apply_symm_apply, Regular.q3_cw h.zero (h2 _ hk) (h2 _ hp),
        ← ht]
      exact e
  · intro m hm hq
    rw [Regular.contact_mv_iff ha, ← ht] at hm
    rw [← Regular.q3_mv a i, Regular.q3_cw h.zero (h2 _ hk) (h2 _ hm), ← ht] at hq
    have := check_antipode _ h.one _ hk _ hm hq
    rw [Regular.mv_layer] at this
    omega

/-- The chart changes distances by at most twice its tolerance. -/
theorem chart_dist {Z : Set Point} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → Point}
    (c : Regular.Chart Z x r ε a φ) {k l : Ix} (hk : (q3 a 0 k : ℝ) ≤ 3*r^2)
    (hl : (q3 a 0 l : ℝ) ≤ 3*r^2) : |dist (φ k) (φ l) - dq a k l| ≤ 2*ε := by
  obtain ⟨g, hg⟩ := c.near
  have h3 := dist_dist_dist_le (g (φ k)) (g (φ l)) (bar a (1,1) k) (bar a (1,1) l)
  rw [g.dist_eq, Real.dist_eq] at h3
  exact h3.trans (by linarith [hg k hk, hg l hl])

/-- At a hexagonal site the contacts with a nearly antipodal contact are those inside the layer. -/
theorem antipode_iff {Z : Set Point} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → Point}
    (c : Regular.Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/100) {i k : Ix}
    (hi : (q3 a 0 i : ℝ) ≤ 3*(r-3)^2) (hH : isH Z (φ i)) (hk : q3 a i k = 3) :
    (∃ v, Ct Z (φ i) v ∧ dist (φ k) v > 1.95) ↔ k.2.2 = i.2.2 := by
  have hb := c.contacts_bijOn hr (by linarith) hi
  have hd : ∀ k, q3 a i k = 3 → (q3 a 0 k : ℝ) ≤ 3*r^2 := fun k hk =>
    Regular.dom_mono (by linarith) (by linarith) (Regular.dom_contact (by linarith) hi hk)
  obtain ⟨h1, h2⟩ := ideal_antipode c.word ((c.isH_iff hr (by linarith) hi).mp hH) hk
  constructor
  · rintro ⟨v, hv, hfar⟩
    obtain ⟨m, hm, rfl⟩ := hb.surjOn hv
    refine h2 m hm ?_
    have h3 := (abs_le.mp (chart_dist c (hd k hk) (hd m hm))).2
    have h4 := Regular.dq_sq a k m
    have h5 : (11:ℝ) < q3 a k m := by
      have : 1.93 < dq a k m := by linarith
      nlinarith
    have h6 : 11 < q3 a k m := by exact_mod_cast h5
    omega
  · intro hl
    obtain ⟨m, hm, e⟩ := h1 hl
    refine ⟨φ m, hb.mapsTo hm, ?_⟩
    have h3 := (abs_le.mp (chart_dist c (hd k hk) (hd m hm))).1
    have h4 := Regular.dq_sq a k m
    have h5 := Regular.dq_nonneg a k m
    rw [e] at h4
    have : 1.99 < dq a k m := by norm_num at h4 ⊢; nlinarith
    linarith

/-! ### Lengths -/

/-- The length of a contact in a pure crystal. -/
theorem pt_contact {q : Cr} {z : ℝ × ℝ} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) (hz : z.1^2 ≤ 3*z.2^2)
    {k l : Ix} (h : dsq3 q k l = 3) :
    dist (pt q z k) (pt q z l) = if l.2.2 = k.2.2 then z.1 else z.2 := by
  have e := Paths.dist_sq_pt_of_le (q := q) hz k l
  have p := Paths.planar_nonneg q k l
  rw [h] at e p
  split_ifs with hl
  · rw [hl, sub_self] at e
    refine (sq_eq_sq₀ dist_nonneg h1).mp ?_
    rw [e]; push_cast; ring
  · have hc : (l.2.2 - k.2.2)^2 = 1 := by
      have : l.2.2 - k.2.2 ≠ 0 := sub_ne_zero.mpr hl
      have : 0 < (l.2.2 - k.2.2)^2 := by positivity
      omega
    have hc' : ((l.2.2:ℝ) - k.2.2)^2 = 1 := by exact_mod_cast hc
    refine (sq_eq_sq₀ dist_nonneg h2).mp ?_
    rw [e, hc']; push_cast; ring

/-- If all sites near `y` are regular, of one type, and have the contact lengths of the relaxed
crystal of this type, then `y` is the centre of a chart without strain. -/
theorem goodAt (hc : C.valid) (h : K.valid C U) (hy : y ∈ K.Z.sites) {τ : ℝ} (hε : C.ε ≤ τ/2)
    (all : ∀ w ∈ K.Z.sites, dist w y ≤ 2.1 → w ∈ K.G ∧ K.cubic w = K.cubic y ∧
      ∀ v ∈ K.nbr w, dist w v = Patches.target K A w v)
    (h1 : 0 ≤ (lengths A (K.cubic y)).1) (h2 : 0 ≤ (lengths A (K.cubic y)).2)
    (hz : (lengths A (K.cubic y)).1^2 ≤ 3*(lengths A (K.cubic y)).2^2)
    (near : ∀ k, dsq3 (kind (K.cubic y)) 0 k ≤ 12 →
      dist (pt (kind (K.cubic y)) (1,1) k)
        (pt (kind (K.cubic y)) (lengths A (K.cubic y)) k) ≤ τ/2) :
    Paths.GoodAt (kind (K.cubic y)) (lengths A (K.cubic y)) K.Z.sites τ 0 y := by
  have collar : 9 ≤ C.collar := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have small : C.ε ≤ 1/100 := hc.2.2.2.2.2.2.2.1
  have hyG := (all y hy (by rw [dist_self]; norm_num)).1
  have chart := fun w hw => (h.2.2.2.2.2.2.2.2.2.2.1 w hw).2
  have same : ∀ w ∈ K.nbr y, w ∈ K.G ∧ K.cubic w = K.cubic y := fun w hw => by
    obtain ⟨-, e1, e2⟩ := (h.2.2.2.2.2.2.2.2.1 y hy w).mp hw
    have hd : dist w y ≤ 2.1 := by
      rw [dist_comm]
      have h4 := hc.2.1
      have h5 := hc.2.2.1
      by_contra hn
      push Not at hn
      nlinarith
    have := all w ((h.2.2.2.2.2.2.2.2.1 y hy w).mp hw).1 hd
    exact ⟨this.1, this.2.1⟩
  obtain ⟨a, φ, c, ha⟩ := pure_word hc h hyG same
  generalize hq : K.cubic y = cubic at *
  have a0 : a ((0 : Ix).2.2) = off (kind cubic) ((0 : Ix).2.2) := ha 0 (by norm_num)
  have ea : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → a k.2.2 = off (kind cubic) k.2.2 := fun hk =>
    ha _ (layer_le_two hk)
  have dom : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → (q3 a 0 k : ℝ) ≤ 3*2^2 := fun {k} hk => by
    rw [q3_eq_dsq3 a0 (ea hk)]
    have : (dsq3 (kind cubic) 0 k : ℝ) ≤ 12 := by exact_mod_cast hk
    linarith
  have dom' : ∀ {k}, dsq3 (kind cubic) 0 k ≤ 12 → (q3 a 0 k : ℝ) ≤ 3*C.collar^2 := fun hk =>
    Regular.dom_mono (by norm_num) (by linarith) (dom hk)
  refine ⟨φ, ⟨fun k hk => c.mem k (dom' hk), ?_, ?_, ?_⟩, c.base⟩
  · obtain ⟨g, hg⟩ := c.near
    refine ⟨g.symm, fun k hk => ?_⟩
    rw [← g.dist_eq, g.apply_symm_apply]
    have e1 := hg k (dom' hk)
    rw [bar_eq_pt _ (ea hk)] at e1
    linarith [near k hk, dist_triangle (g (φ k)) (pt (kind cubic) (1,1) k)
      (pt (kind cubic) (lengths A cubic) k)]
  · intro w hw hd
    rw [c.base] at hd
    by_cases e : w = y
    · exact ⟨0, Paths.self_mem_star _ _, by rw [c.base, e]⟩
    · have hb := c.contacts_bijOn (by linarith) (by linarith) (i := 0)
        (by rw [Regular.q3_self]; push_cast; positivity)
      rw [c.base] at hb
      obtain ⟨k, hk, rfl⟩ := hb.surjOn (show Ct K.Z.sites y w from
        ⟨hy, hw, Ne.symm e, by rw [dist_comm]; linarith⟩)
      refine ⟨k, Paths.mem_star.mpr ?_, rfl⟩
      have hk' : q3 a 0 k = 3 := hk
      have hl : |k.2.2| ≤ 1 := by
        rcases Regular.table c.word (show q3 a 0 k < 9 by omega) with t | t | t | t
        · omega
        · simpa using t.2
        · omega
        · omega
      rw [← q3_eq_dsq3 a0 (ha _ (hl.trans (by norm_num)))]
      exact hk'.le
  · intro k l hk hl hkl
    have hct : q3 a k l = 3 := by rw [q3_eq_dsq3 (ea hk) (ea hl)]; exact hkl
    have hC := (c.contact_iff (by linarith) (dom' hk) (dom' hl)).mpr hct
    have hdk := c.dist_base_le (by linarith) (by linarith) (by norm_num) (by linarith) (dom hk)
    obtain ⟨kG, kt, kl⟩ := all (φ k) (c.mem k (dom' hk)) (by linarith)
    have hC' : ∀ v, v ∈ K.nbr (φ k) ↔ Ct K.Z.sites (φ k) v := by
      obtain ⟨σ, f, V, ρ, s0, adj, -, fx, φx, VS, full, inj, cod, onto, disp⟩ := chart _ kG
      obtain ⟨ψ, c'⟩ := chart_of_word hc (c.mem k (dom' hk)) fx φx VS full inj cod onto disp
        (word_letters adj) (by simp [s0]) (LinearIsometryEquiv.refl ℝ Point)
        (bar_letters σ)
      exact nbr_iff hc h kG c' (by linarith) (by linarith)
    have hlen := kl (φ l) ((hC' _).mpr hC)
    rw [hlen, pt_contact h1 h2 hz hkl, Patches.target, kt]
    cases cubic
    · have hH : isH K.Z.sites (φ k) := by
        by_contra hn
        have := (cubic_iff hc (c.mem k (dom' hk)) (chart _ kG)).mpr hn
        rw [kt] at this
        exact absurd this (by decide)
      have hbas : K.basal (φ k) (φ l) ↔ l.2.2 = k.2.2 := by
        rw [← antipode_iff c (by linarith) small
          (Regular.dom_mono (by norm_num) (by linarith) (dom hk)) hH hct]
        simp only [Cut.basal, hC']
      by_cases e : l.2.2 = k.2.2
      · simp [lengths, hbas, e]
      · simp [lengths, hbas, e]
    · simp [lengths]

end Crystal.Main
