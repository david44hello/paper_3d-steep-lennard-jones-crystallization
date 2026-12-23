-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.PureCells
public import Crystal.Branch.IndexShells
public import Crystal.Branch.TermBounds
public import Crystal.Branch.UnitCondition

/-! The residual of a site of a stacking with bond lengths close to one, and its value in the two
pure crystals. -/

@[expose] public section
noncomputable section
open Real Metric Set
open scoped Classical
namespace Crystal.Regular
open Crystal.Branch

variable {a : ℤ → ℤ} {z : ℝ × ℝ}

/-! ### The parts of the residual -/

/-- The contacts contribute their Taylor remainders. -/
theorem NearOne.res_contacts (hz : NearOne z) (ha : IsWord a) (W : ℝ → ℝ) (i : Ix) :
    ∑ᶠ y ∈ {y | Ct (range (bar a z)) (bar a z i) y}, FF W (dist (bar a z i) y)
      = 6*FF W z.1 + 6*FF W z.2 := by
  rw [← hz.sum_contacts ha (FF W) i]
  exact (finsum_mem_eq_of_bijOn _ (hz.contacts_bijOn ha i) fun _ _ => rfl).symm

/-- The value of a tetrahedron. -/
theorem NearOne.DC_tet (hz : NearOne z) (ha : IsWord a) (W : ℝ → ℝ) (P : ℝ) {T : Finset Ix}
    (hT : idTet a T) : DC W P (range (bar a z)) (T.image (bar a z)) / (T.image (bar a z)).card
      = P*(z.1^2*(hcpH z*√(3/2))*(√2/12) - √2/12 - √2/24*(3*(z.1-1) + 3*(z.2-1)))/4 := by
  have hc : (T.image (bar a z)).card = 4 := by
    rw [Finset.card_image_of_injective _ (hz.injective ha), hT.1]
  obtain ⟨i, hi⟩ : T.Nonempty := by rw [← Finset.card_pos, hT.1]; norm_num
  obtain ⟨h1, h2⟩ := (ideal_tet ha i).2 T hT hi
  unfold DC
  rw [hc, ite_eq_left rfl, hz.eSum_image ha, h1, h2, vol_tet ha z hT]
  push_cast
  ring

/-- The value of an octahedron. -/
theorem NearOne.DC_oct (hz : NearOne z) (ha : IsWord a) (W : ℝ → ℝ) (P : ℝ) {T : Finset Ix}
    (hT : idOct a T) : DC W P (range (bar a z)) (T.image (bar a z)) / (T.image (bar a z)).card
      = (P*(z.1^2*(hcpH z*√(3/2))*(√2/3) - √2/3 - √2/12*(6*(z.1-1) + 6*(z.2-1)))
        + 3*(W √(z.1^2+z.2^2) - W √2) - √2*deriv W √2/4*(6*(z.1-1) + 6*(z.2-1)))/6 := by
  have hc : (T.image (bar a z)).card = 6 := by
    rw [Finset.card_image_of_injective _ (hz.injective ha), hT.1]
  obtain ⟨i, hi⟩ : T.Nonempty := by rw [← Finset.card_pos, hT.1]; norm_num
  obtain ⟨h1, h2, -⟩ := (ideal_oct ha i).2 T hT hi
  unfold DC
  rw [hc, ite_eq_right (by norm_num), hz.eSum_image ha, h1, h2, vol_oct ha z hT,
    hz.oSum_image ha _ hT]
  push_cast
  ring

/-- The cells at a site: eight tetrahedra and six octahedra. -/
theorem NearOne.res_cells (hz : NearOne z) (ha : IsWord a) (W : ℝ → ℝ) (P : ℝ) (i : Ix) :
    ∑ᶠ S ∈ {S | (isTet (range (bar a z)) S ∨ isOct (range (bar a z)) S) ∧ bar a z i ∈ S},
        DC W P (range (bar a z)) S / S.card
      = P*(hcpVol z - √2/2) - P*(3*√2/4)*((z.1-1) + (z.2-1))
        + 3*(W √(z.1^2+z.2^2) - W √2) - 3*√2/2*deriv W √2*((z.1-1) + (z.2-1)) := by
  rw [hz.sum_cells ha i (G := fun S => DC W P (range (bar a z)) S / S.card)
    (fun T hT => hz.DC_tet ha W P hT) (fun T hT => hz.DC_oct ha W P hT), hcpVol_eq]
  ring

/-- The remaining sites, labelled. -/
def NearOne.restEquiv (hz : NearOne z) (ha : IsWord a) (i : Ix) :
    {k : Ix // k ≠ i ∧ q3 a i k ≠ 3 ∧ q3 a i k ≠ 6} ≃
      {y // y ∈ range (bar a z) ∧ y ≠ bar a z i ∧ ¬ Ct (range (bar a z)) (bar a z i) y ∧
        ¬ Opp (range (bar a z)) (bar a z i) y} :=
  Equiv.ofBijective (fun k => ⟨bar a z k, mem_range_self _, (hz.injective ha).ne k.2.1,
      fun h => k.2.2.1 ((hz.ct_iff ha i k).1 h), fun h => k.2.2.2 ((hz.opp_iff ha i k).1 h)⟩)
    ⟨fun k k' h => Subtype.ext (hz.injective ha (congrArg Subtype.val h)), by
      rintro ⟨_, ⟨k, rfl⟩, h1, h2, h3⟩
      exact ⟨⟨k, fun h => h1 (by rw [h]), fun h => h2 ((hz.ct_iff ha i k).2 h),
        fun h => h3 ((hz.opp_iff ha i k).2 h)⟩, rfl⟩⟩

/-- The site sum over all other sites, split into contacts, partners and the rest. -/
theorem NearOne.sum_split (hz : NearOne z) (ha : IsWord a) (W : ℝ → ℝ) (i : Ix)
    (hW : Summable fun k : {k : Ix // k ≠ i} => W (dist (bar a z i) (bar a z k))) :
    ∑' k : {k : Ix // k ≠ i}, W (dist (bar a z i) (bar a z k))
      = 6*W z.1 + 6*W z.2 + 6*W √(z.1^2+z.2^2)
        + ∑' y : {y // y ∈ range (bar a z) ∧ y ≠ bar a z i ∧
            ¬ Ct (range (bar a z)) (bar a z i) y ∧ ¬ Opp (range (bar a z)) (bar a z i) y},
          W (dist (bar a z i) y) := by
  have f3 : {k | q3 a i k = 3}.Finite := finite_of_ncard_ne_zero (by rw [ncard_contacts ha]; norm_num)
  have f6 : {k | q3 a i k = 6}.Finite := finite_of_ncard_ne_zero (by rw [ncard_partners ha]; norm_num)
  have hd : Disjoint f3.toFinset f6.toFinset := by
    rw [Finset.disjoint_left]
    intro k h h'
    rw [Finite.mem_toFinset, mem_ofPred_eq] at h h'
    omega
  have h1 : ∀ k : Ix, k ≠ i ↔ k ∈ f3.toFinset ∪ f6.toFinset ∨
      (k ≠ i ∧ q3 a i k ≠ 3 ∧ q3 a i k ≠ 6) := by
    intro k
    rw [Finset.mem_union, Finite.mem_toFinset, Finite.mem_toFinset, mem_ofPred_eq, mem_ofPred_eq]
    constructor
    · tauto
    · rintro ((h | h) | h)
      · rintro rfl; rw [q3_self] at h; omega
      · rintro rfl; rw [q3_self] at h; omega
      · exact h.1
  rw [tsum_split h1 (fun k hk h => by
      rw [Finset.mem_union, Finite.mem_toFinset, Finite.mem_toFinset] at hk
      exact hk.elim h.2.1 h.2.2) (g := fun k => W (dist (bar a z i) (bar a z k))) hW,
    Finset.sum_union hd, ← finsum_mem_eq_finite_toFinset_sum _ f3,
    ← finsum_mem_eq_finite_toFinset_sum _ f6, hz.sum_contacts ha W i,
    finsum_const_on (c := W √(z.1^2+z.2^2)) (by rw [ncard_partners ha]; norm_num)
      fun k hk => by rw [hz.dist_partner ha hk], ncard_partners ha,
    ← (hz.restEquiv ha i).tsum_eq]
  rfl

/-- The residual of a site of a stacking with bond lengths close to one: the pressure times the
volume of a site plus half its site sum, minus a constant. -/
theorem NearOne.res_eq (hz : NearOne z) (ha : IsWord a) {W : ℝ → ℝ} {P : ℝ} (i : Ix)
    (hW : Summable fun k : {k : Ix // k ≠ i} => W (dist (bar a z i) (bar a z k)))
    (hU : 3*(1/√2)*P = -6*deriv W 1 - 3*√2*deriv W √2) :
    Res W P (range (bar a z)) (bar a z i)
      = P*hcpVol z + 1/2*∑' k : {k : Ix // k ≠ i}, W (dist (bar a z i) (bar a z k))
        - (6*W 1 + 3*W √2 + P/√2) := by
  have h2 : 1/√2 = √2/2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_self_sqrt (by norm_num)]
    norm_num
  unfold Res
  rw [hz.res_contacts ha, hz.res_cells ha, hz.sum_split ha W i hW, div_eq_mul_one_div P, h2]
  rw [h2] at hU
  unfold FF
  linear_combination (-((z.1-1) + (z.2-1))/2)*hU

/-! ### The pure crystals -/

theorem pt_eq_bar (q : Cr) (z : ℝ × ℝ) : pt q z = bar (off q) z := rfl

theorem pt_origin (q : Cr) (z : ℝ × ℝ) : pt q z 0 = 0 := by
  ext j
  cases q <;> fin_cases j <;> simp [pt, off]

/-- All sites of a pure crystal see the same distances. -/
theorem exists_relabel (q : Cr) (hz : z.1^2 ≤ 3*z.2^2) (i : Ix) :
    ∃ e : Ix ≃ Ix, e 0 = i ∧ ∀ k, dist (pt q z i) (pt q z (e k)) = ‖pt q z k‖ := by
  have h0 : off q 0 = 0 := by cases q <;> simp [off]
  suffices h : ∃ e : Ix ≃ Ix, e 0 = i ∧ ∀ k, q3 (off q) i (e k) = q3 (off q) 0 k ∧
      ((e k).2.2 - i.2.2)^2 = k.2.2^2 by
    obtain ⟨e, h1, h2⟩ := h
    refine ⟨e, h1, fun k => ?_⟩
    obtain ⟨h3, h4⟩ := h2 k
    have h5 : (((e k).2.2 - i.2.2 : ℤ) : ℝ)^2 = ((k.2.2 - (0:Ix).2.2 : ℤ) : ℝ)^2 := by
      have : ((e k).2.2 - i.2.2)^2 = (k.2.2 - (0:Ix).2.2)^2 := by simpa using h4
      exact_mod_cast this
    rw [← dist_zero_left, ← pt_origin q z, ← sq_eq_sq₀ dist_nonneg dist_nonneg, pt_eq_bar,
      bar_dist_sq _ hz, bar_dist_sq _ hz, h3, h5]
  by_cases h : q = .F ∨ Even i.2.2
  · refine ⟨Equiv.addLeft i, add_zero i, fun k => ⟨?_, ?_⟩⟩
    · have h1 : off q (i.2.2 + k.2.2) - off q i.2.2 = off q k.2.2 := by
        rcases h with rfl | h
        · simp [off]
        · cases q
          · simp [off]
          · simp only [off, Int.even_add, h, true_iff]; simp
      simp only [q3, Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add, h1, h0, Prod.fst_zero,
        Prod.snd_zero, sub_zero, add_sub_cancel_left]
    · simp only [Equiv.coe_addLeft, Prod.snd_add, add_sub_cancel_left]
  · push Not at h
    obtain ⟨hq, hi⟩ := h
    obtain rfl : q = .H := by cases q; exacts [absurd rfl hq, rfl]
    refine ⟨Equiv.subLeft i, sub_zero i, fun k => ⟨?_, ?_⟩⟩
    · have h1 : off .H (i.2.2 - k.2.2) - off .H i.2.2 = - off .H k.2.2 := by
        simp only [off, Int.even_sub, hi, false_iff]
        split_ifs <;> simp_all
      simp only [q3, p3, Equiv.subLeft_apply, Prod.fst_sub, Prod.snd_sub, h1, h0, Prod.fst_zero,
        Prod.snd_zero, sub_zero]
      ring
    · simp only [Equiv.subLeft_apply, Prod.snd_sub]; ring

/-- The site sum of a pure crystal with bond lengths in the box converges. -/
theorem summable_pt {b s P : ℝ} {W A : ℝ → ℝ} (q : Cr) (hb : 1 < b) (hs : 5 ≤ s)
    (h : Adm b s W A P) (hz : z ∈ box b s) :
    Summable fun k : {k : Ix // k ≠ 0} => W ‖pt q z k‖ := by
  have ht := adm_tail hb hs le_rfl h
  obtain ⟨-, d1, -⟩ := radius_bounds hb hs
  have hz1 : ‖z - (1,1)‖ ≤ cb b/s := by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
  have h1 := ((summable_nn q).mul_left ((4*b^2+exp (5*1)) * A √1)).comp_injective
    (i := fun k : {k : Ix // k ≠ 0} => (k : Ix)) Subtype.val_injective
  refine h1.of_norm_bounded fun k => ?_
  have h2 := (ht.bd (nn q k) (one_le_nn k.2) (‖pt q z k‖^2) (by
    rw [norm_pt_sq (box_nearOne hb hs hz).sq_le]
    exact sq_near (by linarith) hz1)).1
  rwa [sqp, sqrt_sq (norm_nonneg _), one_div] at h2

/-- In a pure crystal with bond lengths in the box, the residual of every site is the enthalpy per
site minus a constant that does not depend on the bond lengths. -/
theorem pure_value {b s P : ℝ} {W A : ℝ → ℝ} {q : Cr} {z : ℝ × ℝ} {x : E3} (hb : 1 < b)
    (hs : 5 ≤ s) (h : Adm b s W A P) (hz : z ∈ box b s) (hx : x ∈ range (pt q z)) :
    Res W P (range (pt q z)) x = H2 q W P z - (6*W 1 + 3*W √2 + P/√2) := by
  obtain ⟨i, rfl⟩ := hx
  have hz1 := box_nearOne hb hs hz
  obtain ⟨e, he, hd⟩ := exists_relabel q hz1.sq_le i
  let e' : {k : Ix // k ≠ 0} ≃ {k : Ix // k ≠ i} := e.subtypeEquiv fun k => by
    rw [← he, e.injective.ne_iff]
  have h1 : ∀ k : {k : Ix // k ≠ 0}, W (dist (pt q z i) (pt q z (e' k))) = W ‖pt q z k‖ :=
    fun k => by rw [← hd]; rfl
  have h2 : Summable fun k : {k : Ix // k ≠ i} => W (dist (pt q z i) (pt q z k)) :=
    e'.summable_iff.1 ((summable_pt q hb hs h hz).congr fun k => (h1 k).symm)
  have h3 := hz1.res_eq (isWord_off q) (W := W) (P := P) i h2
    (unit_condition hb (by linarith) h).1
  refine h3.trans ?_
  unfold H2
  rw [← tsum_congr h1, e'.tsum_eq fun k : {k : Ix // k ≠ i} => W (dist (pt q z i) (pt q z k))]
  rfl

end Crystal.Regular
