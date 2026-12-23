-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.Defs
public import Crystal.Geo.MassTransport
public import Crystal.Regular.Counts
public import Crystal.Regular.SiteTail

/-! Counts per period: sites near a marked set, exceptional sites, sites with a large strain, and
the squared strains collected in balls. -/

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

variable {Λ : AddSubgroup E3} {Z G : Set E3} {D : Finset E3} {r ε L₀ zF κ R : ℝ} {zH : ℝ × ℝ}
  {l x y : E3}

/-! ### Points of a separated set in a ball -/

/-- A ball of radius `ρ` contains at most `(4ρ+2)³` points of a set with distances at least
`0.99`. -/
theorem ball_count (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Z ∩ closedBall x ρ).Finite ∧ ((Z ∩ closedBall x ρ).ncard : ℝ) ≤ (4*ρ+2)^3 := by
  let Q : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc ⌊-(2*ρ)⌋ ⌊2*ρ⌋
  have hmem : ∀ y ∈ Z ∩ closedBall x ρ, grid x y ∈ (Q : Set (Fin 3 → ℤ)) := by
    rintro y ⟨-, hy⟩
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
    have h1 : |y i - x i| ≤ ρ := by
      have h2 := PiLp.norm_apply_le (y - x) i
      rw [mem_closedBall, dist_eq_norm] at hy
      exact h2.trans hy
    rw [abs_le] at h1
    exact ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩
  have hinj : InjOn (grid x) (Z ∩ closedBall x ρ) := (grid_injOn hZ x).mono inter_subset_left
  have hfin : (Z ∩ closedBall x ρ).Finite :=
    Set.Finite.of_injOn hmem hinj Q.finite_toSet
  refine ⟨hfin, ?_⟩
  have h1 : (Z ∩ closedBall x ρ).ncard ≤ Q.card := by
    rw [← ncard_coe_finset Q]
    exact ncard_le_ncard_of_injOn _ hmem hinj Q.finite_toSet
  have h2 : (Q.card : ℝ) ≤ (4*ρ+2)^3 := by
    simp only [Q, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    have h3 := Int.floor_le (2*ρ)
    have h4 := Int.lt_floor_add_one (-(2*ρ))
    have h5 : (0:ℤ) ≤ ⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋ := by
      have : ⌊-(2*ρ)⌋ ≤ ⌊2*ρ⌋ := Int.floor_le_floor (by linarith)
      omega
    have h6 : (((⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋).toNat : ℤ) : ℝ) = ⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋ := by
      rw [Int.toNat_of_nonneg h5]; push_cast; ring
    have h7 : ((⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋).toNat : ℝ) = ⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋ := by
      rw [← h6]; norm_cast
    rw [h7]
    have h8 : (0:ℝ) ≤ ⌊2*ρ⌋ + 1 - ⌊-(2*ρ)⌋ := by exact_mod_cast h5
    gcongr
    linarith
  exact (by exact_mod_cast h1 : ((Z ∩ closedBall x ρ).ncard : ℝ) ≤ Q.card).trans h2

/-! ### Invariance under the periods -/

section
variable (hZ : ∀ x, l + x ∈ Z ↔ x ∈ Z) (hG : ∀ x, l + x ∈ G ↔ x ∈ G)
include hZ

theorem Ct_add (x y : E3) : Ct Z (l+x) (l+y) ↔ Ct Z x y := by
  simp only [Ct, hZ, dist_add_left, ne_eq, add_right_inj]

theorem isH_add (x : E3) : isH Z (l+x) ↔ isH Z x := by
  unfold isH
  rw [(add_left_surjective l).exists₂]
  simp only [Ct_add hZ, Cap, dist_add_left]

theorem isBasal_add (x y : E3) : isBasal Z (l+x) (l+y) ↔ isBasal Z x y := by
  unfold isBasal
  rw [(add_left_surjective l).exists₂]
  simp only [Ct_add hZ, Cap, dist_add_left]

include hG

theorem Bad_add (x : E3) : l + x ∈ Bad Z G ↔ x ∈ Bad Z G := by
  have h1 : (∃ y ∈ G, Ct Z (l+x) y ∧ ¬ (isH Z (l+x) ↔ isH Z y))
      ↔ ∃ y ∈ G, Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y) := by
    rw [(add_left_surjective l).exists]
    simp only [hG, Ct_add hZ, isH_add hZ]
  simp only [Bad, mem_union, mem_sdiff, mem_ofPred_eq, hZ, hG, h1]

theorem refLen_add (x y : E3) :
    refLen Z G L₀ zF zH (l+x) (l+y) = refLen Z G L₀ zF zH x y := by
  have h1 : (∃ w ∈ Bad Z G, dist (l+x) w ≤ L₀ ∨ dist (l+y) w ≤ L₀)
      ↔ ∃ w ∈ Bad Z G, dist x w ≤ L₀ ∨ dist y w ≤ L₀ := by
    rw [(add_left_surjective l).exists]
    simp only [Bad_add hZ hG, dist_add_left]
  simp only [refLen, h1, isH_add hZ, isBasal_add hZ]

theorem dd_add (x y : E3) : dd Z G L₀ zF zH (l+x) (l+y) = dd Z G L₀ zF zH x y := by
  rw [dd, dd, refLen_add hZ hG, dist_add_left]

theorem tG_add (x y : E3) : tG Z G (l+x) (l+y) ↔ tG Z G x y := by
  simp only [tG, Ct_add hZ, hG]

end

theorem Cfg.mem_Z (h : Cfg Λ Z G D r ε) (hl : l ∈ Λ) (x : E3) : l + x ∈ Z ↔ x ∈ Z :=
  ⟨fun h1 => by simpa using h.rep.inv (-l) (neg_mem hl) _ h1, h.rep.inv l hl x⟩

theorem Cfg.mem_G (h : Cfg Λ Z G D r ε) (hl : l ∈ Λ) (x : E3) : l + x ∈ G ↔ x ∈ G :=
  ⟨fun h1 => by simpa using h.inv (-l) (neg_mem hl) _ h1, h.inv l hl x⟩

/-- The representatives in the form used for the exchange of sums. -/
theorem Cfg.reps (h : Cfg Λ Z G D r ε) : Geo.Reps Λ Z D := ⟨h.rep.sub, h.rep.inv, h.rep.rep⟩

/-! ### Exchange of sums over balls -/

/-- The sums of a nonnegative periodic function over the balls around the representatives add up to
at most `(4R+2)³` times its sum over the representatives. -/
theorem ball_sums_le (h : Cfg Λ Z G D r ε) (hR : 0 ≤ R) {q : E3 → ℝ} (h0 : ∀ y, 0 ≤ q y)
    (hq : ∀ l ∈ Λ, ∀ y, q (l+y) = q y) :
    ∑ x ∈ D, ∑ᶠ y ∈ Z ∩ closedBall x R, q y ≤ (4*R+2)^3*∑ y ∈ D, q y := by
  let u : E3 → E3 → ℝ := fun x y => if x ∈ Z ∧ y ∈ Z ∧ dist x y ≤ R then q y else 0
  have hu := Geo.mass_transport (u := u) (ρ := R) h.reps (fun x => (ball_count h.sep x hR).1)
    (fun l hl x y => by simp only [u, h.mem_Z hl, dist_add_left, hq l hl])
    (fun x y hxy => by
      by_contra hc
      exact hxy (ite_eq_right hc))
  have e1 : ∀ x ∈ D, ∑ᶠ y, u x y = ∑ᶠ y ∈ Z ∩ closedBall x R, q y := fun x hx => by
    rw [finsum_mem_def]
    refine finsum_congr fun y => ?_
    have hxZ := h.rep.sub hx
    simp only [u, indicator, mem_inter_iff, mem_closedBall, hxZ, true_and, dist_comm y x]
  have e2 : ∀ y ∈ D, ∑ᶠ x, u x y = (Z ∩ closedBall y R).ncard*q y := fun y hy => by
    have hf := (ball_count h.sep y hR).1
    have hyZ := h.rep.sub hy
    have e3 : ∑ᶠ x, u x y = ∑ᶠ x ∈ Z ∩ closedBall y R, q y := by
      rw [finsum_mem_def]
      refine finsum_congr fun x => ?_
      simp only [u, indicator, mem_inter_iff, mem_closedBall, hyZ, true_and]
    rw [e3, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, nsmul_eq_mul,
      ncard_eq_toFinset_card _ hf]
  rw [Finset.sum_congr rfl fun x hx => (e1 x hx).symm, hu, Finset.sum_congr rfl e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (ball_count h.sep y hR).2 (h0 y)

/-- A value of a nonnegative function at a site of a ball is at most the sum over the ball. -/
theorem le_ball_sum (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {q : E3 → ℝ}
    (h0 : ∀ y, 0 ≤ q y) (hR : 0 ≤ R) (hy : y ∈ Z) (hd : dist y x ≤ R) :
    q y ≤ ∑ᶠ y ∈ Z ∩ closedBall x R, q y := by
  have hf := (ball_count hZ x hR).1
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  exact Finset.single_le_sum (fun y _ => h0 y) (hf.mem_toFinset.mpr ⟨hy, hd⟩)

/-- The number of representatives near a periodic set of sites is at most `(4R+2)³` times the
number of its points per period. -/
theorem near_count_le (h : Cfg Λ Z G D r ε) (hR : 0 ≤ R) {S : Set E3} (hS : S ⊆ Z)
    (hinv : ∀ l ∈ Λ, ∀ x, l + x ∈ S ↔ x ∈ S) :
    ((D.filter fun x => ∃ w ∈ S, dist x w ≤ R).card : ℝ)
      ≤ (4*R+2)^3*(D.filter (· ∈ S)).card := by
  let q : E3 → ℝ := fun y => if y ∈ S then 1 else 0
  have h0 : ∀ y, 0 ≤ q y := fun y => by simp only [q]; split_ifs <;> norm_num
  have h1 := ball_sums_le h hR h0 fun l hl y => by simp only [q, hinv l hl]
  have h2 : ∑ y ∈ D, q y = (D.filter (· ∈ S)).card := by
    simp only [q, Finset.sum_boole]
  rw [h2] at h1
  refine le_trans ?_ h1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · obtain ⟨w, hw, hd⟩ := hx
    have := le_ball_sum h.sep h0 hR (hS hw) (by rwa [dist_comm] : dist w x ≤ R)
    simpa only [q, hw, ite_true] using this
  · exact finsum_nonneg fun y => finsum_nonneg fun _ => h0 y

/-! ### Exceptional and strained sites -/

/-- The neighbours of a regular site of the other type. -/
theorem wall_finite (h : Cfg Λ Z G D r ε) (x : E3) :
    {y | y ∈ G ∧ Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)}.Finite :=
  (contact_count h.sep x).1.subset fun _ hy => hy.2.1

/-- The number of sites in `Bad` per period. -/
theorem bad_count_le (h : Cfg Λ Z G D r ε) : ((D.filter (· ∈ Bad Z G)).card : ℝ)
    ≤ (D.filter (· ∉ G)).card + 2*Mcount Z G D := by
  let T := D.filter fun x => x ∈ G ∧ ∃ y ∈ G, Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)
  have h1 : D.filter (· ∈ Bad Z G) ⊆ D.filter (· ∉ G) ∪ T := fun x hx => by
    obtain ⟨hxD, hx⟩ := Finset.mem_filter.mp hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxD, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxD, hx⟩)
  have h2 : (T.card : ℝ) ≤ 2*Mcount Z G D := by
    unfold Mcount
    rw [← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul]
    have h3 : T = (D.filter (· ∈ G)).filter
        fun x => ∃ y ∈ G, Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y) := by
      rw [Finset.filter_filter]
    rw [h3, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · obtain ⟨y, hy, hy'⟩ := hx
      have : 0 < {y | y ∈ G ∧ Ct Z x y ∧ ¬ (isH Z x ↔ isH Z y)}.ncard :=
        (ncard_pos (wall_finite h x)).mpr ⟨y, hy, hy'⟩
      exact_mod_cast this
    · positivity
  have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h5 : ((D.filter (· ∈ Bad Z G)).card : ℝ) ≤ (D.filter (· ∉ G)).card + T.card := by
    exact_mod_cast h4
  linarith

/-- The squared strains of the contacts of one site that have a regular end point. -/
def strainSq (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (x : E3) : ℝ :=
  ∑ᶠ y ∈ {y | tG Z G x y}, dd Z G L₀ zF zH x y^2

theorem strainSq_nonneg (x : E3) : 0 ≤ strainSq Z G L₀ zF zH x :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => sq_nonneg _

/-- The squared strains per period, each contact counted from both ends. -/
theorem two_Qct (D : Finset E3) :
    2*Qct Z G L₀ zF zH D = ∑ x ∈ D, strainSq Z G L₀ zF zH x := by
  unfold Qct strainSq
  rw [← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul]
  rfl

theorem tG_finite (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    {y | tG Z G x y}.Finite :=
  (contact_count hZ x).1.subset fun _ hy => hy.1

/-- The squared strain of one contact is at most the sum over all contacts of its first end. -/
theorem dd_sq_le (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : tG Z G x y) :
    dd Z G L₀ zF zH x y^2 ≤ strainSq Z G L₀ zF zH x := by
  have hf := tG_finite (G := G) hZ x
  rw [strainSq, finsum_mem_eq_finite_toFinset_sum _ hf]
  exact Finset.single_le_sum (f := fun y => dd Z G L₀ zF zH x y^2) (fun y _ => sq_nonneg _)
    (hf.mem_toFinset.mpr h)

theorem strainSq_add (hZ : ∀ x, l + x ∈ Z ↔ x ∈ Z) (hG : ∀ x, l + x ∈ G ↔ x ∈ G) (x : E3) :
    strainSq Z G L₀ zF zH (l+x) = strainSq Z G L₀ zF zH x := by
  unfold strainSq
  rw [finsum_mem_def, finsum_mem_def, ← finsum_comp_equiv (Equiv.addLeft l)]
  refine finsum_congr fun y => ?_
  simp only [indicator, mem_ofPred_eq, Equiv.coe_addLeft, tG_add hZ hG, dd_add hZ hG]

/-- The exceptional sites, and the sites with a strained contact. -/
def Mk (Z G : Set E3) (L₀ zF : ℝ) (zH : ℝ × ℝ) (κ : ℝ) : Set E3 :=
  Bad Z G ∪ {y | ∃ y', tG Z G y y' ∧ κ < |dd Z G L₀ zF zH y y'|}

theorem Mk_subset (h : Cfg Λ Z G D r ε) : Mk Z G L₀ zF zH κ ⊆ Z := by
  rintro x ((hx | hx) | ⟨y, hy, -⟩)
  · exact hx.1
  · exact h.sub hx.1
  · exact hy.1.1

theorem Mk_add (h : Cfg Λ Z G D r ε) (hl : l ∈ Λ) (x : E3) :
    l + x ∈ Mk Z G L₀ zF zH κ ↔ x ∈ Mk Z G L₀ zF zH κ := by
  have hZ := h.mem_Z hl
  have hG := h.mem_G hl
  have h1 : (∃ y', tG Z G (l+x) y' ∧ κ < |dd Z G L₀ zF zH (l+x) y'|)
      ↔ ∃ y', tG Z G x y' ∧ κ < |dd Z G L₀ zF zH x y'| := by
    rw [(add_left_surjective l).exists]
    simp only [tG_add hZ hG, dd_add hZ hG]
  simp only [Mk, mem_union, mem_ofPred_eq, Bad_add hZ hG, h1]

/-- The number of marked sites per period, in terms of the exceptional sites, the wall contacts and
the squared strains. -/
theorem marks_le (h : Cfg Λ Z G D r ε) (hκ : 0 < κ) :
    ((D.filter (· ∈ Mk Z G L₀ zF zH κ)).card : ℝ)
      ≤ (D.filter (· ∉ G)).card + 2*Mcount Z G D + 2*Qct Z G L₀ zF zH D/κ^2 := by
  let T := D.filter fun y => ∃ y', tG Z G y y' ∧ κ < |dd Z G L₀ zF zH y y'|
  have h1 : D.filter (· ∈ Mk Z G L₀ zF zH κ) ⊆ D.filter (· ∈ Bad Z G) ∪ T := fun x hx => by
    obtain ⟨hxD, hx⟩ := Finset.mem_filter.mp hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxD, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxD, hx⟩)
  have h2 : (T.card : ℝ) ≤ 2*Qct Z G L₀ zF zH D/κ^2 := by
    rw [le_div_iff₀ (by positivity), two_Qct, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with hy
    · obtain ⟨y', h3, h4⟩ := hy
      rw [one_mul]
      refine le_trans ?_ (dd_sq_le h.sep h3)
      rw [← sq_abs (dd _ _ _ _ _ _ _)]
      gcongr
    · rw [zero_mul]; exact strainSq_nonneg y
  have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h5 : ((D.filter (· ∈ Mk Z G L₀ zF zH κ)).card : ℝ)
      ≤ (D.filter (· ∈ Bad Z G)).card + T.card := by exact_mod_cast h4
  linarith [bad_count_le h]

/-! ### Squared strains in balls -/

/-- The squared strains in the balls of radius `R` around the representatives add up to at most
`(4R+2)³` times the squared strains per period. -/
theorem ball_strain_le (h : Cfg Λ Z G D r ε) (hR : 0 ≤ R) :
    ∑ x ∈ D, ∑ᶠ y ∈ Z ∩ closedBall x R, strainSq Z G L₀ zF zH y
      ≤ (4*R+2)^3*(2*Qct Z G L₀ zF zH D) := by
  rw [two_Qct]
  exact ball_sums_le h hR strainSq_nonneg fun l hl y =>
    strainSq_add (h.mem_Z hl) (h.mem_G hl) y

theorem ball_strain_nonneg (x : E3) :
    0 ≤ ∑ᶠ y ∈ Z ∩ closedBall x R, strainSq Z G L₀ zF zH y :=
  finsum_nonneg fun y => finsum_nonneg fun _ => strainSq_nonneg y

/-- The squared strain of a contact with one end in a ball is at most the sum over the ball. -/
theorem dd_sq_le_ball (h : Cfg Λ Z G D r ε) (hR : 0 ≤ R) {y' : E3} (ht : tG Z G y y')
    (hd : dist y x ≤ R) :
    dd Z G L₀ zF zH y y'^2 ≤ ∑ᶠ y ∈ Z ∩ closedBall x R, strainSq Z G L₀ zF zH y :=
  (dd_sq_le h.sep ht).trans (le_ball_sum h.sep strainSq_nonneg hR ht.1.1 hd)

/-! ### Strains seen from the regular sites -/

theorem Ct_comm (Z : Set E3) (x y : E3) : Ct Z x y ↔ Ct Z y x := by
  simp only [Ct, dist_comm x y, ne_comm (a := x)]
  tauto

theorem tG_comm (Z G : Set E3) (x y : E3) : tG Z G x y ↔ tG Z G y x := by
  rw [tG, tG, Ct_comm, or_comm]

theorem isBasal_comm (Z : Set E3) (x y : E3) : isBasal Z x y ↔ isBasal Z y x :=
  ⟨fun ⟨w, w', h1, h2, h3, h4, h5⟩ => ⟨w, w', h3, h4, h1, h2, h5⟩,
    fun ⟨w, w', h1, h2, h3, h4, h5⟩ => ⟨w, w', h3, h4, h1, h2, h5⟩⟩

/-- The strain of a contact with a regular end point does not depend on the order of its ends. -/
theorem dd_comm (hL : 0 ≤ L₀) (h : tG Z G x y) :
    dd Z G L₀ zF zH x y = dd Z G L₀ zF zH y x := by
  unfold dd
  rw [dist_comm]
  congr 1
  unfold refLen
  have h1 : (∃ w ∈ Bad Z G, dist x w ≤ L₀ ∨ dist y w ≤ L₀)
      ↔ ∃ w ∈ Bad Z G, dist y w ≤ L₀ ∨ dist x w ≤ L₀ := by simp only [or_comm]
  by_cases hB : ∃ w ∈ Bad Z G, dist x w ≤ L₀ ∨ dist y w ≤ L₀
  · rw [ite_eq_left hB, ite_eq_left (h1.mp hB)]
  · rw [ite_eq_right hB, ite_eq_right (mt h1.mpr hB)]
    have hx : x ∉ Bad Z G := fun h2 => hB ⟨x, h2, .inl (by rwa [dist_self])⟩
    have hy : y ∉ Bad Z G := fun h2 => hB ⟨y, h2, .inr (by rwa [dist_self])⟩
    have hxG : x ∈ G := by
      by_contra h2; exact hx (.inl ⟨h.1.1, h2⟩)
    have hyG : y ∈ G := by
      by_contra h2; exact hy (.inl ⟨h.1.2.1, h2⟩)
    have hH : isH Z x ↔ isH Z y := by
      by_contra h2; exact hx (.inr ⟨hxG, y, hyG, h.1, h2⟩)
    simp only [hH, isBasal_comm Z x y]

/-- The regular sites see at least half of the squared strains, counted from both ends. -/
theorem Qct_le_regular (h : Cfg Λ Z G D r ε) (hL : 0 ≤ L₀) :
    Qct Z G L₀ zF zH D ≤ ∑ x ∈ D with x ∈ G, ∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2 := by
  let u : E3 → E3 → ℝ := fun x y => if Ct Z x y ∧ x ∈ G then dd Z G L₀ zF zH x y^2 else 0
  have hf : ∀ x, {y | u x y ≠ 0}.Finite := fun x =>
    (contact_count h.sep x).1.subset fun y hy => by
      by_contra hc
      exact hy (ite_eq_right fun h' => hc h'.1)
  have hf' : ∀ x, {y | u y x ≠ 0}.Finite := fun x =>
    (contact_count h.sep x).1.subset fun y hy => by
      by_contra hc
      exact hy (ite_eq_right fun h' => hc ((Ct_comm Z y x).mp h'.1))
  have hu := (Geo.mass_transport_of_finite (u := u) h.reps
    (fun l hl x y => by
      simp only [u, Ct_add (h.mem_Z hl), h.mem_G hl, dd_add (h.mem_Z hl) (h.mem_G hl)])
    (fun x y hxy => by
      by_contra hc
      exact hxy (ite_eq_right fun h' => hc ⟨h'.1.1, h'.1.2.1⟩)) fun x _ => hf x).2
  have h0 : ∀ x y, 0 ≤ u x y := fun x y => by
    simp only [u]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have e1 : ∀ x, strainSq Z G L₀ zF zH x ≤ ∑ᶠ y, u x y + ∑ᶠ y, u y x := fun x => by
    rw [← finsum_add_distrib (hf x) (hf' x), strainSq, finsum_mem_def]
    refine finsum_le_finsum (Set.Finite.subset (tG_finite (G := G) h.sep x) fun y hy => ?_)
      (((hf x).union (hf' x)).subset fun y hy => ?_) fun y => ?_
    · by_contra hc
      exact hy (indicator_of_notMem hc _)
    · by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
      exact hy (by simp only [hc.1, hc.2, add_zero])
    · by_cases ht : tG Z G x y
      · rw [indicator_of_mem (show y ∈ {y | tG Z G x y} from ht)]
        rcases ht.2 with hx | hy
        · have : u x y = dd Z G L₀ zF zH x y^2 := ite_eq_left ⟨ht.1, hx⟩
          linarith [h0 y x]
        · have : u y x = dd Z G L₀ zF zH y x^2 := ite_eq_left ⟨(Ct_comm Z x y).mp ht.1, hy⟩
          rw [dd_comm hL ht]
          linarith [h0 x y]
      · rw [indicator_of_notMem (show y ∉ {y | tG Z G x y} from ht)]
        exact add_nonneg (h0 x y) (h0 y x)
  have e2 : ∑ x ∈ D with x ∈ G, ∑ᶠ y ∈ {y | Ct Z x y}, dd Z G L₀ zF zH x y^2
      = ∑ x ∈ D, ∑ᶠ y, u x y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [finsum_mem_def]
      refine finsum_congr fun y => ?_
      simp only [u, indicator, mem_ofPred_eq, hx, and_true]
    · simp only [u, hx, and_false, ite_false, finsum_zero]
  have e3 := Finset.sum_le_sum fun x (_ : x ∈ D) => e1 x
  rw [← two_Qct, Finset.sum_add_distrib, ← hu] at e3
  rw [e2]
  linarith

end Crystal.Tail
