-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Defs

/-! Sums of an interaction over the sites of a separated set. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology Module
namespace Crystal.Regular
open Crystal.Branch

/-- The inverse fourth power of the length of an integer vector, and `0` for the zero vector. -/
def invFour (n : Fin 3 → ℤ) : ℝ := ((∑ i, (n i : ℝ) ^ 2) ^ 2)⁻¹

/-- The constant of the site sums, `256` times the lattice sum of `|n|⁻⁴`. -/
def CZ : ℝ := 256 * ∑' n : Fin 3 → ℤ, invFour n

theorem invFour_nonneg (n : Fin 3 → ℤ) : 0 ≤ invFour n := by unfold invFour; positivity

theorem CZ_nonneg : 0 ≤ CZ := mul_nonneg (by norm_num) (tsum_nonneg invFour_nonneg)

/-- The lattice sum of `|n|⁻⁴` in three dimensions converges. -/
theorem summable_invFour : Summable invFour := by
  let e := Pi.basisFun ℝ (Fin 3)
  have h := ZLattice.summable_norm_pow_inv (L := Submodule.span ℤ (Set.range e)) 4
    (by rw [ZLattice.rank ℝ]; simp)
  have hmem : ∀ n : Fin 3 → ℤ, (fun i => (n i : ℝ)) ∈ Submodule.span ℤ (Set.range e) := by
    intro n
    have h1 : (fun i => (n i : ℝ)) = ∑ i, n i • e i := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := h.comp_injective (i := fun n : Fin 3 → ℤ => ⟨fun i => (n i : ℝ), hmem n⟩) (by
    intro n m hnm
    ext i
    have h3 : (n i : ℝ) = (m i : ℝ) := congrFun (congrArg Subtype.val hnm) i
    exact_mod_cast h3)
  refine Summable.of_nonneg_of_le invFour_nonneg (fun n => ?_) h2
  simp only [Function.comp_def]
  set v : Fin 3 → ℝ := fun i => (n i : ℝ)
  change invFour n ≤ ‖v‖⁻¹ ^ 4
  have h3 : ‖v‖ ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
    have h4 : ‖v‖ ≤ √(∑ i, (n i : ℝ) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine abs_le_sqrt ?_
      exact Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    calc ‖v‖ ^ 2 ≤ √(∑ i, (n i : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rcases (norm_nonneg v).eq_or_lt with h5 | h5
  · have h6 : v = 0 := norm_eq_zero.1 h5.symm
    have h7 : ∀ i, (n i : ℝ) = 0 := fun i => congrFun h6 i
    unfold invFour
    simp [h7]
  · unfold invFour
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    calc ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2

theorem rpow_decay {r₀ r x : ℝ} (h0 : 0 < r₀) (hr : r₀ ≤ r) (hx : 4 ≤ x) :
    r ^ (-x) ≤ (r₀ / r) ^ 4 * r₀ ^ (-x) := by
  have h1 : 0 < r := h0.trans_le hr
  have h2 : r ^ (-x) = (r₀ / r) ^ x * r₀ ^ (-x) := by
    rw [div_rpow h0.le h1.le, rpow_neg h1.le, rpow_neg h0.le]
    have : r₀ ^ x ≠ 0 := by positivity
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one h1).2 hr) (by exact_mod_cast hx)

theorem gauss_decay {r₀ r s : ℝ} (h0 : 0.99 ≤ r₀) (hr : r₀ ≤ r) (hs : 4 ≤ s) :
    Wg s r ≤ (r₀ / r) ^ 4 * Wg s r₀ := by
  have h1 : 0 < r₀ := by linarith
  have h2 : 0 < r := h1.trans_le hr
  have h3 : (r / r₀) ^ 2 ≤ exp ((r / r₀) ^ 2 - 1) := by
    linarith [add_one_le_exp ((r / r₀) ^ 2 - 1)]
  have h4 : (r / r₀) ^ 4 ≤ exp (2 * ((r / r₀) ^ 2 - 1)) := by
    calc (r / r₀) ^ 4 = ((r / r₀) ^ 2) ^ 2 := by ring
      _ ≤ exp ((r / r₀) ^ 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := by rw [← exp_nat_mul]; norm_cast
  have h5 : 2 * ((r / r₀) ^ 2 - 1) ≤ s * (r ^ 2 - r₀ ^ 2) := by
    have e1 : (r / r₀) ^ 2 - 1 = (r ^ 2 - r₀ ^ 2) / r₀ ^ 2 := by field_simp
    have e2 : 0 ≤ r ^ 2 - r₀ ^ 2 := by nlinarith
    have e3 : (r ^ 2 - r₀ ^ 2) / r₀ ^ 2 ≤ 2 * (r ^ 2 - r₀ ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg e2 (show 0 ≤ 2 * r₀ ^ 2 - 1 by nlinarith)]
    rw [e1]
    nlinarith
  have h6 : Wg s r₀ = exp (s * (r ^ 2 - r₀ ^ 2)) * Wg s r := by
    unfold Wg; rw [← exp_add]; congr 1; ring
  have h7 : 0 < Wg s r := exp_pos _
  rw [h6, ← mul_assoc]
  refine le_mul_of_one_le_left h7.le ?_
  have h8 : (r₀ / r) ^ 4 * (r / r₀) ^ 4 = 1 := by field_simp
  rw [← h8]
  exact mul_le_mul_of_nonneg_left (h4.trans (exp_le_exp.2 h5)) (by positivity)

/-- An admissible interaction decays at least like the fourth power beyond every radius. -/
theorem abs_le_decay {b s P r₀ r : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 4 ≤ s)
    (h : Adm b s W A P) (h0 : 0.99 ≤ r₀) (hr : r₀ ≤ r) : |W r| ≤ (r₀ / r) ^ 4 * A r₀ := by
  have h1 : 0 < r₀ := by linarith
  have h2 : 0 < r := h1.trans_le hr
  cases h with
  | pow u hu0 hu1 =>
    have e1 := rpow_decay h1 hr (x := b * s) (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left (rpow_decay h1 hr hs) hu0
    have e3 : |Wpow b s u r| ≤ Apow b s u r := by
      unfold Wpow Apow
      have t1 : 0 < r ^ (-(b * s)) := by positivity
      have t2 : 0 ≤ u * r ^ (-s) := by positivity
      rw [abs_le]
      constructor <;> linarith
    refine e3.trans ?_
    unfold Apow
    linarith
  | gauss =>
    rw [abs_of_pos (show 0 < Wg s r from exp_pos _)]
    exact gauss_decay h0 hr hs

theorem env_nonneg {b s P r : ℝ} {W A : ℝ → ℝ} (h : Adm b s W A P) (hr : 0 < r) : 0 ≤ A r := by
  cases h with
  | pow u hu0 hu1 => unfold Apow; positivity
  | gauss => exact (exp_pos _).le

/-- The cell of the cubic grid of side `1/2` around `x` that contains `y`. -/
def grid (x y : E3) (i : Fin 3) : ℤ := ⌊2 * (y i - x i)⌋

theorem dist_sq_three (x y : E3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

theorem dist_lt_of_grid_eq {x y y' : E3} (h : grid x y = grid x y') : dist y y' < 0.99 := by
  have h1 : ∀ i, (y i - y' i) ^ 2 < 1 / 4 := by
    intro i
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
    rw [show 2 * (y i - x i) - 2 * (y' i - x i) = 2 * (y i - y' i) by ring, abs_mul, abs_two] at h2
    rw [← sq_abs]
    nlinarith [abs_nonneg (y i - y' i)]
  have h3 := dist_sq_three y y'
  have h4 := h1 0
  have h5 := h1 1
  have h6 := h1 2
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by norm_num; linarith)

theorem grid_sq_le {x y : E3} (h : 0.99 ≤ dist x y) :
    ∑ i, (grid x y i : ℝ) ^ 2 ≤ 16 * dist x y ^ 2 := by
  have h1 : ∀ i, (grid x y i : ℝ) ^ 2 ≤ 10 * (x i - y i) ^ 2 + 5 / 3 := by
    intro i
    have e1 := Int.floor_le (2 * (y i - x i))
    have e2 := Int.lt_floor_add_one (2 * (y i - x i))
    unfold grid
    set n : ℝ := (⌊2 * (y i - x i)⌋ : ℝ)
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * (y i - x i) - n := ⟨_, rfl⟩
    have e3 : n = 2 * (y i - x i) - t := by rw [ht]; ring
    have e4 : 0 ≤ t := by linarith
    have e5 : t ≤ 1 := by linarith
    rw [e3]
    nlinarith [sq_nonneg (3 * (y i - x i) + t), mul_nonneg e4 (sub_nonneg.2 e5)]
  rw [Fin.sum_univ_three, dist_sq_three]
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 2
  have h5 : 0.98 ≤ dist x y ^ 2 := by nlinarith
  rw [dist_sq_three] at h5
  linarith

/-- One term of a site sum is at most a constant times a term of the lattice sum. -/
theorem site_term {b s P r₀ : ℝ} {W A : ℝ → ℝ} {x y : E3} (hb : 1 < b) (hs : 4 ≤ s)
    (h : Adm b s W A P) (h0 : 0.99 ≤ r₀) (hr : r₀ ≤ dist x y) (hn : grid x y ≠ 0) :
    |W (dist x y)| ≤ 256 * (r₀ ^ 4 * A r₀) * invFour (grid x y) := by
  have h1 : 0 < r₀ := by linarith
  have h2 : 0 < dist x y := h1.trans_le hr
  have hA := env_nonneg h h1
  refine (abs_le_decay hb hs h h0 hr).trans ?_
  have h3 := grid_sq_le (h0.trans hr)
  have h4 : 0 < ∑ i, (grid x y i : ℝ) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    have hi' : (grid x y i : ℝ) ≠ 0 := by exact_mod_cast hi
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have h5 : (dist x y ^ 4)⁻¹ ≤ 256 * invFour (grid x y) := by
    unfold invFour
    set S := ∑ i, (grid x y i : ℝ) ^ 2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ (16 * dist x y ^ 2) ^ 2 := pow_le_pow_left₀ h4.le h3 2
      _ = _ := by ring
  calc (r₀ / dist x y) ^ 4 * A r₀ = r₀ ^ 4 * A r₀ * (dist x y ^ 4)⁻¹ := by
        rw [div_pow]; ring
    _ ≤ r₀ ^ 4 * A r₀ * (256 * invFour (grid x y)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

theorem grid_injOn {Z : Set E3} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    InjOn (grid x) Z := by
  intro y hy y' hy' h
  by_contra hne
  exact absurd (dist_lt_of_grid_eq h) (not_lt.2 (hZ hy hy' hne))

theorem grid_self (x : E3) : grid x x = 0 := by
  ext i; simp [grid]

/-- The interaction of a site with all sites beyond a radius converges absolutely and is bounded by
the envelope at that radius. -/
theorem site_tail {Z : Set E3} {x : E3} {b s P r₀ : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hb : 1 < b) (hs : 4 ≤ s)
    (h : Adm b s W A P) (hr : 0.99 ≤ r₀) :
    Summable (fun y : {y // y ∈ Z ∧ r₀ ≤ dist x y} => |W (dist x y)|) ∧
    ∑' y : {y // y ∈ Z ∧ r₀ ≤ dist x y}, |W (dist x y)| ≤ CZ * r₀ ^ 4 * A r₀ := by
  set C := 256 * (r₀ ^ 4 * A r₀) with hC
  let g : {y // y ∈ Z ∧ r₀ ≤ dist x y} → (Fin 3 → ℤ) := fun y => grid x y
  have hg : Function.Injective g := fun y y' hyy =>
    Subtype.ext (grid_injOn hZ x y.2.1 y'.2.1 hyy)
  have hterm : ∀ y : {y // y ∈ Z ∧ r₀ ≤ dist x y}, |W (dist x y)| ≤ C * invFour (g y) := by
    intro y
    refine site_term hb hs h hr y.2.2 fun h0 => ?_
    have h1 : dist x (y : E3) < 0.99 := dist_lt_of_grid_eq (x := x) (by rw [h0, grid_self])
    linarith [y.2.2]
  have hs1 : Summable fun y => C * invFour (g y) := (summable_invFour.comp_injective hg).mul_left C
  have hs2 : Summable (fun y : {y // y ∈ Z ∧ r₀ ≤ dist x y} => |W (dist x y)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hs1
  refine ⟨hs2, ?_⟩
  have hC0 : 0 ≤ C := by
    have := env_nonneg h (show 0 < r₀ by linarith)
    positivity
  calc _ ≤ ∑' y, C * invFour (g y) := hs2.tsum_le_tsum hterm hs1
    _ = C * ∑' y, invFour (g y) := tsum_mul_left
    _ ≤ C * ∑' n, invFour n := mul_le_mul_of_nonneg_left
        (tsum_comp_le_tsum_of_inj summable_invFour invFour_nonneg hg) hC0
    _ = _ := by rw [hC, CZ]; ring

/-- The interaction of a site with any part of the other sites converges. -/
theorem site_summable {Z : Set E3} {x : E3} {b s P : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hx : x ∈ Z) (hb : 1 < b) (hs : 4 ≤ s)
    (h : Adm b s W A P) {p : E3 → Prop} (hp : ∀ y, p y → y ∈ Z ∧ y ≠ x) :
    Summable (fun y : {y // p y} => W (dist x y)) := by
  have h1 := (site_tail (x := x) hZ hb hs h (r₀ := 0.99) le_rfl).1
  have h2 := h1.comp_injective (i := fun y : {y // p y} =>
    (⟨y, (hp y y.2).1, hZ hx (hp y y.2).1 (hp y y.2).2.symm⟩ : {y // y ∈ Z ∧ 0.99 ≤ dist x y}))
    (fun y y' hyy => Subtype.ext (congrArg (fun t : {y // y ∈ Z ∧ 0.99 ≤ dist x y} => (t : E3)) hyy))
  exact Summable.of_abs h2

/-- The last sum of the residual converges. -/
theorem res_summable {Z : Set E3} {x : E3} {b s P : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hx : x ∈ Z) (hb : 1 < b) (hs : 4 ≤ s)
    (h : Adm b s W A P) :
    Summable (fun y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} => W (dist x y)) :=
  site_summable hZ hx hb hs h fun _ hy => ⟨hy.1, hy.2.1⟩

theorem contact_finset_card {Z : Set E3} {x : E3} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y)
    (S : Finset E3) (hS : (S : Set E3) ⊆ {y | Ct Z x y}) : S.card ≤ 125 := by
  classical
  let f : E3 → E3 := fun y => (0.99:ℝ)⁻¹ • (y - x)
  have hf : ∀ y y', ‖f y - f y'‖ = (0.99:ℝ)⁻¹ * dist y y' := by
    intro y y'
    simp only [f]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, dist_eq_norm, Real.norm_of_nonneg
      (by norm_num)]
  have hinj : Function.Injective f := by
    intro y y' h
    have h1 := hf y y'
    rw [h, sub_self, norm_zero] at h1
    have h2 : dist y y' = 0 := by
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · norm_num at h3
      · exact h3
    exact dist_eq_zero.1 h2
  have h := Besicovitch.card_le_of_separated (S.image f) (by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    have h1 : dist x y < 1.1 := (hS hy).2.2.2
    have h2 := hf y x
    have h3 : f x = 0 := by simp [f]
    rw [h3, sub_zero, dist_comm] at h2
    rw [h2, inv_mul_le_iff₀ (by norm_num)]
    linarith) (by
    intro c hc d hd hcd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hd
    have h1 : 0.99 ≤ dist y y' := hZ (hS hy).2.1 (hS hy').2.1 fun h => hcd (by rw [h])
    rw [hf, le_inv_mul_iff₀ (by norm_num)]
    linarith)
  rw [Finset.card_image_of_injective _ hinj] at h
  simpa using h

/-- A site has at most `125` contacts. -/
theorem contact_count {Z : Set E3} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (x : E3) :
    {y | Ct Z x y}.Finite ∧ {y | Ct Z x y}.ncard ≤ 125 := by
  have h1 : {y | Ct Z x y}.Finite := by
    by_contra h
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq h 126
    have := contact_finset_card hZ S hS
    omega
  refine ⟨h1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ h1]
  exact contact_finset_card (x := x) hZ _ (by simp)

end Crystal.Regular
