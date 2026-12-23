-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Regular.Defs

/-! The distances of an ideal stacking and the number of sites of a layer at each distance. -/

@[expose] public section
noncomputable section
open Real Set
namespace Crystal.Regular
open Crystal.Branch

/-! ### Distances -/

theorem q3_comm (a : ℤ → ℤ) (i k : Ix) : q3 a i k = q3 a k i := by
  unfold q3 p3; ring

theorem p3_nonneg (c m n : ℤ) : 0 ≤ p3 c m n := by
  unfold p3
  nlinarith [sq_nonneg (2*(m*3+c) + (n*3+c)), sq_nonneg (n*3+c)]

theorem q3_nonneg (a : ℤ → ℤ) (i k : Ix) : 0 ≤ q3 a i k := by
  unfold q3
  have h1 := p3_nonneg (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1)
  positivity

/-- The distance of two sites of a stacking with bond lengths `z.1` and `z.2`. -/
theorem bar_dist_sq (a : ℤ → ℤ) {z : ℝ × ℝ} (hz : z.1^2 ≤ 3*z.2^2) (i k : Ix) :
    dist (bar a z i) (bar a z k)^2
      = ((q3 a i k : ℝ)/3 - ((k.2.2 - i.2.2 : ℤ) : ℝ)^2)*z.1^2
        + ((k.2.2 - i.2.2 : ℤ) : ℝ)^2*z.2^2 := by
  have h1 : hcpH z^2 = z.2^2 - z.1^2/3 := by unfold hcpH; exact sq_sqrt (by linarith)
  have h3 : √3^2 = 3 := sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, bar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  unfold q3 p3
  push_cast
  linear_combination ((i.2.2:ℝ) - k.2.2)^2*h1 + z.1^2/36*(3*((i.2.1:ℝ)-k.2.1)
    + (a i.2.2 - a k.2.2))^2*h3

/-- In the unit stacking three times the squared distance is `q3`. -/
theorem bar_dist_sq_one (a : ℤ → ℤ) (i k : Ix) :
    dist (bar a (1,1) i) (bar a (1,1) k)^2 = (q3 a i k : ℝ)/3 := by
  rw [bar_dist_sq a (by norm_num)]
  ring

/-! ### Short distances -/

theorem three_dvd_of_sq_mod {c : ℤ} (h : (3:ℤ) ∣ c^2) : (3:ℤ) ∣ c :=
  Int.prime_three.dvd_of_dvd_pow h

theorem p3_mod (c m n : ℤ) : (3:ℤ) ∣ p3 c m n - c^2 :=
  ⟨m^2+m*n+n^2 + c*(m+n), by unfold p3; ring⟩

theorem sq_mod_three {c : ℤ} (h : ¬ (3:ℤ) ∣ c) : (3:ℤ) ∣ c^2 - 1 := by
  have h1 : c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases h1 with h1 | h1
  · obtain ⟨t, ht⟩ : ∃ t, c = 3*t + 1 := ⟨c / 3, by omega⟩
    exact ⟨3*t^2 + 2*t, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ : ∃ t, c = 3*t + 2 := ⟨c / 3, by omega⟩
    exact ⟨3*t^2 + 4*t + 1, by rw [ht]; ring⟩

/-- The planar distances between equal letters. -/
theorem p3_zero_small {m n : ℤ} (h : p3 0 m n < 9) :
    p3 0 m n = 3 ∨ (p3 0 m n = 0 ∧ m = 0 ∧ n = 0) := by
  have h0 : m^2+m*n+n^2 ≤ 2 := by unfold p3 at h; linarith
  have h1 : -1 ≤ m := by nlinarith [sq_nonneg (2*n+m)]
  have h2 : m ≤ 1 := by nlinarith [sq_nonneg (2*n+m)]
  have h3 : -1 ≤ n := by nlinarith [sq_nonneg (2*m+n)]
  have h4 : n ≤ 1 := by nlinarith [sq_nonneg (2*m+n)]
  clear h
  interval_cases m <;> interval_cases n <;> simp_all [p3]

theorem layer_letters_adjacent {a : ℤ → ℤ} (ha : IsWord a) {i k : ℤ} (h : |k - i| = 1) :
    ¬ (3:ℤ) ∣ a k - a i := by
  rcases (abs_eq (by norm_num)).1 h with h1 | h1
  · have := ha i
    rwa [show i + 1 = k by linarith] at this
  · have := ha k
    rw [show k + 1 = i by linarith] at this
    rwa [dvd_sub_comm]

/-- All distances of an ideal stacking below `√3`: contacts, octahedral diagonals and vertically
aligned sites two layers apart. -/
theorem table {a : ℤ → ℤ} (ha : IsWord a) {i k : Ix} (h : q3 a i k < 9) :
    (q3 a i k = 0 ∧ i = k) ∨ (q3 a i k = 3 ∧ |k.2.2 - i.2.2| ≤ 1) ∨
    (q3 a i k = 6 ∧ |k.2.2 - i.2.2| = 1) ∨
    (q3 a i k = 8 ∧ |k.2.2 - i.2.2| = 2 ∧ (3:ℤ) ∣ a k.2.2 - a i.2.2 ∧
      p3 (a k.2.2 - a i.2.2) (k.1-i.1) (k.2.1-i.2.1) = 0) := by
  obtain ⟨m, hm⟩ : ∃ m, m = k.1 - i.1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = k.2.1 - i.2.1 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k.2.2 - i.2.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = a k.2.2 - a i.2.2 := ⟨_, rfl⟩
  have hq : q3 a i k = p3 c m n + 2*j^2 := by unfold q3; rw [hc, hm, hn, hj]
  rw [hq] at h ⊢
  rw [← hj, ← hc, ← hm, ← hn]
  have hp := p3_nonneg c m n
  have hj1 : -2 ≤ j := by nlinarith
  have hj2 : j ≤ 2 := by nlinarith
  have hmod := p3_mod c m n
  by_cases h0 : j = 0
  · have hc0 : c = 0 := by rw [hc, show k.2.2 = i.2.2 by linarith]; ring
    subst h0 hc0
    rcases p3_zero_small (by linarith) with h1 | ⟨h1, h2, h3⟩
    · right; left; exact ⟨by rw [h1]; norm_num, by norm_num⟩
    · left
      refine ⟨by rw [h1]; norm_num, ?_⟩
      ext <;> [linarith; linarith; linarith]
  · by_cases h1 : |j| = 1
    · have hc3 : ¬ (3:ℤ) ∣ c := by
        rw [hc]; exact layer_letters_adjacent ha (by rw [← hj]; exact h1)
      have hj3 : j^2 = 1 := by rw [← sq_abs, h1]; norm_num
      have hsq := sq_mod_three hc3
      rw [hj3] at h ⊢
      have h2 : p3 c m n = 1 ∨ p3 c m n = 4 := by omega
      rcases h2 with h2 | h2 <;> rw [h2, h1]
      · right; left; norm_num
      · right; right; left; norm_num
    · have h2 : |j| = 2 := by
        have h3 : j = -2 ∨ j = 2 := by
          have h4 : j ≠ 1 := fun h5 => h1 (by rw [h5]; norm_num)
          have h5 : j ≠ -1 := fun h5 => h1 (by rw [h5]; norm_num)
          omega
        rcases h3 with h3 | h3 <;> rw [h3] <;> norm_num
      have hj3 : j^2 = 4 := by rw [← sq_abs, h2]; norm_num
      rw [hj3] at h ⊢
      have h3 : p3 c m n = 0 := by linarith
      right; right; right
      refine ⟨by rw [h3]; norm_num, h2, three_dvd_of_sq_mod ?_, h3⟩
      rw [h3] at hmod
      omega

theorem q3_self (a : ℤ → ℤ) (i : Ix) : q3 a i i = 0 := by simp [q3, p3]

/-- The distance of two sites vanishes only if they agree. -/
theorem q3_eq_zero_iff {a : ℤ → ℤ} (ha : IsWord a) {i k : Ix} : q3 a i k = 0 ↔ i = k := by
  constructor
  · intro h
    rcases table ha (by rw [h]; norm_num) with h1 | h1 | h1 | h1
    · exact h1.2
    all_goals rw [h] at h1; exact absurd h1.1 (by norm_num)
  · rintro rfl; exact q3_self a i

/-! ### Layer sums -/

/-- Shifting a letter by a multiple of `3` re-indexes the layer. -/
theorem p3_shift (c t m n : ℤ) : p3 (c + 3*t) m n = p3 c (m+t) (n+t) := by unfold p3; ring

/-- The two shifted letters are exchanged by a point reflection. -/
theorem p3_two (m n : ℤ) : p3 2 m n = p3 1 (-m-1) (-n-1) := by unfold p3; ring

theorem layer_sum_shift (f : ℤ → ℝ) (c t : ℤ) :
    ∑ᶠ x : ℤ × ℤ, f (p3 (c + 3*t) x.1 x.2) = ∑ᶠ x : ℤ × ℤ, f (p3 c x.1 x.2) := by
  rw [← finsum_comp_equiv (Equiv.subRight ((t, t) : ℤ × ℤ))]
  refine finsum_congr fun x => ?_
  rw [p3_shift]
  simp only [Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub, sub_add_cancel]

theorem layer_sum_two (f : ℤ → ℝ) :
    ∑ᶠ x : ℤ × ℤ, f (p3 2 x.1 x.2) = ∑ᶠ x : ℤ × ℤ, f (p3 1 x.1 x.2) := by
  rw [← finsum_comp_equiv (Equiv.subLeft ((-1, -1) : ℤ × ℤ))]
  refine finsum_congr fun x => ?_
  rw [p3_two]
  simp only [Equiv.subLeft_apply, Prod.fst_sub, Prod.snd_sub]
  congr 2 <;> ring

/-- A layer sum depends only on whether the letters agree. -/
theorem layer_sum_aligned (f : ℤ → ℝ) {c : ℤ} (hc : (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, f (p3 c x.1 x.2) = ∑ᶠ x : ℤ × ℤ, f (p3 0 x.1 x.2) := by
  obtain ⟨t, rfl⟩ := hc
  rw [← layer_sum_shift f 0 t, zero_add]

theorem layer_sum_shifted (f : ℤ → ℝ) {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, f (p3 c x.1 x.2) = ∑ᶠ x : ℤ × ℤ, f (p3 1 x.1 x.2) := by
  have h : c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases h with h | h
  · rw [show c = 1 + 3*(c/3) by omega, layer_sum_shift]
  · rw [show c = 2 + 3*(c/3) by omega, layer_sum_shift, layer_sum_two]

/-- The square of index pairs that contains all sites of a layer at short distance. -/
def sqBox : Finset (ℤ × ℤ) := Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3

/-- The number of sites of a layer at squared planar distance `v/3`. -/
def shellCount (c v : ℤ) : ℕ := (sqBox.filter fun x => p3 c x.1 x.2 = v).card

/-- Bounds for the indices of a site at short planar distance. -/
theorem p3_index_bounds {c m n : ℤ} (h : p3 c m n ≤ 18) :
    (-8 ≤ 3*m+c ∧ 3*m+c ≤ 8) ∧ -8 ≤ 3*n+c ∧ 3*n+c ≤ 8 := by
  have h1 : (3*m+c)^2 ≤ 72 := by
    unfold p3 at h; nlinarith [sq_nonneg (2*(3*n+c) + (3*m+c))]
  have h2 : (3*n+c)^2 ≤ 72 := by
    unfold p3 at h; nlinarith [sq_nonneg (2*(3*m+c) + (3*n+c))]
  have h3 : 3*m+c ≤ 8 := by nlinarith
  have h4 : -8 ≤ 3*m+c := by nlinarith
  have h5 : 3*n+c ≤ 8 := by nlinarith
  have h6 : -8 ≤ 3*n+c := by nlinarith
  exact ⟨⟨h4, h3⟩, h6, h5⟩

theorem mem_sqBox {c m n : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : p3 c m n ≤ 18) :
    (m, n) ∈ sqBox := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p3_index_bounds h
  simp only [sqBox, Finset.mem_product, Finset.mem_Icc]
  omega

/-- A layer sum of a function supported on short distances, sorted by distance. -/
theorem layer_sum_counts {f : ℤ → ℝ} (hf : ∀ t ≥ 19, f t = 0) {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∑ᶠ x : ℤ × ℤ, f (p3 c x.1 x.2) = ∑ v ∈ Finset.Icc (0:ℤ) 18, (shellCount c v : ℝ) * f v := by
  have h1 : ∀ x : ℤ × ℤ, f (p3 c x.1 x.2) ≠ 0 → p3 c x.1 x.2 ≤ 18 := by
    intro x hx
    by_contra h
    exact hx (hf _ (by omega))
  rw [finsum_eq_sum_of_support_subset (s := sqBox.filter fun x => p3 c x.1 x.2 ≤ 18) _ (by
    intro x hx
    have h2 := h1 x hx
    simp only [Finset.coe_filter, mem_ofPred_eq]
    exact ⟨mem_sqBox hc0 hc1 h2, h2⟩)]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (0:ℤ) 18)
    (g := fun x : ℤ × ℤ => p3 c x.1 x.2) (by
      intro x hx
      exact Finset.mem_Icc.2 ⟨p3_nonneg _ _ _, (Finset.mem_filter.1 hx).2⟩)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f v) (by
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold shellCount
  congr 1
  ext x
  simp only [Finset.mem_filter]
  have := (Finset.mem_Icc.1 hv).2
  constructor
  · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩

theorem shellCount_zero : ∀ v ∈ Finset.Icc (0:ℤ) 18, shellCount 0 v
    = if v = 0 then 1 else if v = 3 ∨ v = 9 ∨ v = 12 then 6 else 0 := by
  decide +kernel

theorem shellCount_one : ∀ v ∈ Finset.Icc (0:ℤ) 18, shellCount 1 v
    = if v = 1 ∨ v = 4 ∨ v = 16 then 3 else if v = 7 ∨ v = 13 then 6 else 0 := by
  decide +kernel

theorem Icc_eighteen : Finset.Icc (0:ℤ) 18
    = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide

theorem layer_sum_zero {f : ℤ → ℝ} (hf : ∀ t ≥ 19, f t = 0) :
    ∑ᶠ x : ℤ × ℤ, f (p3 0 x.1 x.2) = f 0 + 6*f 3 + 6*f 9 + 6*f 12 := by
  rw [layer_sum_counts hf le_rfl zero_le_one, Finset.sum_congr rfl fun v hv => by
    rw [shellCount_zero v hv], Icc_eighteen]
  simp
  ring

theorem layer_sum_one {f : ℤ → ℝ} (hf : ∀ t ≥ 19, f t = 0) :
    ∑ᶠ x : ℤ × ℤ, f (p3 1 x.1 x.2) = 3*f 1 + 3*f 4 + 6*f 7 + 6*f 13 + 3*f 16 := by
  rw [layer_sum_counts hf zero_le_one le_rfl, Finset.sum_congr rfl fun v hv => by
    rw [shellCount_one v hv], Icc_eighteen]
  simp
  ring

/-- The sites of the layer of a site, sorted by distance. -/
theorem layer_zero {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2) = w 0 + 6*w 3 + 6*w 9 + 6*w 12 := by
  rw [layer_sum_aligned w hc, layer_sum_zero hw]

/-- The sites of an adjacent layer, sorted by distance. -/
theorem layer_one {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 2) = 3*w 3 + 3*w 6 + 6*w 9 + 6*w 15 + 3*w 18 := by
  refine (layer_sum_shifted (fun t => w (t + 2)) hc).trans
    ((layer_sum_one (f := fun t => w (t + 2)) fun t ht => hw _ (by linarith)).trans ?_)
  norm_num

/-- The sites two layers away with the same letter, sorted by distance. -/
theorem layer_two_aligned {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 8) = w 8 + 6*w 11 + 6*w 17 := by
  refine (layer_sum_aligned (fun t => w (t + 8)) hc).trans
    ((layer_sum_zero (f := fun t => w (t + 8)) fun t ht => hw _ (by linarith)).trans ?_)
  norm_num [hw 20 (by norm_num)]

/-- The sites two layers away with another letter, sorted by distance. -/
theorem layer_two_shifted {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 8) = 3*w 9 + 3*w 12 + 6*w 15 := by
  refine (layer_sum_shifted (fun t => w (t + 8)) hc).trans
    ((layer_sum_one (f := fun t => w (t + 8)) fun t ht => hw _ (by linarith)).trans ?_)
  norm_num [hw 21 (by norm_num), hw 24 (by norm_num)]

/-- The sites three layers away with the same letter, sorted by distance. -/
theorem layer_three_aligned {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 18) = w 18 := by
  refine (layer_sum_aligned (fun t => w (t + 18)) hc).trans
    ((layer_sum_zero (f := fun t => w (t + 18)) fun t ht => hw _ (by linarith)).trans ?_)
  norm_num [hw 21 (by norm_num), hw 27 (by norm_num), hw 30 (by norm_num)]

/-- No site three layers away with another letter is close. -/
theorem layer_three_shifted {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 18) = 0 := by
  refine (layer_sum_shifted (fun t => w (t + 18)) hc).trans
    ((layer_sum_one (f := fun t => w (t + 18)) fun t ht => hw _ (by linarith)).trans ?_)
  norm_num [hw 19 (by norm_num), hw 22 (by norm_num), hw 25 (by norm_num), hw 31 (by norm_num),
    hw 34 (by norm_num)]

/-- No site four or more layers away is close. -/
theorem layer_far {w : ℤ → ℝ} (hw : ∀ t ≥ 19, w t = 0) (c : ℤ) {j : ℤ} (hj : 4 ≤ |j|) :
    ∑ᶠ x : ℤ × ℤ, w (p3 c x.1 x.2 + 2*j^2) = 0 := by
  have h1 : 16 ≤ j^2 := by rw [← sq_abs]; nlinarith
  rw [← finsum_zero (α := ℤ × ℤ) (M := ℝ)]
  exact finsum_congr fun x => hw _ (by linarith [p3_nonneg c x.1 x.2])

end Crystal.Regular
