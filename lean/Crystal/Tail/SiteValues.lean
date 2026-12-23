-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Tail.DyadicBounds
public import Crystal.Regular.SiteTail

/-! The tail of the site residual as a sum of dyadic site sums, in an arbitrary separated set. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
open scoped Classical
namespace Crystal.Tail
open Crystal.Branch Crystal.Paths Crystal.Regular

/-! ### Contacts and opposite partners are short -/

theorem Ct_symm {Z : Set E3} {x y : E3} (h : Ct Z x y) : Ct Z y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm]; exact h.2.2.2⟩

/-- Opposite vertices of an octahedron have a common contact. -/
theorem opp_common {Z : Set E3} {x y : E3} (h : Opp Z x y) : ∃ w, Ct Z x w ∧ Ct Z y w := by
  obtain ⟨S, ⟨hc, -, hu⟩, hx, hy, hne, hn⟩ := h
  have h1 : ({x, y} : Finset E3).card < S.card := by
    rw [hc]
    exact lt_of_le_of_lt (Finset.card_le_two) (by norm_num)
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  refine ⟨w, ?_, ?_⟩
  · by_contra hcon
    exact hw'.2 ((hu x hx).unique ⟨hw, hw'.1, hcon⟩ ⟨hy, hne.symm, hn⟩)
  · by_contra hcon
    exact hw'.1 ((hu y hy).unique ⟨hw, hw'.2, hcon⟩ ⟨hx, hne, fun h' => hn (Ct_symm h')⟩)

theorem opp_dist {Z : Set E3} {x y : E3} (h : Opp Z x y) : dist x y < 2.2 := by
  obtain ⟨w, h1, h2⟩ := opp_common h
  have h3 := dist_triangle_right x y w
  have h4 := h1.2.2.2
  have h5 := h2.2.2.2
  norm_num at h4 h5 ⊢
  linarith

/-- The tail of the interaction does not see contacts and opposite partners. -/
theorem Winf_short {Z : Set E3} {x y : E3} (W : ℝ → ℝ) (h : Ct Z x y ∨ Opp Z x y) :
    Winf W (dist x y) = 0 := by
  refine Winf_of_le W ?_
  have h1 := sqrt_six_bounds.1
  have h2 := eta0_pos
  rcases h with h | h
  · have := h.2.2.2
    norm_num at this
    linarith
  · have := opp_dist h
    norm_num at this
    linarith

/-! ### The residual splits into the truncated residual and the tail -/

/-- Sums over two index sets agree when the terms vanish on the difference. -/
theorem tsum_sub_eq {ι : Type*} {p q : ι → Prop} {f : ι → ℝ} (hpq : ∀ y, p y → q y)
    (h0 : ∀ y, q y → ¬ p y → f y = 0) : ∑' y : {y // p y}, f y = ∑' y : {y // q y}, f y := by
  have h1 := tsum_subtype {y | p y} f
  have h2 := tsum_subtype {y | q y} f
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext y
  by_cases hp : p y
  · rw [indicator_of_mem (show y ∈ {y | p y} from hp),
      indicator_of_mem (show y ∈ {y | q y} from hpq y hp)]
  · rw [indicator_of_notMem (show y ∉ {y | p y} from hp)]
    by_cases hq : q y
    · rw [indicator_of_mem (show y ∈ {y | q y} from hq), h0 y hq hp]
    · rw [indicator_of_notMem (show y ∉ {y | q y} from hq)]

/-- The difference of the residual and the truncated residual is the site sum of the tail. -/
theorem res_sub_res0 {Z : Set E3} {x : E3} {b s P : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hx : x ∈ Z) (h : Adm b s W A P) (hb : 1 < b)
    (hs : 4 ≤ s) : Res W P Z x - Res0 W P Z x = RV (Winf W) Z x := by
  have s1 := res_summable hZ hx hb hs h
  have s2 : Summable (fun y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} =>
      W0 W (dist x y)) := s1.abs.of_norm_bounded fun y => by
    rw [norm_eq_abs]; exact abs_W0_le W _
  have e1 : RV (Winf W) Z x
      = 1/2*∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, Winf W (dist x y) := by
    unfold RV
    congr 1
    refine (tsum_sub_eq (f := fun y => Winf W (dist x y)) (fun y hy => ⟨hy.1, hy.2.1⟩)
      fun y hy hn => ?_).symm
    refine Winf_short (Z := Z) W ?_
    by_contra hc
    exact hn ⟨hy.1, hy.2, fun h' => hc (Or.inl h'), fun h' => hc (Or.inr h')⟩
  have e2 : ∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W (dist x y)
      - ∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W0 W (dist x y)
      = ∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, Winf W (dist x y) := by
    rw [← s1.tsum_sub s2]
    refine tsum_congr fun y => ?_
    linarith [W0_add_Winf W (dist x y)]
  rw [e1, ← e2]
  unfold Res Res0
  ring

/-- The site sums of the dyadic pieces add up to the site sum of the tail. -/
theorem RV_hasSum {Z : Set E3} {x : E3} {W : ℝ → ℝ}
    (hW : Summable fun y : {y // y ∈ Z ∧ y ≠ x} => W (dist x y)) :
    HasSum (fun n => RV (WD W n) Z x) (RV (Winf W) Z x) := by
  let g : {y // y ∈ Z ∧ y ≠ x} × ℕ → ℝ := fun p => WD W p.2 (dist x p.1)
  have h1 : Summable fun p => |g p| := by
    rw [summable_prod_of_nonneg fun p => abs_nonneg (g p)]
    refine ⟨fun y => (WD_sum W (dist x y)).2.summable, ?_⟩
    have h2 : ∀ y : {y // y ∈ Z ∧ y ≠ x}, ∑' n, |g (y, n)| = |Winf W (dist x y)| :=
      fun y => (WD_sum W (dist x y)).2.tsum_eq
    simp only [h2]
    exact hW.abs.of_norm_bounded fun y => by
      rw [norm_eq_abs, abs_abs]; exact abs_Winf_le W _
  have h3 : Summable g := h1.of_abs
  have h4 := h3.hasSum.prod_fiberwise fun y => (WD_sum W (dist x y)).1
  have h5 := h3.prod_symm
  have h6 : ∑' p, g p = ∑' p : ℕ × {y // y ∈ Z ∧ y ≠ x}, g p.swap :=
    ((Equiv.prodComm ℕ {y // y ∈ Z ∧ y ≠ x}).tsum_eq g).symm
  have h7 := h5.hasSum.prod_fiberwise fun n => (h5.prod_factor n).hasSum
  rw [← h6, ← h4.tsum_eq] at h7
  exact h7.mul_left (1/2)

/-- The residual of a site is the truncated residual plus the site sums of the dyadic pieces. The
series converges absolutely. -/
theorem res_split {Z : Set E3} {x : E3} {b s P : ℝ} {W A : ℝ → ℝ}
    (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hx : x ∈ Z) (h : Adm b s W A P) (hb : 1 < b)
    (hs : 4 ≤ s) : HasSum (fun n => RV (WD W n) Z x) (Res W P Z x - Res0 W P Z x) := by
  rw [res_sub_res0 hZ hx h hb hs]
  exact RV_hasSum (site_summable hZ hx hb hs h fun _ hy => hy)

/-! ### The number of terms of a dyadic site sum -/

/-- A sum with bounded terms, whose nonzero terms are labelled by different integer points of a
cube. -/
theorem tsum_count {ι : Type*} {f : ι → ℝ} {g : ι → Fin 3 → ℤ} (hg : Function.Injective g)
    {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ i, f i ≠ 0 → ∀ j, |g i j| ≤ N) (h1 : ∀ i, |f i| ≤ M) :
    |∑' i, f i| ≤ (2*N+1)^3*M := by
  let Q : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N:ℤ)) N
  have hQ : Q.card = (2*N+1)^3 := by
    simp only [Q, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hmem : ∀ i, f i ≠ 0 → g i ∈ Q := fun i hi =>
    Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (h0 i hi j))
  have hfin : (Function.support f).Finite :=
    (Q.finite_toSet.preimage hg.injOn).subset fun i hi => hmem i hi
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by simpa using hi]
  have hcard : hfin.toFinset.card ≤ (2*N+1)^3 := by
    rw [← hQ]
    exact Finset.card_le_card_of_injOn g (fun i hi => hmem i (by simpa using hi)) hg.injOn
  calc |∑ i ∈ hfin.toFinset, f i| ≤ ∑ i ∈ hfin.toFinset, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ hfin.toFinset, M := Finset.sum_le_sum fun i _ => h1 i
    _ = hfin.toFinset.card*M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact_mod_cast hcard

/-- The integer version of the dyadic scale. -/
theorem dy_eq_cast (n : ℕ) : dy n = ((2^(n+1) : ℕ) : ℝ) := by unfold dy; push_cast; rfl

/-- The site sum of a dyadic piece in an arbitrary separated set is at most the number of sites in
its support times its size. -/
theorem RV_WD_bound {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    ∀ (Z : Set E3) (x : E3), Z.Pairwise (fun x y => 0.99 ≤ dist x y) → ∀ n,
      |RV (WD W n) Z x| ≤ C*dy n^3*mD A s n := by
  obtain ⟨C, hC, H⟩ := WD_bounds hb
  refine ⟨365*C, by positivity, fun s hs W A P h Z x hZ n => ?_⟩
  have hm := mD_nonneg h n
  have hD := two_le_dy n
  have h1 := tsum_count (ι := {y // y ∈ Z ∧ y ≠ x}) (f := fun y => WD W n (dist x y))
    (g := fun y => grid x y) (N := 4*2^(n+1)) (M := C*mD A s n)
    (fun y y' hyy => Subtype.ext (grid_injOn hZ x y.2.1 y'.2.1 hyy)) (by positivity)
    (fun y hy j => by
      have h2 := (WD_support hy).2.1
      have h3 : |(y:E3) j - x j| ≤ dist x y := by
        have h4 := dist_sq_three x y
        rw [abs_sub_comm]
        refine abs_le_of_sq_le_sq ?_ dist_nonneg
        rw [h4]
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith [sq_nonneg (x 0 - (y:E3) 0), sq_nonneg (x 1 - (y:E3) 1),
            sq_nonneg (x 2 - (y:E3) 2)]
      have h5 := abs_le.1 h3
      have h6 : dy n = ((2^(n+1) : ℤ) : ℝ) := by unfold dy; push_cast; rfl
      have h7 : ((4*2^(n+1) : ℕ) : ℤ) = 4*2^(n+1) := by push_cast; rfl
      rw [h7, abs_le]
      unfold grid
      constructor
      · rw [Int.le_floor]
        push_cast
        rw [← dy]
        linarith [h5.1]
      · have : ((⌊2*((y:E3) j - x j)⌋ : ℤ) : ℝ) ≤ ((4*2^(n+1) : ℤ) : ℝ) := by
          refine (Int.floor_le _).trans ?_
          push_cast
          rw [← dy]
          linarith [h5.2]
        exact_mod_cast this)
    (fun y => ((H s hs W A P h n).2 _).1)
  have h2 : (2*((4*2^(n+1) : ℕ) : ℝ)+1)^3 ≤ 729*dy n^3 := by
    have : ((4*2^(n+1) : ℕ) : ℝ) = 4*dy n := by unfold dy; push_cast; rfl
    rw [this]
    calc (2*(4*dy n)+1)^3 ≤ (9*dy n)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = _ := by ring
  unfold RV
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have h4 : 0 ≤ dy n^3*(C*mD A s n) := by positivity
  linarith

end Crystal.Tail
