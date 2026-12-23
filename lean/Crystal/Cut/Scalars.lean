-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cut.Remainder

/-!
# Scalar conditions for large exponents

The energy of the cubic crystal at unit distance is compared with its first two shells, and the
pressure formula shows that small pressure forces the weight of the attractive part to be near `b`.
-/

@[expose] public section
noncomputable section
namespace Crystal.Defect
open Filter Topology
open scoped Classical
open Block (Index)

namespace Pruning

/-- Integer coordinates of the twelve nearest neighbours in the cubic crystal. -/
def shellIndex : Finset Index :=
  (Fintype.piFinset fun _ => Finset.Icc (-1:ℤ) 1).filter fun j => j 0^2 + j 1^2 + j 2^2 = 2

def fccPoint (j : Index) : Point := WithLp.toLp 2 fun i => 1 * (j i : ℝ) / Real.sqrt 2

theorem fccPoint_inj : Function.Injective fccPoint := by
  intro i j h
  funext k
  have e : 1 * (i k : ℝ) / Real.sqrt 2 = 1 * (j k : ℝ) / Real.sqrt 2 :=
    congrArg (fun x : Point => x k) h
  have hr : (0:ℝ) < Real.sqrt 2 := by positivity
  field_simp at e
  exact_mod_cast e

theorem fccPoint_norm (j : Index) :
    ‖fccPoint j‖^2 = (((j 0^2 + j 1^2 + j 2^2 : ℤ)) : ℝ) / 2 := by
  have hr : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [fccPoint,Real.norm_eq_abs,sq_abs,div_pow,hr,one_mul]
  push_cast
  ring

theorem fcc_index {x : Point} (hx : x ∈ fcc 1) :
    ∃ j : Index, x = fccPoint j ∧ Even (j 0^2 + j 1^2 + j 2^2) := by
  obtain ⟨j,hj,h⟩ := hx
  refine ⟨j,by ext i; exact h i,?_⟩
  obtain ⟨k,hk⟩ := hj
  rw [show j 0 = k + k - j 1 - j 2 by omega]
  exact ⟨2*k^2 - 2*k*j 1 - 2*k*j 2 + j 1^2 + j 1*j 2 + j 2^2,by ring⟩

theorem sum_sq_pos {j : Index} (h : j ≠ 0) : 0 < j 0^2 + j 1^2 + j 2^2 := by
  by_contra! hle
  apply h
  have h₀ := sq_nonneg (j 0)
  have h₁ := sq_nonneg (j 1)
  have h₂ := sq_nonneg (j 2)
  funext i
  fin_cases i
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (by change j 0^2 = 0; omega)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (by change j 1^2 = 0; omega)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (by change j 2^2 = 0; omega)

theorem fccPoint_zero : fccPoint 0 = 0 := by
  ext i
  simp [fccPoint]

theorem fcc_norm {x : Point} (hx : x ∈ fcc 1) (h : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨j,rfl,k,hk⟩ := fcc_index hx
  have hj : j ≠ 0 := fun e => h (e ▸ fccPoint_zero)
  have pos := sum_sq_pos hj
  have two : (2:ℤ) ≤ j 0^2 + j 1^2 + j 2^2 := by omega
  have two' : (2:ℝ) ≤ ((j 0^2 + j 1^2 + j 2^2 : ℤ) : ℝ) := by exact_mod_cast two
  have n := fccPoint_norm j
  nlinarith only [n,two',norm_nonneg (fccPoint j)]

theorem fcc_sep : ∀ x ∈ fcc 1, ∀ y ∈ fcc 1, x ≠ y → 1/2 ≤ dist x y := by
  intro x hx y hy hne
  rw [dist_eq_norm]
  exact le_trans (by norm_num) (fcc_norm (Cubic.closed hx hy) (sub_ne_zero.mpr hne))

theorem mem_shellIndex {j : Index} (h : j 0^2 + j 1^2 + j 2^2 = 2) : j ∈ shellIndex := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,h⟩
  have h₀ := sq_nonneg (j 0)
  have h₁ := sq_nonneg (j 1)
  have h₂ := sq_nonneg (j 2)
  have hi : j i^2 ≤ 2 := by
    fin_cases i
    · change j 0^2 ≤ 2; omega
    · change j 1^2 ≤ 2; omega
    · change j 2^2 ≤ 2; omega
  constructor <;> nlinarith only [hi]

theorem shellIndex_card : shellIndex.card = 12 := by
  decide +kernel

theorem shell_spec {j : Index} (h : j ∈ shellIndex) :
    fccPoint j ∈ fcc 1 ∧ fccPoint j ≠ 0 ∧ ‖fccPoint j‖ = 1 := by
  have hq := (Finset.mem_filter.mp h).2
  have n := fccPoint_norm j
  rw [hq] at n
  have one : ‖fccPoint j‖ = 1 := by
    have : ‖fccPoint j‖^2 = 1^2 := by rw [n]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp this
  refine ⟨⟨j,?_,fun i => rfl⟩,fun e => ?_,one⟩
  · have e : Even (j 0^2 + j 1^2 + j 2^2) := hq ▸ even_two
    simpa [Int.even_add,Int.even_pow] using e
  · rw [e,norm_zero] at one
    exact zero_ne_one one

/-- The cubic energy at unit distance is bounded by twelve contacts and a small tail. -/
theorem cubic_upper {A : Model} (ha : A.allowed) (hs : 8 ≤ A.s) :
    siteEnergy A.W (fcc 1) ≤ 6 * A.W 1 + Real.sqrt 2 ^ (8-A.s) * cubeMass / 2 := by
  have hr : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have sm := siteSum ha (Cubic.lattice zero_lt_one) 0
  rw [Cubic.sites zero_lt_one] at sm
  have h := split_upper (f := fun y => A.W (dist 0 y)) (N := 1) (β := Real.sqrt 2 ^ (8-A.s))
    sm (shellIndex.image fccPoint)
    (fun y hy => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(shell_spec hj).1,(shell_spec hj).2.1⟩)
    (by positivity)
    (fun y hy hne hn => by
      obtain ⟨j,rfl,k,hk⟩ := fcc_index hy
      have hj : j ≠ 0 := fun e => hne (e ▸ fccPoint_zero)
      have pos := sum_sq_pos hj
      have ne : j 0^2 + j 1^2 + j 2^2 ≠ 2 := fun e =>
        hn (Finset.mem_image_of_mem _ (mem_shellIndex e))
      have four : (4:ℤ) ≤ j 0^2 + j 1^2 + j 2^2 := by omega
      have four' : (4:ℝ) ≤ ((j 0^2 + j 1^2 + j 2^2 : ℤ) : ℝ) := by exact_mod_cast four
      have far : Real.sqrt 2 ≤ dist 0 (fccPoint j) := by
        rw [dist_zero_left,Real.sqrt_le_left (norm_nonneg _),fccPoint_norm]
        linarith only [four']
      exact (upper_tail ha (hr.trans far)).trans (far_kern hr hs far))
    (sep_count fcc_sep)
  rw [Finset.sum_image fccPoint_inj.injOn,Finset.sum_congr rfl (g := fun _ => A.W 1)
    (fun j hj => by rw [dist_zero_left,(shell_spec hj).2.2]),Finset.sum_const,shellIndex_card,
    nsmul_eq_mul,Nat.cast_one,one_mul] at h
  unfold siteEnergy pointedEnergy
  push_cast at h
  linarith only [h]

end Pruning
open Pruning

/-- The scalar conditions in `Reduction.Inputs`. The transition pressure depends only on `d`,
and the remaining constant `c` is chosen after it. -/
theorem scalars {b d : ℝ} (hb : 1 < b) (hd : 0 < d) : ∃ p₀ : ℝ, 1 ≤ p₀ ∧
    6 * b + 2 ≤ d * p₀ / 2 ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
        3 * A.W (Real.sqrt 2) ≤ c ∧ A.HF 1 - A.ref ≤ c ∧
        (A.P ≤ p₀ → A.gaussian = false ∧ A.b - A.u ≤ c / 6) := by
  let p₀ := max 1 (2*(6*b+2)/d)
  have hp₀ : 1 ≤ p₀ := le_max_left _ _
  refine ⟨p₀,hp₀,?_,fun c hc _ => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (le_max_right 1 (2*(6*b+2)/d)) hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h
    change _ ≤ d * p₀ at h
    linarith only [h]
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have l₁ : Tendsto (fun s : ℝ => Real.sqrt 2 ^ (-s)) atTop (𝓝 0) := by
    simpa only [one_mul] using ScaleTerms.vanishes hr zero_lt_one
  have l₂ := l₁.const_mul 3
  have l₃ := (((fade hr).mul_const cubeMass).div_const 2).add ((l₁.const_mul b).const_mul 3)
  have l₄ := ((tendsto_const_nhds (x := p₀)).div_atTop tendsto_id).add (l₁.const_mul b)
  rw [mul_zero] at l₂
  rw [zero_mul,zero_div,mul_zero,mul_zero,zero_add] at l₃
  rw [mul_zero,zero_add] at l₄
  filter_upwards [eventually_ge_atTop 8,eventually_gt_atTop p₀,l₂.eventually_le_const hc,
    l₃.eventually_le_const hc,l₄.eventually_le_const (show 0 < c/3 by positivity)]
    with s hs hsp e₂ e₃ e₄ A hAb hAs ha
  rw [← hAs] at hs hsp e₂ e₃ e₄
  rw [← hAb] at e₃ e₄
  have up := upper_tail ha hr.le
  have lo := lower_tail ha (zero_lt_one.trans hr)
  refine ⟨by linarith only [up,e₂],?_,fun hP => ?_⟩
  · have h := cubic_upper ha hs
    unfold Model.HF Model.ref vCell
    rw [one_pow]
    linarith only [h,lo,e₃]
  have hv := ScaleTerms.vpos
  have hv1 : vCell ≤ 1 := by
    unfold vCell
    exact div_le_one_of_le₀ hr.le (by positivity)
  have hs' : 0 < A.s := by linarith only [hs]
  unfold Model.P at hP
  cases h : A.gaussian
  · refine ⟨rfl,?_⟩
    simp only [h,Bool.false_eq_true,ite_false] at hP
    obtain ⟨hu,hu'⟩ := ha.2.2 h
    have hub := Exceptional.upper ha h
    have hX : 0 ≤ Real.sqrt 2 ^ (-(A.b*A.s)) := by positivity
    have hY : 0 ≤ Real.sqrt 2 ^ (-A.s) := by positivity
    have hP' := (div_le_iff₀ hv).mp hP
    have hP'' : A.b * (2 + Real.sqrt 2 ^ (-(A.b*A.s))) - A.u * (2 + Real.sqrt 2 ^ (-A.s)) ≤
        p₀ / A.s := by
      rw [le_div_iff₀ hs',mul_comm]
      exact hP'.trans (mul_le_of_le_one_right (zero_le_one.trans hp₀) hv1)
    change p₀ / A.s + _ ≤ _ at e₄
    linarith only [hP'',e₄,mul_le_mul_of_nonneg_right hub hY,
      mul_nonneg (zero_lt_one.trans ha.1).le hX]
  · exfalso
    simp only [h,ite_true] at hP
    have hP' := (div_le_iff₀ hv).mp hP
    have e := mul_pos hs' (Real.exp_pos (-A.s))
    linarith only [hP',e,hsp,hs',mul_le_of_le_one_right (zero_le_one.trans hp₀) hv1]

end Crystal.Defect
