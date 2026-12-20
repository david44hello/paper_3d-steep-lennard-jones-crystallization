-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.DilationRoot
public import Crystal.Proofs.Hexagonal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Radius

variable {q t a d k : ℝ}

/-- Stretch only the vertical coordinate of the reference HCP set. -/
def stretch (q : ℝ) (x : Point) : Point := WithLp.toLp 2 ![x 0,x 1,q*x 2]

theorem stretch_zero (q : ℝ) : stretch q 0 = 0 := by
  ext i
  fin_cases i <;> simp [stretch]

theorem stretch_inv (hq : 0 < q) (x : Point) : stretch q⁻¹ (stretch q x) = x := by
  ext i
  fin_cases i <;> simp [stretch,hq.ne']

def vertical (hq : 0 < q) : Point ≃ Point where
  toFun := stretch q
  invFun := stretch q⁻¹
  left_inv := stretch_inv hq
  right_inv x := by simpa using stretch_inv (inv_pos.mpr hq) x

theorem stretch_sites (hq : 0 < q) :
    vertical hq '' hcp 1 1 = hcp 1 q := by
  ext y
  constructor
  · rintro ⟨x,⟨i,j,l,u,hu,h₀,h₁,h₂⟩,rfl⟩
    refine ⟨i,j,l,u,hu,h₀,h₁,?_⟩
    change q * x 2 = _
    rw [h₂,one_mul]
  · rintro ⟨i,j,l,u,hu,h₀,h₁,h₂⟩
    refine ⟨(vertical hq).symm y,⟨i,j,l,u,hu,h₀,h₁,?_⟩,(vertical hq).apply_symm_apply _⟩
    change q⁻¹ * y 2 = _
    rw [h₂,inv_mul_cancel_left₀ hq.ne',one_mul]

theorem stretch_lower (ht : 0 < t) (ht' : t ≤ 1) (hq : t ≤ q) (x : Point) :
    t * ‖x‖ ≤ ‖stretch q x‖ := by
  rw [← Real.norm_of_nonneg ht.le, ← norm_smul]
  apply norm_le_norm_of_abs_le_abs
  intro i
  change |t*x i| ≤ |stretch q x i|
  have h : |t| ≤ 1 := by rwa [abs_of_pos ht]
  have hq' : |t| ≤ |q| := by rwa [abs_of_pos ht, abs_of_pos (ht.trans_le hq)]
  fin_cases i
  · change |t*x 0| ≤ |x 0|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  · change |t*x 1| ≤ |x 1|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  · change |t*x 2| ≤ |q*x 2|
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hq' (abs_nonneg _)

theorem stretch_cont (x : Point) : Continuous (fun t => stretch t x) := by
  let f : ℝ → Fin 3 → ℝ := fun t => ![x 0,x 1,t*x 2]
  have hf : Continuous f := continuous_pi fun i => by
    fin_cases i <;> simp [f] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hf

abbrev sites := {y // y ∈ hcp 1 1 ∧ y ≠ (0 : Point)}

def profile (k q : ℝ) : ℝ := (∑' y : sites, power k ‖stretch q y.val‖) / 2

theorem profile_eq (k : ℝ) (hq : 0 < q) : profile k q = siteEnergy (power k) (hcp 1 q) := by
  let f := vertical hq
  have f0 : f 0 = 0 := stretch_zero _
  let e : sites ≃ {y // y ∈ hcp 1 q ∧ y ≠ (0 : Point)} := f.subtypeEquiv (fun y => by
    rw [← stretch_sites hq]
    have hm : f y ∈ f '' hcp 1 1 ↔ y ∈ hcp 1 1 := by
      constructor
      · rintro ⟨u,hu,e⟩
        exact f.injective e ▸ hu
      · exact Set.mem_image_of_mem _
    exact and_congr hm.symm (by rw [← f0, f.injective.ne_iff, f0]))
  rw [profile,siteEnergy,pointedEnergy,← e.tsum_eq]
  simp only [dist_zero_left]
  rfl

theorem powerSum {U : Set Point} {X : Periodic} (h : X.sites = U) (hk : 3 < k) :
    Summable (fun y : {y // y ∈ U ∧ y ≠ (0:Point)} => power k ‖y.val‖) := by
  subst U
  simpa only [dist_zero_left] using Block.series X 0 hk

theorem powerPos {U : Set Point} {X : Periodic} (h : X.sites = U) (hk : 3 < k)
    (h0 : (0:Point) ∈ U) : 0 < siteEnergy (power k) U := by
  have hn : X.shift (fun _ => 1) ≠ 0 := by
    intro he
    have hzero : X.shift 0 = 0 := by
      rw [Periodic.shift,show (WithLp.toLp 2 (fun i => (((0 : Block.Index) i) : ℝ)) : Point) = 0
        by ext; simp,map_zero]
    have eq := Block.shiftInj X (he.trans hzero.symm)
    have : (1:ℤ) = 0 := congrFun eq 0
    omega
  have mem : X.shift (fun _ => 1) ∈ U := by
    subst U
    have hs := Tiling.add_shift h0
      ⟨X.shift (fun _ => 1),(Tiling.shifts X _).mpr ⟨_,rfl⟩⟩
    rw [zero_add] at hs
    exact hs
  unfold siteEnergy pointedEnergy
  simp only [dist_zero_left]
  refine div_pos ((powerSum h hk).tsum_pos (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    ⟨_,mem,hn⟩ ?_) (by norm_num)
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _

theorem profile_pos (hk : 3 < k) (hq : 0 < q) : 0 < profile k q := by
  rw [profile_eq k hq]
  apply powerPos (Hexagonal.sites zero_lt_one hq) hk
  exact ⟨0,0,0,0,.inl rfl,by simp,by simp,by simp⟩

theorem profile_cont (hk : 3 < k) : ContinuousOn (profile k) (Set.Ioi 0) := by
  intro q hq
  have hp : 0 < q := hq
  let m := min 1 (q/2)
  have hm : 0 < m := lt_min zero_lt_one (half_pos hp)
  have sm := (powerSum (Hexagonal.sites zero_lt_one zero_lt_one) hk).mul_left (m ^ (-k))
  let f (t : ℝ) (y : sites) := power k ‖stretch t y.val‖
  have hg : ContinuousAt (profile k) q := by
    apply Tendsto.div_const _ 2
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := f q) sm ?_ ?_
    · intro y
      have hv : 0 < ‖stretch q y.val‖ :=
        (mul_pos hm (norm_pos_iff.mpr y.property.2)).trans_le
          (stretch_lower hm (min_le_left _ _) ((min_le_right _ _).trans (half_le_self hp.le)) _)
      exact ((stretch_cont y.val).norm.continuousAt.rpow_const (.inl hv.ne')).tendsto
    · filter_upwards [eventually_gt_nhds
        (show m < q from (min_le_right _ _).trans_lt (half_lt_self hp))] with t ht
      intro y
      unfold f power
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.mul_rpow hm.le (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (norm_pos_iff.mpr y.property.2))
        (stretch_lower hm (min_le_left _ _) ht.le _) (by linarith)
  exact hg.continuousWithinAt

theorem rescaleH (ha : 0 < a) (hd : 0 < d) (k : ℝ) :
    (Hexagonal.cell ha hd).energy (power k) = a^(-k) * profile k (d/a) := by
  rw [Hexagonal.energy,profile_eq k (div_pos hd ha)]
  have he : Dilate.cloud a (hcp 1 (d/a)) = hcp a d := by
    ext x
    constructor
    · rintro ⟨y,⟨i,j,l,u,hu,h₀,h₁,h₂⟩,rfl⟩
      refine ⟨i,j,l,u,hu,?_,?_,?_⟩
      all_goals simp only [PiLp.smul_apply,smul_eq_mul,h₀,h₁,h₂]; field_simp
    · rintro ⟨i,j,l,u,hu,h₀,h₁,h₂⟩
      refine ⟨a⁻¹ • x,⟨i,j,l,u,hu,?_,?_,?_⟩,smul_inv_smul₀ ha.ne' x⟩
      all_goals simp only [PiLp.smul_apply,smul_eq_mul,h₀,h₁,h₂]; field_simp
  have eq := Dilate.pointed (W := power k) (V := power k) (m := a^(-k))
    ha (fun r hr => Real.mul_rpow ha.le hr.le) (hcp 1 (d/a)) 0
  rw [he,smul_zero] at eq
  exact eq

end Radius
end Crystal
