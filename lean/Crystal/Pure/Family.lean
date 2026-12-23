-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.TaylorTools
public import Crystal.Branch.ImplicitBranch
public import Crystal.Pure.SplitBalance

/-! What the two pure crystals have in common: smooth and homogeneous volumes and site sums, and
branches of minimizers of energies that are affine in one parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option maxSynthPendingDepth 3
namespace Crystal.Pure

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First and second derivative of an energy that is affine in the parameter. -/
theorem fderiv_affine {H₀ K : E → ℝ} {y : E} (h0 : ContDiffAt ℝ 2 H₀ y) (hK : ContDiffAt ℝ 2 K y)
    (u : ℝ) : fderiv ℝ (fun y => H₀ y + u*K y) y = fderiv ℝ H₀ y + u • fderiv ℝ K y ∧
      fderiv ℝ (fderiv ℝ fun y => H₀ y + u*K y) y =
        fderiv ℝ (fderiv ℝ H₀) y + u • fderiv ℝ (fderiv ℝ K) y := by
  have e : fderiv ℝ (fun y => H₀ y + u*K y) =ᶠ[𝓝 y]
      fun w => fderiv ℝ H₀ w + u • fderiv ℝ K w := by
    filter_upwards [differentiable_near h0, differentiable_near hK] with w h1 h2
    exact (h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul u)).fderiv
  refine ⟨e.self_of_nhds, ?_⟩
  rw [e.fderiv_eq]
  exact ((differentiable_fderiv h0).hasFDerivAt.add
    ((differentiable_fderiv hK).hasFDerivAt.const_smul u)).fderiv

/-- A continuous branch of nondegenerate critical points of an energy that is affine in the
parameter is smooth, and its derivative solves the linearized equation. -/
theorem affine_branch [FiniteDimensional ℝ E] {A : Set E} (hA : IsOpen A) {H₀ K : E → ℝ}
    (h0 : ContDiffOn ℝ ∞ H₀ A) (hK : ContDiffOn ℝ ∞ K A) {z : ℝ → E} {I : Set ℝ}
    (hzA : ∀ u ∈ I, z u ∈ A) (hcrit : ∀ u ∈ I, fderiv ℝ (fun y => H₀ y + u*K y) (z u) = 0)
    {u₀ m : ℝ} (hu : u₀ ∈ I) (hm : 0 < m) (hz : ContinuousWithinAt z I u₀)
    (hlow : ∀ e, m*‖e‖^2 ≤ fderiv ℝ (fderiv ℝ fun y => H₀ y + u₀*K y) (z u₀) e e) :
    ∃ ζ : E, HasDerivWithinAt z ζ I u₀ ∧
      fderiv ℝ (fderiv ℝ fun y => H₀ y + u₀*K y) (z u₀) ζ = -fderiv ℝ K (z u₀) ∧
      (∀ ζ', fderiv ℝ (fderiv ℝ fun y => H₀ y + u₀*K y) (z u₀) ζ' = -fderiv ℝ K (z u₀) →
        ζ' = ζ) ∧
      ∃ g : ℝ → E, ContDiffAt ℝ ∞ g u₀ ∧ ∀ᶠ u in 𝓝[I] u₀, z u = g u := by
  have two : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have a0 : ∀ u ∈ I, ContDiffAt ℝ ∞ H₀ (z u) := fun u hu => h0.contDiffAt (hA.mem_nhds (hzA u hu))
  have aK : ∀ u ∈ I, ContDiffAt ℝ ∞ K (z u) := fun u hu => hK.contDiffAt (hA.mem_nhds (hzA u hu))
  have hB' := (fderiv_affine ((a0 u₀ hu).of_le two) ((aK u₀ hu).of_le two) u₀).2
  set B := fderiv ℝ (fderiv ℝ fun y => H₀ y + u₀*K y) (z u₀) with hB
  obtain ⟨L, hL⟩ := Crystal.Branch.coercive_equiv B hm hlow
  let G : ℝ × E → E →L[ℝ] ℝ := fun p => fderiv ℝ H₀ p.2 + p.1 • fderiv ℝ K p.2
  have d0 : ContDiffAt ℝ ∞ (fderiv ℝ H₀) (z u₀) := (a0 u₀ hu).fderiv_right (by norm_cast)
  have dK : ContDiffAt ℝ ∞ (fderiv ℝ K) (z u₀) := (aK u₀ hu).fderiv_right (by norm_cast)
  have hG : ContDiffAt ℝ ∞ G (u₀, z u₀) :=
    (ContDiffAt.comp (u₀, z u₀) d0 contDiffAt_snd).add
      (contDiffAt_fst.smul (ContDiffAt.comp (u₀, z u₀) dK contDiffAt_snd))
  have e0 := differentiable_fderiv ((a0 u₀ hu).of_le two)
  have eK := differentiable_fderiv ((aK u₀ hu).of_le two)
  have hGd : HasFDerivAt G ((fderiv ℝ (fderiv ℝ H₀) (z u₀)).comp (.snd ℝ ℝ E) +
      (u₀ • (fderiv ℝ (fderiv ℝ K) (z u₀)).comp (.snd ℝ ℝ E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (fderiv ℝ K (z u₀)))) (u₀, z u₀) :=
    (HasFDerivAt.comp (u₀, z u₀) e0.hasFDerivAt hasFDerivAt_snd).add
      (HasFDerivAt.fun_smul (c := fun p : ℝ × E => p.1) (f := fun p : ℝ × E => fderiv ℝ K p.2)
        hasFDerivAt_fst (HasFDerivAt.comp (u₀, z u₀) eK.hasFDerivAt hasFDerivAt_snd))
  have hcomp : (L : E →L[ℝ] E →L[ℝ] ℝ) = fderiv ℝ G (u₀, z u₀) ∘L .inr ℝ ℝ E := by
    rw [hL, hGd.fderiv, hB']
    ext e v
    simp
  have hD1 : fderiv ℝ G (u₀, z u₀) (1, 0) = fderiv ℝ K (z u₀) := by
    rw [hGd.fderiv]
    ext v
    simp
  obtain ⟨hg, hd⟩ := Crystal.Branch.implicit_branch hu (by simp) hG L hcomp hz fun u hu => by
    rw [← hcrit u hu, (fderiv_affine ((a0 u hu).of_le two) ((aK u hu).of_le two) u).1]
  rw [hD1] at hd
  have hLB : ∀ e, L e = B e := fun e => by rw [← hL]; rfl
  refine ⟨_, hd, ?_, fun ζ' h => ?_, hg⟩
  · rw [← hLB, map_neg, L.apply_symm_apply]
  · rw [← hLB] at h
    rw [← map_neg, ← h, L.symm_apply_apply]

/-- First and second derivative under a scaling of values and arguments. -/
theorem fderiv_scaled {f g : E → ℝ} {k r : ℝ} {y : E} (h : g =ᶠ[𝓝 y] fun w => k*f (r • w)) :
    fderiv ℝ g y = (k*r) • fderiv ℝ f (r • y) ∧
      fderiv ℝ (fderiv ℝ g) y = (k*r*r) • fderiv ℝ (fderiv ℝ f) (r • y) := by
  have h1 : fderiv ℝ (fun w => k*f (r • w)) = fun w => (k*r) • fderiv ℝ f (r • w) := by
    funext w
    have := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun w => f (r • w)) k) w
    rw [Pi.smul_apply, fderiv_comp_smul, smul_smul] at this
    exact this
  have h2 := h.fderiv (𝕜 := ℝ)
  rw [h1] at h2
  refine ⟨h2.self_of_nhds, ?_⟩
  rw [h2.fderiv_eq]
  have := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun w => fderiv ℝ f (r • w)) (k*r)) y
  rw [Pi.smul_apply, fderiv_comp_smul, smul_smul] at this
  exact this

end Affine

/-! ### The common structure -/

/-- Volume and site sums of a family of crystals on an open cone of spacings: smooth, homogeneous
of degree `3` and `-σ`, with positive volume. -/
structure Fam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) (one : E)
    (vol : E → ℝ) (S : ℝ → E → ℝ) : Prop where
  isOpen : IsOpen A
  box : closedBall one (1/100) ⊆ A
  smul_mem : ∀ a : ℝ, 0 < a → ∀ z ∈ A, a • z ∈ A
  vol_pos : ∀ z ∈ A, 0 < vol z
  vol_smooth : ContDiffOn ℝ ∞ vol A
  S_smooth : ∀ σ : ℝ, 3 < σ → ContDiffOn ℝ ∞ (S σ) A
  vol_smul : ∀ a : ℝ, 0 < a → ∀ z ∈ A, vol (a • z) = a^3*vol z
  S_smul : ∀ σ a : ℝ, 0 < a → ∀ z ∈ A, S σ (a • z) = a^(-σ)*S σ z

theorem fam_F : Fam (Ioi 0) (1:ℝ) volF SF where
  isOpen := isOpen_Ioi
  box := fun _ hy => box_sub_pos (mem_closedBall_iff_norm.1 hy)
  smul_mem := fun _ ha _ hz => mul_pos ha hz
  vol_pos := fun _ hz => div_pos (pow_pos hz 3) (by positivity)
  vol_smooth := volF_smooth.contDiffOn
  S_smooth := fun σ _ => SF_smooth σ
  vol_smul := fun a _ z _ => by rw [volF, volF, smul_eq_mul]; ring
  S_smul := fun σ a ha z hz => by
    rw [smul_eq_mul, SF_scale σ (mul_pos ha hz), SF_scale σ (mem_Ioi.1 hz),
      Real.mul_rpow ha.le (mem_Ioi.1 hz).le, mul_assoc]

theorem ell_smul (α β a : ℝ) (z : R2) : ell α β (a • z) = a^2*ell α β z := by
  simp only [ell, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem fam_H : Fam Adm (1:R2) volH SH where
  isOpen := isOpen_Adm
  box := fun _ hy => box_sub_Adm (mem_closedBall_iff_norm.1 hy)
  smul_mem := fun a ha z hz => by
    refine ⟨mul_pos ha hz.1, mul_pos ha hz.2.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hz.2.2, pow_pos ha 2]
  vol_pos := fun z hz => by
    have h1 : 0 < z.2^2 - z.1^2/3 := by linarith [hz.2.2]
    have h2 := hz.1
    unfold volH; positivity
  vol_smooth := volH_smooth
  S_smooth := fun _ hσ => SH_smooth hσ
  vol_smul := fun a ha z _ => by
    have h : √((a*z.2)^2 - (a*z.1)^2/3) = a*√(z.2^2 - z.1^2/3) := by
      rw [show (a*z.2)^2 - (a*z.1)^2/3 = a^2*(z.2^2 - z.1^2/3) by ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    simp only [volH, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h]; ring
  S_smul := fun σ a ha z hz => by
    have h : ∀ i : Ix, (ell (aH i) (bH i) (a • z))^(-σ/2) =
        a^(-σ)*(ell (aH i) (bH i) z)^(-σ/2) := fun i => by
      rw [ell_smul, Real.mul_rpow (sq_nonneg a) (by rw [← hcp_length hz]; positivity),
        sq_rpow_half ha.le]
    rw [SH, SH, tsum_congr h, tsum_mul_left]; ring

end Crystal.Pure
