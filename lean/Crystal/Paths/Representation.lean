-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paths.VelocityBound
public import Crystal.Paths.Coefficients
public import Crystal.Geo.MaxNormExtension

/-! The first variation of a long distance as a combination of those of the contacts, with a bound
for the absolute sum of the coefficients. -/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Paths
open Crystal.Branch

variable {q : Cr} {z : ℝ × ℝ} {CI K K' : ℝ} {N r r' : ℕ} {x y : Ix} {b : Ix → Ix → ℝ}

/-- The first variation of the distance of two labels as a linear functional of the field. -/
def linMap (q : Cr) (z : ℝ × ℝ) (k l : Ix) : (Ix → E3) →ₗ[ℝ] ℝ where
  toFun u := Lin q z u k l
  map_add' u v := by
    simp only [Lin, Pi.add_apply]
    rw [← add_div, ← inner_add_right]
    congr 2
    abel
  map_smul' c u := by
    simp only [Lin, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, real_inner_smul_right, mul_div_assoc]

@[simp] theorem linMap_apply (q : Cr) (z : ℝ × ℝ) (k l : Ix) (u : Ix → E3) :
    linMap q z k l u = Lin q z u k l := rfl

/-- The first variation of the distance of two labels at graph distance at most `N` is a
combination of the first variations of the contacts in the ball of radius `N + 2`, and the absolute
sum of the coefficients is at most `27 CI N²`. -/
theorem exists_feas (hz : Adz q (1 / 1000) z) (hI : RigInf q z CI) (hC : 0 ≤ CI)
    (hy : y ∈ B q x N) (hne : y ≠ x) : ∃ b, Feas q z (N + 2) (27 * CI * N ^ 2) x y b := by
  classical
  obtain ⟨b, hb, hs⟩ := Geo.l1_rep (ι := EP q x (N + 2))
    (LinearMap.pi fun e => linMap q z e.1.1 e.1.2) (linMap q z x y)
    (K := 27 * CI * N ^ 2) (by positivity) fun u =>
      velocity_bound hz hI hC hy hne (norm_nonneg _) fun e he =>
        norm_le_pi_norm (LinearMap.pi (fun e : EP q x (N + 2) => linMap q z e.1.1 e.1.2) u) ⟨e, he⟩
  obtain ⟨b', hb', h0⟩ : ∃ b' : Ix → Ix → ℝ, (∀ e : EP q x (N + 2), b' e.1.1 e.1.2 = b e) ∧
      ∀ k l, (k, l) ∉ EP q x (N + 2) → b' k l = 0 :=
    ⟨fun k l => if h : (k, l) ∈ EP q x (N + 2) then b ⟨(k, l), h⟩ else 0,
      fun e => dite_eq_left e.2, fun k l hkl => dite_eq_right hkl⟩
  refine ⟨b', h0, fun u => ?_, ?_⟩
  · refine (hb u).trans (Eq.trans ?_ (Finset.sum_coe_sort (EP q x (N + 2))
      fun e => b' e.1 e.2 * Lin q z u e.1 e.2))
    exact Finset.sum_congr rfl fun e _ => by rw [hb']; rfl
  · refine (Eq.trans ?_ (Finset.sum_congr rfl fun e _ => congrArg abs (hb' e))).trans_le hs
    exact (Finset.sum_coe_sort (EP q x (N + 2)) fun e => |b' e.1 e.2|).symm

/-- The contacts of a graph ball increase with the radius. -/
theorem EP_mono (q : Cr) (x : Ix) (h : r ≤ r') : EP q x r ⊆ EP q x r' := fun e he => by
  rw [mem_EP] at he ⊢
  exact ⟨⟨B_mono q x h he.1.1, B_mono q x h he.1.2⟩, he.2⟩

/-- A feasible array stays feasible for a larger ball and a larger bound. -/
theorem Feas.mono (h : Feas q z r K x y b) (hr : r ≤ r') (hK : K ≤ K') :
    Feas q z r' K' x y b := by
  refine ⟨fun k l hkl => h.supp k l fun hm => hkl (EP_mono q x hr hm), fun u => ?_, ?_⟩
  · rw [h.rep u]
    exact Finset.sum_subset (EP_mono q x hr) fun e _ he => by rw [h.supp _ _ he, zero_mul]
  · refine le_trans (le_of_eq ?_) (h.l1.trans hK)
    exact (Finset.sum_subset (EP_mono q x hr) fun e _ he => by rw [h.supp _ _ he, abs_zero]).symm

end Crystal.Paths
