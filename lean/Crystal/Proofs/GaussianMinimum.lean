-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.GaussianMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Gaussian

open CompactPairs Block

variable {n : ℕ} {α l : ℝ}

def incident (α : ℝ) (x : Fin n → Point) (i : Fin n) :=
  ∑ j ∈ Finset.univ.erase i, gauss α (dist (x i) (x j))

def remainder (α : ℝ) (x : Fin n → Point) (i : Fin n) :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    gauss α (dist (x j) (x k))

theorem split (α : ℝ) (x : Fin n → Point) (i : Fin n) :
    cost (gauss α) x = remainder α x i + 2 * incident α x i := by
  have one (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      incident α x j = (∑ k ∈ (Finset.univ.erase i).erase j, gauss α (dist (x j) (x k))) +
        gauss α (dist (x i) (x j)) := by
    rw [dist_comm (x i),Finset.erase_right_comm]
    exact (Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩)).symm
  change (∑ j, incident α x j) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Finset.sum_congr rfl one,
    Finset.sum_add_distrib]
  unfold incident remainder
  ring

theorem noCollision (ha : 0 < α) (hl : 0 < l) (room : n * bound α < ((box ⌊l⌋₊).card : ℝ))
    {x : Fin n → Point} (hx : ∀ i, x i ∈ cube l)
    (hmin : ∀ u : Fin n → Point, (∀ i, u i ∈ cube l) →
      cost (gauss α) x ≤ cost (gauss α) u) : Function.Injective x := by
  intro i j eq
  by_contra hne
  have expensive : 1 ≤ incident α x i := by
    have h := Finset.single_le_sum (f := fun k => gauss α (dist (x i) (x k)))
      (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ j⟩ : j ∈ Finset.univ.erase i)
    have he : gauss α (dist (x i) (x j)) = 1 := by simp [eq,gauss]
    exact he.ge.trans h
  obtain ⟨y,hy,cheap⟩ := move ha hl room x
  let u := Function.update x i y
  have keep (k : Fin n) (hk : k ∈ Finset.univ.erase i) :
      u k = x k := Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
  have lower := hmin u (fun k => by
    by_cases he : k = i
    · simpa [u,he] using hy
    · rw [keep k (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)]
      exact hx k)
  have rest : remainder α u i = remainder α x i := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun r hr => ?_
    rw [keep k hk,keep r (Finset.mem_erase.mp hr).2]
  have upper : incident α u i < 1 := by
    apply lt_of_le_of_lt _ cheap
    have eq' : incident α u i = ∑ k ∈ Finset.univ.erase i, gauss α (dist y (x k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show u i = y from Function.update_self _ _ _,keep k hk]
    rw [eq']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
      (fun _ _ _ => (Real.exp_pos _).le)
  rw [split _ x i,split _ u i,rest] at lower
  linarith only [lower,upper,expensive]

theorem least (ha : 0 < α) (hl : 0 < l) (room : n * bound α < ((box ⌊l⌋₊).card : ℝ)) :
    ∃ e, IsLeast (boxValues (gauss α) n l) e := by
  let K : Set (Fin n → Point) := Set.univ.pi fun _ => cube l
  have compact : IsCompact K := isCompact_univ_pi fun _ => FreeBounds.closedCube _
  have nonempty : K.Nonempty :=
    ⟨fun _ => 0, fun _ _ _ => ⟨le_rfl,hl.le⟩⟩
  have cont : Continuous (cost (n := n) (E := Point) (gauss α)) := by
    unfold CompactPairs.cost gauss
    fun_prop
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn nonempty cont.continuousOn
  have hi : Function.Injective x := noCollision ha hl room
    (fun i => hx i (Set.mem_univ _)) (fun u hu => hmin (show u ∈ K from fun i _ => hu i))
  let S := Finset.univ.image x
  have hs : inBox n l S := by
    refine ⟨(Finset.card_image_of_injective _ hi).trans (Finset.card_fin _),?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hx i (Set.mem_univ _)
  refine ⟨_,⟨S,hs,rfl⟩,?_⟩
  rintro _ ⟨T,hT,rfl⟩
  have spaced' : spaced T 0 := fun _ _ _ _ _ => dist_nonneg
  obtain ⟨u,hu,hcost⟩ := enumerate (gauss α) hT.1 hT.2 spaced'
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold finiteEnergy S
  have he := imageCost (gauss α) hi
  rw [Subsingleton.elim (fun u v : Point => Classical.propDecidable (u = v))
    (inferInstance : DecidableEq Point)] at he
  rw [he,← hcost]
  exact div_le_div_of_nonneg_right (hmin hu.1) (by norm_num)

theorem attained (ha : 0 < α) {w : ℝ} (hw : 0 < w) (hl : 8*bound α < w) :
    Positive.attained (gauss α) w := by
  intro L hL
  filter_upwards [hL.1,many hw hL hl] with n hn hroom
  exact least ha hn hroom

end Gaussian

/-- The Gaussian case includes attainment for every sufficiently dilute
cube sequence, by a finite grid test that rules out coinciding particles. -/
theorem gaussianFromFamily {α : ℝ} (f : Repulsive.family true) (ha : 0 < α) :
    gaussianData α := by
  obtain ⟨C,c,d,B,p₀,s₀,M,hc,sc,h₀,cont,hx⟩ := f
  have hsp : Tendsto Repulsive.spacing atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < Real.sqrt 2))
  have htop : Tendsto (fun w => α * Repulsive.spacing w ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hsp).const_mul_atTop ha
  filter_upwards [eventually_gt_atTop (8 * Gaussian.bound α),eventually_gt_atTop (0:ℝ),
    htop.eventually (eventually_ge_atTop (s₀*(M s₀).zF^2))] with w room hw hy
  obtain ⟨s,hs,he⟩ := Repulsive.parameterRange hc h₀ (cont rfl) (fun s h => (hx s h).1) _ hy
  obtain ⟨a,e⟩ := hx s hs
  have hs' := h₀.trans_le hs
  have hz : 0 < (M s).zF := by linarith only [Repulsive.spacingBound a hc hs']
  exact Positive.reduce (Positive.gaussian ha) hw (Gaussian.attained ha hw room)
    (Repulsive.fromAssembly a hc hs' sc e) (div_pos hz (Repulsive.spacing_pos hw))
    (Real.exp_pos _) (Repulsive.gaussianUnits a hw he)
    (div_mul_cancel₀ _ (Repulsive.spacing_pos hw).ne')

end Crystal
