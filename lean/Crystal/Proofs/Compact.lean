-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Defs.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace CompactPairs

variable {E : Type} [MetricSpace E] {n : ℕ} {A : Set E} {δ : ℝ}

def spaced (S : Finset E) (δ : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y

def domain (n : ℕ) (A : Set E) (δ : ℝ) : Set (Fin n → E) :=
  (Set.univ.pi fun _ => A) ∩ {x | ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)}

def cost (W : Potential) (x : Fin n → E) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, W (dist (x i) (x j))

theorem compact (hA : IsCompact A) : IsCompact (domain n A δ) := by
  apply (isCompact_univ_pi fun _ => hA).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

theorem inj (hd : 0 < δ) {x : Fin n → E} (hx : x ∈ domain n A δ) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := hx.2 i j hne
  rw [hij, dist_self] at h
  exact hd.not_ge h

theorem continuousCost {W : Potential} (hw : ContinuousOn W (Set.Ioi 0))
    (hd : 0 < δ) : ContinuousOn (cost W) (domain n A δ) := by
  unfold cost
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  apply hw.comp ((continuous_apply i).dist (continuous_apply j)).continuousOn
  exact fun _ hx => hd.trans_le (hx.2 i j (Finset.mem_erase.mp hj).1.symm)

theorem imageCost {x : Fin n → E} (W : Potential) (hin : Function.Injective x) :
    pairSum W (Finset.univ.image x) = cost W x := by
  unfold pairSum cost
  rw [Finset.sum_image hin.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.image_erase hin, Finset.sum_image hin.injOn]

theorem enumerate (W : Potential) {S : Finset E}
    (hc : S.card = n) (ha : (S : Set E) ⊆ A) (hs : spaced S δ) :
    ∃ x ∈ domain n A δ, cost W x = pairSum W S := by
  let g := (Finset.equivFinOfCardEq hc).symm
  let x : Fin n → E := fun i => (g i).val
  have hi : Function.Injective x := fun _ _ h => g.injective (Subtype.ext h)
  have heq : Finset.univ.image x = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (g i).property
    · intro hy
      obtain ⟨i, rfl'⟩ := g.surjective ⟨y, hy⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val rfl'⟩
  refine ⟨x, ⟨fun i _ => ha (g i).property, ?_⟩, ?_⟩
  · exact fun i j h => hs _ (g i).property _ (g j).property (hi.ne h)
  · rw [← imageCost W hi, heq]

/-- Minimize a continuous pair interaction on a compact set with prescribed
minimum separation. The argument uses labelled tuples only inside the proof. -/
theorem minimum {W : Potential} (hw : ContinuousOn W (Set.Ioi 0))
    (hA : IsCompact A) (hd : 0 < δ)
    (hne : ∃ S : Finset E, S.card = n ∧ (S : Set E) ⊆ A ∧ spaced S δ) :
    ∃ U : Finset E, U.card = n ∧ (U : Set E) ⊆ A ∧
      ∀ S : Finset E, S.card = n → (S : Set E) ⊆ A → spaced S δ →
        pairSum W U ≤ pairSum W S := by
  obtain ⟨S, hc, ha, hs⟩ := hne
  obtain ⟨x, hx, _⟩ := enumerate W hc ha hs
  obtain ⟨u, hu, hmin⟩ := (compact hA).exists_isMinOn ⟨x, hx⟩ (continuousCost hw hd)
  have hi := inj hd hu
  refine ⟨Finset.univ.image u, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_fin]
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hu.1 i (Set.mem_univ _)
  · intro V hV hA' hd'
    obtain ⟨v, hv, he⟩ := enumerate W hV hA' hd'
    rw [imageCost W hi, ← he]
    exact hmin hv

theorem continuousPower (k : ℝ) : ContinuousOn (power k) (Set.Ioi 0) := by
  exact (continuous_id.continuousOn.rpow_const (p := -k)
    fun x hx => Or.inl (ne_of_gt (show 0 < x from hx)))

theorem continuousLJ (b s : ℝ) : ContinuousOn (lj b s) (Set.Ioi 0) :=
  (continuousPower (b*s)).sub ((continuousPower s).const_mul b)

theorem translate (W : Potential) (S : Finset Point) (a : Point) :
    finiteEnergy W (S.image fun x => x - a) = finiteEnergy W S := by
  have hi : Function.Injective (fun x : Point => x - a) := fun _ _ h => sub_left_inj.mp h
  unfold finiteEnergy pairSum
  rw [Subsingleton.elim (fun x y : Point => Classical.propDecidable (x = y))
        (inferInstance : DecidableEq Point), Finset.sum_image hi.injOn]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.image_erase hi S x, Finset.sum_image hi.injOn]
  exact Finset.sum_congr rfl fun y _ => by rw [dist_sub_right]

theorem translateNear {W : Potential} {R e : ℝ}
    (he : e ∈ freeValues W n)
    (tight : ∀ S : Finset Point, S.card = n → finiteEnergy W S = e →
      (∃ a : Point, ∀ x ∈ S, dist x a ≤ R) ∧ spaced S δ) :
    ∃ U : Finset Point, U.card = n ∧ (U : Set Point) ⊆ Metric.closedBall 0 R ∧
      spaced U δ ∧ finiteEnergy W U = e := by
  obtain ⟨S, hc, hs⟩ := he
  obtain ⟨⟨a, ha⟩, hsep⟩ := tight S hc hs
  have hi : Function.Injective (fun x : Point => x - a) := fun _ _ h => sub_left_inj.mp h
  refine ⟨S.image fun x => x - a, (Finset.card_image_of_injective S hi).trans hc,
    ?_, ?_, (translate W S a).trans hs⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha x hx
  · intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [dist_sub_right]
    exact hsep u hu v hv (fun h => hne (congrArg (fun z => z - a) h))

theorem freeAttained {b s : ℝ} (h : SurfaceInputs (lj b s)) (hn : 0 < n) :
    freeMin (lj b s) n ∈ freeValues (lj b s) n := by
  obtain ⟨ne, _⟩ := h.feasible n hn
  obtain ⟨R, δ, η, hd, heta, ht⟩ := h.compactness n hn
  let W := lj b s
  have near : ∀ e ∈ freeValues W n, e < freeMin W n + η →
      ∃ U : Finset Point, U.card = n ∧ (U : Set Point) ⊆ Metric.closedBall 0 R ∧
        spaced U δ ∧ finiteEnergy W U = e :=
    fun _ he hlt => translateNear he fun S hc hs => ht S hc (hs ▸ hlt : finiteEnergy W S < _)
  obtain ⟨e, he, hlt⟩ := exists_lt_of_csInf_lt ne
    (show freeMin W n < freeMin W n + η from lt_add_of_pos_right _ heta)
  obtain ⟨V, hv, hA, hd', hev⟩ := near e he hlt
  obtain ⟨U, hu, _, hmin⟩ := minimum (continuousLJ b s)
    (isCompact_closedBall (0 : Point) R) hd (n := n) ⟨V, hv, hA, hd'⟩
  have least : IsLeast (freeValues W n) (finiteEnergy W U) := by
    refine ⟨⟨U, hu, rfl⟩, ?_⟩
    intro y hy
    rcases lt_or_ge y (freeMin W n + η) with hnear | hfar
    · obtain ⟨T, hc, ha, hδ, ht'⟩ := near y hy hnear
      rw [← ht']
      exact div_le_div_of_nonneg_right (hmin T hc ha hδ) (by norm_num)
    · have le : finiteEnergy W U ≤ finiteEnergy W V :=
        div_le_div_of_nonneg_right (hmin V hv hA hd') (by norm_num)
      exact le.trans (hev.le.trans (hlt.le.trans hfar))
  unfold freeMin
  rw [least.csInf_eq]
  exact least.1

end CompactPairs
end Crystal
