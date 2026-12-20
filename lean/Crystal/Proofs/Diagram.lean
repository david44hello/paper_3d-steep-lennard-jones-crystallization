-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Winners

public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

theorem low_pressure_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      ∀ p : ℝ, 0 ≤ p → p < (D s).pStar → winners b s p ((D s).H p) := by
  obtain ⟨C,c,d,B,p₀,_,sc,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  refine ⟨positive,fun p hp lt => ?_⟩
  obtain ⟨a,e⟩ := hs.2 p hp
  exact a.onlyH sc e (root ▸ mono hp positive.le lt)

theorem coexistence_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      occurs b s (D s).pStar ((D s).H (D s).pStar) ∧
      occurs b s (D s).pStar ((D s).F (D s).pStar) ∧
      (∀ X : Periodic, minimizes b s (D s).pStar X ↔
        congruent X.sites ((D s).H (D s).pStar) ∨ congruent X.sites ((D s).F (D s).pStar)) ∧
      ∀ p : ℝ, 0 ≤ p → occurs b s p ((D s).H p) → occurs b s p ((D s).F p) →
        p = (D s).pStar := by
  obtain ⟨C,c,d,B,p₀,_,sc,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  obtain ⟨a,e⟩ := hs.2 _ positive.le
  obtain ⟨hitH,winH⟩ := a.chooseH sc e root.ge
  obtain ⟨hitF,winF⟩ := a.chooseF sc e root.le
  refine ⟨positive,hitH,hitF,fun X => ⟨fun hx => ?_,fun h => h.elim (winH X) (winF X)⟩,
    fun p hp h f => ?_⟩
  · exact (a.comparison sc e X).2 ((a.optimal sc e X).mp hx)
  · exact mono.injOn hp positive.le (((hs.2 p hp).1.shared h f).trans root.symm)

theorem high_pressure_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).pStar ∧
      ∀ p : ℝ, (D s).pStar < p → winners b s p ((D s).F p) := by
  obtain ⟨C,c,d,B,p₀,_,sc,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  refine ⟨positive,fun p lt => ?_⟩
  have hp := positive.le.trans lt.le
  obtain ⟨a,e⟩ := hs.2 p hp
  exact a.onlyF sc e (lt_of_lt_of_eq (mono positive.le hp lt) root)

theorem volume_drop_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, 0 < (D s).vF (D s).pStar ∧
      (D s).vF (D s).pStar < (D s).vH (D s).pStar := by
  obtain ⟨C,c,d,B,p₀,_,_,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  have a := (hs.2 _ positive.le).1
  have hu := a.unit_pos
  have hf := a.positive.1
  have denom := (hs.1.inverseScale _ positive).1
  obtain ⟨_,slope⟩ := hs.1.profile
  have hg := (slope _ positive).2.2
  constructor
  · unfold Branches.vF
    positivity
  · apply sub_pos.mp
    rw [hs.1.jump positive root hu]
    exact div_pos (mul_pos (pow_pos hu _) hg) denom

theorem axial_crossing_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∀ᶠ s : ℝ in atTop, StrictMonoOn (D s).axis (Set.Ici 0) ∧
      (D s).pAx ∈ Set.Ioo 0 (D s).pStar ∧
      ∀ p : ℝ, 0 ≤ p → ((D s).axis p = ideal ↔ p = (D s).pAx) := by
  obtain ⟨C,c,d,B,p₀,_,_,assumptions⟩ := data
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  obtain ⟨positive,root⟩ := hs.1.crossing mono
  exact hs.1.axis positive root

/-- The contact term on the very same cut as the deletion, defect, strain
and bulk-gap terms. Pruning cannot erase an interface at no cost. -/
theorem coexistence_cut (b : ℝ) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop,
      0 < c * ((T s).model (D s).pStar).J ∧
      ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧
        K.bound C ((T s).model (D s).pStar) c ∧
        c * ((T s).model (D s).pStar).J * K.M ≤ K.excess ((T s).model (D s).pStar) := by
  obtain ⟨C,c,d,B,p₀,hC,sc,assumptions⟩ := data
  refine ⟨C,c,hC,sc.cpos,?_⟩
  filter_upwards [assumptions] with s hs
  have mono := hs.1.decreasing fun p hp => (hs.2 p hp).1.unit_pos
  have positive := (hs.1.crossing mono).1
  have e := (hs.2 _ positive.le).2
  refine ⟨mul_pos sc.cpos e.tail,fun X => ?_⟩
  obtain ⟨K,hv,hb⟩ := Assembly.assemble sc e X
  exact ⟨K,hv,hb,Cut.wall_projection hv sc.cpos e.pressure hb⟩

theorem interface_cost_proof (b : ℝ) (_hb : 1 < b) (D : ℝ → Branches) (T : ℝ → PathData)
    (data : phaseData b D T) :
    ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop,
      0 < c * ((T s).model (D s).pStar).J ∧
      ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧
        c * ((T s).model (D s).pStar).J * K.M ≤ K.excess ((T s).model (D s).pStar) := by
  obtain ⟨C,c,hC,hc,h⟩ := coexistence_cut b D T data
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with s hs
  refine ⟨hs.1,fun X => ?_⟩
  obtain ⟨K,v,_,projection⟩ := hs.2 X
  exact ⟨K,v,projection⟩

end Crystal
