-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Physical
public import Crystal.Proofs.Copies

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

/-- A two-sided centered patch comparison at arbitrary fixed radii. -/
def patches (S U : Set Point) (o : Point) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ e : Point ≃ᵢ Point, e o = 0 ∧
    (∀ x ∈ S, dist x o ≤ R → e x ∈ U) ∧
    (∀ y ∈ U, dist y 0 ≤ R → e.symm y ∈ S)

namespace Extension

theorem closed (X : Periodic) : IsClosed X.sites := by
  have h : IsClosed (Tiling.L X : Set Point) :=
    (Tiling.L X).toAddSubgroup.isClosed_of_discreteTopology
  have repr : X.sites = ⋃ x ∈ X.reps, {y : Point | y - x ∈ Tiling.L X} := by
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · intro hy
      obtain ⟨x,hx,hs⟩ := Copies.split hy
      exact ⟨x,hx,hs⟩
    · rintro ⟨x,hx,hy⟩
      obtain ⟨j,hj⟩ := (Tiling.shifts X (y-x)).mp hy
      exact ⟨x,hx,j,by rw [← hj,add_sub_cancel]⟩
  rw [repr]
  exact isClosed_biUnion_finset fun x _ => h.preimage (continuous_id.sub continuous_const)

abbrev Pair := (Point → Point) × (Point → Point)

def encode (e : Point ≃ᵢ Point) : Pair := (e,e.symm)

theorem limit (o : Point) (e : ℝ → Point ≃ᵢ Point) (he : ∀ r, e r o = 0) :
    ∃ g : Pair, MapClusterPt g atTop (fun r => encode (e r)) := by
  have f := isCompact_univ_pi fun x : Point => isCompact_closedBall (0 : Point) (dist x o)
  have b := isCompact_univ_pi fun y : Point => isCompact_closedBall o (dist y 0)
  obtain ⟨g,_,hg⟩ := (f.prod b).exists_mapClusterPt
    (u := fun r => encode (e r)) (f := atTop) (by
      apply le_principal_iff.mpr
      rw [Filter.mem_map]
      apply Eventually.of_forall
      intro r
      constructor
      · intro x _
        change dist (e r x) 0 ≤ dist x o
        rw [← he r,(e r).dist_eq]
      · intro y _
        change dist ((e r).symm y) o ≤ dist y 0
        rw [← (e r).dist_eq,(e r).apply_symm_apply,he])
  exact ⟨g,hg⟩

theorem extend {S U : Set Point} {o : Point} (hs : IsClosed S) (hu : IsClosed U)
    (h : patches S U o) : congruent S U := by
  choose e he using fun r : ℝ => h (max 1 r) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨g,hg⟩ := limit o e (fun r => (he r).1)
  have relation (x y : Point) : dist (g.1 x) y = dist x (g.2 y) := by
    have hc : IsClosed {v : Pair | dist (v.1 x) y = dist x (v.2 y)} :=
      isClosed_eq (((continuous_apply x).comp continuous_fst).dist continuous_const)
        (continuous_const.dist ((continuous_apply y).comp continuous_snd))
    apply hc.mem_of_mapClusterPt hg
    apply Eventually.of_forall
    intro r
    change dist (e r x) y = dist x ((e r).symm y)
    rw [← (e r).dist_eq x ((e r).symm y),(e r).apply_symm_apply]
  have left : Function.LeftInverse g.2 g.1 := by
    intro x
    exact (dist_eq_zero.mp ((relation x (g.1 x)).symm.trans (dist_self _))).symm
  have right : Function.RightInverse g.2 g.1 := by
    intro y
    exact dist_eq_zero.mp ((relation (g.2 y) y).trans (dist_self _))
  let f : Point ≃ᵢ Point :=
    ⟨⟨g.1,g.2,left,right⟩,Isometry.of_dist_eq fun x y =>
      (relation x (g.1 y)).trans (congrArg (dist x) (left y))⟩
  refine ⟨f,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hc : IsClosed {v : Pair | v.1 x ∈ U} :=
      hu.preimage ((continuous_apply x).comp continuous_fst)
    apply hc.mem_of_mapClusterPt hg
    filter_upwards [eventually_ge_atTop (dist x o)] with r hr
    exact (he r).2.1 x hx (hr.trans (le_max_right _ _))
  · intro y hy
    refine ⟨g.2 y,?_,right y⟩
    have hc : IsClosed {v : Pair | v.2 y ∈ S} :=
      hs.preimage ((continuous_apply y).comp continuous_snd)
    apply hc.mem_of_mapClusterPt hg
    filter_upwards [eventually_ge_atTop (dist y 0)] with r hr
    exact (he r).2.2 y hy (hr.trans (le_max_right _ _))

/-- The remaining local geometric assertion only concerns one finite
observation ball at a time. Its frame may depend on the ball. -/
def localRigidity (C : Charts) (A : Model) : Prop :=
  ∀ (U : Periodic) (K : Cut), K.valid C U →
    K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C A = 0 →
    ∃ x ∈ K.regular, patches U.sites
      (if K.cubic x then fcc A.zF else hcp A.z₁ (Model.layer A.z₁ A.z₂)) x

theorem global {C : Charts} {A : Model} (hc : C.valid) (ha : A.allowed)
    (hr : A.relaxed C.box) (charts : localRigidity C A) : Physical.rigidity C A := by
  intro U K hv hm hi hw hq
  obtain ⟨x,_,h⟩ := charts U K hv hm hi hw hq
  obtain ⟨hf,ha',hd⟩ := Physical.dimensions hc ha hr
  split at h
  · right
    exact extend (closed U) (Cubic.sites hf ▸ closed (Cubic.lattice hf)) h
  · left
    exact extend (closed U) (Hexagonal.sites ha' hd ▸ closed (Hexagonal.cell ha' hd)) h

theorem cubic {C : Charts} {A : Model} (hf : 0 < A.zF)
    (charts : localRigidity C A) : cubicRigidity C A := by
  intro U K hv hm hi hw hq all
  obtain ⟨x,hx,h⟩ := charts U K hv hm hi hw hq
  simp only [all x hx,ite_true] at h
  exact extend (closed U) (Cubic.sites hf ▸ closed (Cubic.lattice hf)) h

end Extension

end Crystal
