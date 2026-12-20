-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Extension
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Propagation

def period (U : Set Point) (v : Point) := ∀ x, x+v ∈ U ↔ x ∈ U

/-- Every point can be moved within r of any specified center, using
only translations that preserve the entire site set. -/
def net (U : Set Point) (r : ℝ) := ∀ x o : Point, ∃ v,
  period U v ∧ dist (x+v) o ≤ r

def agrees (S U : Set Point) (o : Point) (r : ℝ) :=
  ∀ x, dist x o ≤ r → (x ∈ S ↔ x ∈ U)

def radius (X : Periodic) := ∑ i, ‖Tiling.basis X i‖

theorem latticeNet (X : Periodic) {r : ℝ} (hr : radius X ≤ r) : net X.sites r := by
  intro x o
  let u := ZSpan.floor (Tiling.basis X) (o-x)
  refine ⟨u.val,?_,?_⟩
  · intro y
    refine ⟨fun hy => ?_,fun hy => Tiling.add_shift hy u⟩
    have h := Tiling.add_shift hy (-u)
    simpa using h
  · rw [dist_comm,dist_eq_norm,← sub_sub]
    exact (ZSpan.norm_fract_le (Tiling.basis X) (o-x)).trans hr

theorem moved {S : Set Point} {r : ℝ} (h : net S r) (f : Point ≃ᵢ Point) :
    net (f '' S) r := by
  intro x o
  obtain ⟨v,per,small⟩ := h (f.symm x) (f.symm o)
  refine ⟨Motion.rotation f v,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    rw [← Motion.map_sum]
    simpa only [Set.mem_image, f.injective.eq_iff,exists_eq_right] using
      (show f (z+v) ∈ f '' S ↔ f z ∈ f '' S from by
        simp only [Set.mem_image,f.injective.eq_iff,exists_eq_right,per z])
  · rw [← f.dist_eq,Motion.map_sum,f.apply_symm_apply,f.apply_symm_apply] at small
    exact small

variable {S U : Set Point} {r : ℝ} {o : Point}

theorem propagate {P : Point → Prop} (hr : 0 < r) (start : P o)
    (step : ∀ x y : Point, P x → dist y x < r → P y) : ∀ x, P x := by
  let Z := {x | P x}
  have op : IsOpen Z := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,hr,fun y hy => step x y hx hy⟩
  have comp : IsOpen Zᶜ := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,hr,fun y hy h => hx (step y x h (by rw [dist_comm]; exact hy))⟩
  have total := IsClopen.eq_univ (s := Z) ⟨isOpen_compl_iff.mp comp,op⟩ ⟨o,start⟩
  intro x
  change x ∈ Z
  rw [total]
  exact Set.mem_univ _

theorem inherit_period (h : agrees S U o (4*r)) (hu : net U r) {v : Point}
    (hp : period S v) (hv : ‖v‖ ≤ 3*r) : period U v := by
  intro x
  obtain ⟨w,hw,close⟩ := hu x o
  have far : dist (x+w+v) o ≤ 4*r := by
    apply (dist_triangle (x+w+v) (x+w) o).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith only [hv,close]
  have hr := dist_nonneg.trans close
  rw [← hw (x+v),add_right_comm x v w,← h _ far,hp, h _ (by linarith only [close,hr]),hw]

/-- Two periodic models which agree on one sufficiently large ball
coincide everywhere. No crystallographic classification is used. -/
theorem overlap (hr : 0 < r) (hs : net S r) (hu : net U r)
    (h : agrees S U o (4*r)) : S = U := by
  have first : agrees S U o r := fun x hx => h x (by linarith)
  have all : ∀ x, agrees S U x r := by
    refine propagate (P := fun x => agrees S U x r) hr first ?_
    intro x y prev step z hz
    obtain ⟨v,hv,hd⟩ := hs z x
    have small : ‖v‖ ≤ 3*r := by
      have dl := dist_triangle (z+v) x z
      rw [dist_eq_norm,add_sub_cancel_left, dist_comm x z] at dl
      linarith only [dl,hd,dist_triangle z y x,hz,step]
    have matchU := inherit_period h hu hv small
    exact (hv z).symm.trans ((prev _ hd).trans (matchU z))
  ext x
  exact all x x (by rw [dist_self]; exact hr.le)

/-- No common frame is needed as input. Every site may come with its own
model and its own orientation. -/
theorem global (hr : 0 < r) (hs : net S r) (ho : o ∈ S)
    (base : agrees S U o (8*r))
    (around : ∀ x ∈ U, ∃ V, net V r ∧ agrees V U x (8*r)) : S = U := by
  have first : agrees S U o (4*r) := fun x hx => base x (by linarith)
  have all : ∀ x, agrees S U x (4*r) := by
    refine propagate (P := fun x => agrees S U x (4*r)) hr first ?_
    intro x y prev step
    obtain ⟨v,hv,hd⟩ := hs o x
    have hu := (prev _ (show dist (o+v) x ≤ 4*r by linarith only [hd,hr])).mp ((hv o).mpr ho)
    obtain ⟨V,hV,patch⟩ := around _ hu
    have eq : S = V := by
      apply overlap (o := x) hr hs hV
      intro z hz
      refine (prev _ hz).trans (patch _ ?_).symm
      linarith only [dist_triangle z x (o+v), dist_comm x (o+v), hz,hd,hr]
    subst V
    intro z hz
    apply patch
    linarith only [dist_triangle z y (o+v),dist_triangle y x (o+v),
      dist_comm x (o+v),hz,step,hd,hr]
  ext x
  exact all x x (by rw [dist_self]; positivity)

end Propagation

end Crystal
