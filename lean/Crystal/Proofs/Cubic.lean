-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Dilation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Cubic

/-- Parity coordinates: the last Cartesian index is the sum of the first
two plus an arbitrary even integer. -/
def matrix (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![z / Real.sqrt 2, 0, 0;
     0, z / Real.sqrt 2, 0;
     z / Real.sqrt 2, z / Real.sqrt 2, 2*z / Real.sqrt 2]

theorem determinant (z : ℝ) :
    LinearMap.det (Matrix.toEuclideanLin (matrix z)) = z^3 / Real.sqrt 2 := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_fin_three]
  simp [matrix]
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring_nf
  rw [h]

def frame {z : ℝ} (hz : 0 < z) : Point ≃ₗ[ℝ] Point :=
  LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin (matrix z))
    (by rw [determinant]; positivity)

def lattice {z : ℝ} (hz : 0 < z) : Periodic where
  origin := 0
  frame := frame hz
  reps := {0}
  inhabitedCell := Finset.singleton_nonempty _
  inCell := by
    intro x hx i
    rw [Finset.mem_singleton.mp hx,sub_zero,map_zero]
    exact ⟨le_rfl,zero_lt_one⟩

theorem volume {z : ℝ} (hz : 0 < z) : (lattice hz).volume = z^3 / Real.sqrt 2 := by
  change |LinearMap.det (Matrix.toEuclideanLin (matrix z))| / (({0} : Finset Point).card : ℝ) = _
  rw [determinant,abs_of_pos (by positivity),Finset.card_singleton,Nat.cast_one,div_one]

theorem shift {z : ℝ} (hz : 0 < z) (j : Fin 3 → ℤ) (i : Fin 3) :
    (lattice hz).shift j i =
      z * ((![j 0, j 1, j 0 + j 1 + 2*j 2] i : ℤ) : ℝ) / Real.sqrt 2 := by
  change (matrix z).mulVec (fun k => (j k : ℝ)) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrix] <;> ring

theorem sites {z : ℝ} (hz : 0 < z) : (lattice hz).sites = fcc z := by
  ext x
  constructor
  · rintro ⟨y,hy,j,rfl⟩
    have eq : y = 0 := Finset.mem_singleton.mp hy
    rw [eq, zero_add]
    refine ⟨![j 0, j 1, j 0 + j 1 + 2*j 2], ?_,shift hz j⟩
    exact ⟨j 0+j 1+j 2, by simp; ring⟩
  · rintro ⟨j,⟨k,hk⟩,hj⟩
    refine ⟨0,Finset.mem_singleton_self _,![j 0, j 1, k - j 0 - j 1],?_⟩
    rw [zero_add]
    ext i
    rw [hj,shift]
    have he : j 2 = j 0 + j 1 + 2*(k-j 0-j 1) := by omega
    fin_cases i <;> simp [he]

theorem closed {x y : Point} {z : ℝ} (hx : x ∈ fcc z) (hy : y ∈ fcc z) :
    x - y ∈ fcc z := by
  obtain ⟨i,hi,xi⟩ := hx
  obtain ⟨j,hj,yj⟩ := hy
  refine ⟨i-j,?_,fun k => ?_⟩
  · simp only [Pi.sub_apply]
    convert hi.sub hj using 1
    ring
  · change x k - y k = _
    rw [xi,yj,Pi.sub_apply,Int.cast_sub]
    ring

theorem origin (z : ℝ) : (0 : Point) ∈ fcc z :=
  ⟨0,by simp,fun i => by simp⟩

theorem translate {z : ℝ} {x : Point} (hx : x ∈ fcc z) :
    (fun y => y - x) '' fcc z = fcc z := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact closed hu hx
  · intro hy
    refine ⟨y+x, ?_,add_sub_cancel_right _ _⟩
    simpa using closed hy (closed (origin z) hx)

theorem atSite (W : Potential) {z : ℝ} {x : Point} (hx : x ∈ fcc z) :
    pointedEnergy W (fcc z) x = siteEnergy W (fcc z) := by
  let f : Point ≃ Point := Equiv.subRight x
  have he : f '' fcc z = fcc z := translate hx
  have h : pointedEnergy W (fcc z) (f x) = 1 * pointedEnergy W (fcc z) x :=
    changePointed f he fun y _ => by
      change W (dist (x-x) (y-x)) = _
      rw [dist_sub_right,one_mul]
  have h0 : f x = 0 := sub_self _
  rw [h0,one_mul] at h
  exact h.symm

theorem invariant (W : Potential) {z : ℝ} {X : Periodic}
    (h : congruent X.sites (fcc z)) : X.energy W = siteEnergy W (fcc z) := by
  obtain ⟨f,hf⟩ := h
  have cost (x : Point) (hx : x ∈ X.reps) : pointedEnergy W X.sites x = siteEnergy W (fcc z) := by
    have site : x ∈ X.sites := by
      refine ⟨x,hx,0,?_⟩
      simp [Periodic.shift]
      rfl
    have image : f x ∈ fcc z := hf ▸ Set.mem_image_of_mem f site
    have eq : pointedEnergy W (fcc z) (f x) = 1 * pointedEnergy W X.sites x :=
      changePointed f.toEquiv hf fun y _ => by
        change W (dist (f x) (f y)) = _
        rw [f.dist_eq,one_mul]
    rw [atSite W image,one_mul] at eq
    exact eq.symm
  unfold Periodic.energy Periodic.total
  rw [Finset.sum_congr rfl cost,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ X.n_pos.ne'

end Cubic

end Crystal
