-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Motion

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Hexagonal

def matrix (a d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, a/2, 0;
     0, a*Real.sqrt 3/2, 0;
     0, 0, 2*d]

def offset : Point := WithLp.toLp 2 ![1/3,1/3,1/2]

theorem determinant (a d : ℝ) :
    LinearMap.det (Matrix.toEuclideanLin (matrix a d)) = Real.sqrt 3 * a^2 * d := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_fin_three]
  simp [matrix]
  ring

variable {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
include ha hd

def frame : Point ≃ₗ[ℝ] Point :=
  LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin (matrix a d))
    (by rw [determinant]; positivity)

theorem distinct : 0 ≠ frame ha hd offset := by
  rw [← map_zero (frame ha hd), ne_eq,(frame ha hd).injective.eq_iff]
  intro eq
  have : (0:ℝ) = 1/3 := congrArg (fun x : Point => x 0) eq
  norm_num at this

def cell : Periodic where
  origin := 0
  frame := frame ha hd
  reps := {0,frame ha hd offset}
  inhabitedCell := Finset.insert_nonempty _ _
  inCell := by
    intro x hx i
    rw [sub_zero]
    rcases Finset.mem_insert.mp hx with rfl | h
    · rw [map_zero]
      exact ⟨le_rfl,zero_lt_one⟩
    · rw [Finset.mem_singleton.mp h,LinearEquiv.symm_apply_apply]
      change ![(1:ℝ)/3,1/3,1/2] i ∈ _
      fin_cases i <;> norm_num [Set.mem_Ico]

theorem population : (cell ha hd).n = 2 := by
  change ({0,frame ha hd offset} : Finset Point).card = 2
  simp [distinct ha hd]

theorem volume : (cell ha hd).volume = Real.sqrt 3 / 2 * a^2 * d := by
  rw [Periodic.volume,population]
  change |LinearMap.det (Matrix.toEuclideanLin (matrix a d))| / _ = _
  rw [determinant,abs_of_pos (by positivity)]
  norm_num
  ring

def layerPoint (i j k : ℤ) (t : ℝ) : Point :=
  WithLp.toLp 2 ![a * ((i : ℝ) + (j : ℝ)/2 + t/2),
    a * (Real.sqrt 3 / 2) * ((j : ℝ) + t/3),d * (2 * (k : ℝ) + t)]

theorem value (j : Fin 3 → ℤ) (t : ℝ) :
    t • frame ha hd offset + (cell ha hd).shift j =
      layerPoint (a := a) (d := d) (j 0) (j 1) (j 2) t := by
  ext i
  change t * (matrix a d).mulVec ![(1:ℝ)/3,1/3,1/2] i +
    (matrix a d).mulVec (fun k => (j k : ℝ)) i = _
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,matrix,layerPoint] <;> ring

theorem sites : (cell ha hd).sites = hcp a d := by
  ext x
  constructor
  · rintro ⟨y,hy,j,rfl⟩
    obtain ⟨t,ht,rfl⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ y = t • frame ha hd offset := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨0,Or.inl rfl,(zero_smul _ _).symm⟩
      · exact ⟨1,Or.inr rfl,(Finset.mem_singleton.mp h).trans (one_smul _ _).symm⟩
    rw [value ha hd]
    exact ⟨j 0,j 1,j 2,t,ht,rfl,rfl,rfl⟩
  · rintro ⟨i,j,k,t,ht,h₁,h₂,h₃⟩
    refine ⟨t • frame ha hd offset,?_,![i,j,k],?_⟩
    · change _ ∈ ({0,frame ha hd offset} : Finset Point)
      rcases ht with rfl | rfl <;> simp
    · rw [value ha hd]
      ext u
      fin_cases u
      · exact h₁
      · exact h₂
      · exact h₃

/-- Inversion through the midpoint exchanges the two representatives. -/
theorem swap {x : Point} (hx : x ∈ (cell ha hd).sites) :
    frame ha hd offset - x ∈ (cell ha hd).sites := by
  obtain ⟨y,hy,j,rfl⟩ := hx
  have hy' : frame ha hd offset - y ∈ (cell ha hd).reps := by
    change _ ∈ ({0,frame ha hd offset} : Finset Point)
    rcases Finset.mem_insert.mp hy with rfl | h
    · simp
    · simp [Finset.mem_singleton.mp h]
  have neg : (cell ha hd).shift (-j) = -(cell ha hd).shift j := by
    unfold Periodic.shift
    rw [← map_neg]
    congr 1
    ext i
    simp
  exact ⟨_,hy',-j,by rw [neg,sub_add_eq_sub_sub,sub_eq_add_neg
    (frame ha hd offset - y)]⟩

theorem energy (W : Potential) :
    (cell ha hd).energy W = siteEnergy W (hcp a d) := by
  let z := frame ha hd offset
  let f : Point ≃ Point := Equiv.subLeft z
  have image : f '' (cell ha hd).sites = (cell ha hd).sites := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact swap ha hd hy
    · intro hx
      exact ⟨_,swap ha hd hx,sub_sub_cancel _ _⟩
  have h : pointedEnergy W (cell ha hd).sites (f 0) = 1 * pointedEnergy W (cell ha hd).sites 0 :=
    changePointed f image fun y _ => by
      change W (dist (z-0) (z-y)) = _
      rw [dist_sub_left,one_mul]
  have hf : f 0 = frame ha hd offset := sub_zero _
  rw [hf,one_mul] at h
  unfold Periodic.energy Periodic.total
  rw [population,← sites ha hd]
  change (∑ x ∈ ({0,frame ha hd offset} : Finset Point), pointedEnergy W (cell ha hd).sites x)
    / ((2:ℕ):ℝ) = _
  rw [Finset.sum_pair (distinct ha hd),h,siteEnergy]
  norm_num

end Hexagonal

end Crystal
