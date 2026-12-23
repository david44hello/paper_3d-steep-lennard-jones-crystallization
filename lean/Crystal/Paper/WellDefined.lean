-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paper.Statements

/-!
# The energies are genuine

Lean gives the value zero to a sum that does not converge. The statements below show that every
infinite sum in the main theorems converges. The minima over clusters are attained by the theorems
themselves.
-/

@[expose] public section
noncomputable section
namespace Crystal

/-- The site sums of an inverse power with exponent larger than three converge. -/
theorem power_sum_converges (X : Periodic) (x : Point) {k : ℝ} (hk : 3 < k) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => power k (dist x y.val) := by
  let f : {y // y ∈ X.sites ∧ y ≠ x} → X.sites := fun y => ⟨y.val, y.property.1⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (fun z : X.sites => z.val) he)
  exact ((Padded.powers X x k hk).comp_injective hi).congr fun _ => rfl

/-- The site sums of the Lennard-Jones potential converge for all exponents `s > 3`. -/
theorem lj_sum_converges (X : Periodic) (x : Point) {b s : ℝ} (hb : 1 < b) (hs : 3 < s) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => lj b s (dist x y.val) :=
  Padded.summable X x hb hs

/-- The site sums of the Gaussian converge. -/
theorem gauss_sum_converges (X : Periodic) (x : Point) {α : ℝ} (hα : 0 < α) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => gauss α (dist x y.val) := by
  obtain ⟨k, C, hk, -, bound⟩ := (Positive.gaussian hα).decay
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun y => ?_)
    ((power_sum_converges X x (by linarith : 3 < k)).mul_left C)
  exact bound _ (dist_pos.mpr y.property.2.symm)

/-- The site sums of every admissible normalized model converge. -/
theorem model_sum_converges (X : Periodic) (x : Point) {A : Model} (hA : A.allowed) :
    Summable fun y : {y // y ∈ X.sites ∧ y ≠ x} => A.W (dist x y.val) := by
  have hs : 3 < A.s := lt_trans (by norm_num) hA.2.1
  cases h : A.gaussian
  · have hb : 3 < A.b * A.s := hs.trans (lt_mul_of_one_lt_left (by linarith) hA.1)
    refine ((power_sum_converges X x hb).sub
      ((power_sum_converges X x hs).mul_left A.u)).congr fun y => ?_
    simp [Model.W, h, power]
  · refine ((gauss_sum_converges X x (by linarith : 0 < A.s)).mul_left (Real.exp A.s)).congr
      fun y => ?_
    simp only [Model.W, h, ite_true, gauss, ← Real.exp_add]
    congr 1
    ring

end Crystal
