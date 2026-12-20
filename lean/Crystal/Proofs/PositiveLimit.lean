-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.PositivePad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Positive

variable {W : Potential} {w : ℝ} {L : ℕ → ℝ}

theorem small (C : ℝ) (hw : 0 < w) (hl : sizes w L) :
    Tendsto (fun n : ℕ => (n : ℝ) * seriesCost C (Real.sqrt (L n)) / 2) atTop (𝓝 0) := by
  have hi := (Padded.grows hw hl).const_div_atTop (C * (∑' j, weight j) / 2)
  have h := hi.div hl.2 hw.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hl.1, eventually_gt_atTop 0] with n hn hn'
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have eq : power 8 (Real.sqrt (L n)) = ((L n)^4)⁻¹ := by
    rw [power,Real.rpow_neg (by positivity), show (8:ℝ) = ↑(8:ℕ) by norm_num,
      Real.rpow_natCast,show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt hn.le]
  rw [Pi.div_apply,seriesCost,eq]
  field_simp

theorem padded (law : Law W) (hw : 0 < w) (hl : sizes w L) (att : attained W w) :
    ∃ X : ℕ → Periodic, ∃ δ : ℕ → ℝ, Tendsto (fun n => (X n).volume) atTop (𝓝 w) ∧
      Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, (X n).energy W ≤ boxMin W L n + δ n := by
  obtain ⟨C,he⟩ := existsEnvelope law
  let g (n : ℕ) := Real.sqrt (L n)
  let δ (n : ℕ) := (n:ℝ) * seriesCost C (g n) / 2
  have grow : Tendsto g atTop atTop := Real.tendsto_sqrt_atTop.comp (Padded.grows hw hl)
  have rel : Tendsto (fun n => g n / L n) atTop (𝓝 0) := by
    simp only [g, Real.sqrt_div_self]
    exact tendsto_inv_atTop_zero.comp grow
  have cell : ∀ᶠ n in atTop, ∃ X : Periodic, X.volume = (L n + g n)^3 / n ∧
      X.energy W ≤ boxMin W L n + δ n := by
    filter_upwards [hl.1,att L hl,eventually_gt_atTop 0,
      grow.eventually (eventually_ge_atTop 1)] with n hn hmin hpos hg
    obtain ⟨e,h⟩ := hmin
    obtain ⟨S,hS,heq⟩ := h.1
    refine ⟨_, Padded.volume hpos hn (zero_lt_one.trans_le hg) hS, ?_⟩
    rw [boxMin,h.csInf_eq,← heq]
    exact finite law he hpos hn hg hS
  obtain ⟨_,X,_⟩ := cell.exists
  let _ : Nonempty Periodic := ⟨X⟩
  obtain ⟨f,hf⟩ := Padded.select _ cell
  exact ⟨f,δ,(Padded.sizesPad hl rel).congr' (hf.mono fun _ h => h.1.symm),
    small C hw hl,hf.mono fun _ h => h.2⟩

/-- Construct both boundary estimates using the unconstrained periodic
comparison, with no additional thermodynamic input. -/
theorem reduce {C : Charts} {A : Model} {t m : ℝ}
    (law : Law W) (hw : 0 < w) (att : attained W w) (a : Repulsive.Input C A)
    (ht : 0 < t) (hm : 0 < m) (rel : Dilate.relates W A.W t m)
    (hz : t * Repulsive.spacing w = A.zF) : RepulsiveInputs W w := by
  apply Repulsive.inputs a hw ht hm rel hz
  refine ⟨att,fun _ hl => padded law hw hl att,upper law hw att ?_⟩
  obtain ⟨p,hp,compare⟩ := Repulsive.support a hw ht hm rel hz
  exact ⟨p,hp,fun X => (compare X).1⟩

end Positive

/-- The inverse-power family requires no separate box hypotheses. -/
theorem powerFromFamily (f : Repulsive.family false) : powerData := by
  obtain ⟨C,c,d,B,p₀,s₀,M,hc,sc,h₀,_,hx⟩ := f
  filter_upwards [eventually_ge_atTop (2*s₀),eventually_ge_atTop (8:ℝ)] with k hlarge hk
  intro w hw
  have hpos : 0 < k := by linarith
  have upper : s₀ ≤ k/2 := by linarith
  obtain ⟨a,e⟩ := hx _ upper
  have hfour := h₀.trans_le upper
  let t := (M (k/2)).zF / Repulsive.spacing w
  have ht : 0 < t := div_pos (by linarith only [Repulsive.spacingBound a hc hfour])
    (Repulsive.spacing_pos hw)
  have hz : t * Repulsive.spacing w = (M (k/2)).zF := div_mul_cancel₀ _ (Repulsive.spacing_pos hw).ne'
  have att : Positive.attained (power k) w :=
    fun _ hl => hl.1.mono fun n hn => FreeBounds.powerBoxLeast hpos n hn
  refine Positive.reduce (Positive.powers hk) hw att (Repulsive.fromAssembly a hc hfour sc e)
    ht (Real.rpow_pos_of_pos ht (-k)) ?_ hz
  intro r hr
  simp only [Model.W,a.type_eq,Bool.false_eq_true,ite_false,a.ratio,a.exponent,a.endpoint,
    zero_mul,sub_zero,power,show (2:ℝ)*(k/2) = k by ring,Real.mul_rpow ht.le hr.le]

end Crystal
