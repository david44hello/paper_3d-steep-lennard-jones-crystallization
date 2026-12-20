-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.Series
public import Crystal.Proofs.VolumePath
public import Crystal.Proofs.Deductions
public import Crystal.Proofs.CutSelection

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Relaxation
variable {A : Model} {r : ℝ}

def box (A : Model) (r : ℝ) := Set.Icc (1-r/A.s) (1+r/A.s)

theorem bounds (ha : A.allowed) (hr : r < 1) {z : ℝ} (h : z ∈ box A r) :
    3/4 < z ∧ z < 5/4 := by
  have large := ha.2.1
  have small : r / A.s < 1/4 := by
    rw [div_lt_iff₀ (show 0 < A.s by linarith)]
    linarith only [hr,large]
  constructor <;> linarith only [h.1,h.2,small]

theorem layer (ha : A.allowed) (hr : r < 1) {x : ℝ × ℝ}
    (hx : x ∈ box A r ×ˢ box A r) : 1/5 < Model.layer x.1 x.2 := by
  obtain ⟨l,h⟩ := bounds ha hr hx.1
  obtain ⟨l',_⟩ := bounds ha hr hx.2
  unfold Model.layer
  rw [Real.lt_sqrt (by norm_num)]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ x.1) h.le 2,
    pow_le_pow_left₀ (by norm_num) l'.le 2]

theorem continuousF (ha : A.allowed) (hr : r < 1) :
    ContinuousOn A.HF (box A r) := by
  have value := Series.continuous ha (show (0:ℝ) < 3/4 by norm_num)
    (Cubic.sites zero_lt_one) (D := box A r) (f := fun z x => z * ‖x‖)
    (fun _ => continuousOn_id.mul continuousOn_const)
    (fun _ hz y => mul_le_mul_of_nonneg_right (bounds ha hr hz).1.le (norm_nonneg y))
  have eq : Set.EqOn (fun z => siteEnergy A.W (fcc z))
      (Series.value A.W (fcc 1) (fun z x => z * ‖x‖)) (box A r) :=
    fun _ hz => Series.fccValue _ (lt_trans (by norm_num) (bounds ha hr hz).1)
  exact (value.congr eq).add (by fun_prop)

theorem continuousH (ha : A.allowed) (hr : r < 1) :
    ContinuousOn (fun x : ℝ × ℝ => A.HH x.1 x.2) (box A r ×ˢ box A r) := by
  have hpos (x : ℝ × ℝ) (hx : x ∈ box A r ×ˢ box A r) : 0 < x.1 :=
    lt_trans (by norm_num) (bounds ha hr hx.1).1
  have cont (y : Point) : ContinuousOn (fun x => Series.radius x y) (box A r ×ˢ box A r) := by
    have hc : ContinuousOn (fun x : ℝ × ℝ => Model.layer x.1 x.2 / x.1) (box A r ×ˢ box A r) :=
      ContinuousOn.div (by unfold Model.layer; fun_prop) continuous_fst.continuousOn
        fun x hx => (hpos x hx).ne'
    exact continuous_fst.continuousOn.mul (((Radius.stretch_cont y).comp_continuousOn hc).norm)
  have lo (x : ℝ × ℝ) (hx : x ∈ box A r ×ˢ box A r) (y : Point) :
      1/20 * ‖y‖ ≤ Series.radius x y := by
    have hq : 1/10 ≤ Model.layer x.1 x.2 / x.1 := by
      rw [le_div_iff₀ (hpos x hx)]
      linarith only [layer ha hr hx,(bounds ha hr hx.1).2]
    have h := Radius.stretch_lower (by norm_num) (by norm_num) hq y
    unfold Series.radius
    linarith only [h,mul_le_mul_of_nonneg_right (bounds ha hr hx.1).1.le
      (norm_nonneg (Radius.stretch (Model.layer x.1 x.2 / x.1) y)),norm_nonneg y]
  have value := Series.continuous ha (by norm_num : (0:ℝ) < 1/20)
    (Hexagonal.sites zero_lt_one zero_lt_one) cont lo
  have eq : Set.EqOn (fun x : ℝ × ℝ => siteEnergy A.W (hcp x.1 (Model.layer x.1 x.2)))
      (Series.value A.W (hcp 1 1) Series.radius) (box A r ×ˢ box A r) :=
    fun x hx => Series.hcpValue _ (hpos x hx) (lt_trans (by norm_num) (layer ha hr hx))
  unfold Model.HH
  exact (value.congr eq).add (by unfold Model.layer; fun_prop)

theorem mem {z : ℝ} : z ∈ box A r ↔ |z-1| ≤ r/A.s := by
  unfold box
  rw [Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- For every allowed set of parameters, actual relaxed branch parameters
exist. No shell asymptotic or rigidity assumption is used here. -/
theorem exists_relaxed (ha : A.allowed) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ∃ f a z : ℝ, ({A with zF := f, z₁ := a, z₂ := z} : Model).relaxed r := by
  have h : 1 ∈ box A r :=
    mem.mpr (by rw [sub_self,abs_zero]; exact div_nonneg hr.1.le (by linarith only [ha.2.1]))
  have compact : IsCompact (box A r) := isCompact_Icc
  obtain ⟨f,hf,lf⟩ := compact.exists_isMinOn ⟨1,h⟩ (continuousF ha hr.2)
  obtain ⟨x,hx,lx⟩ := (compact.prod compact).exists_isMinOn
    ⟨(1,1),h,h⟩ (continuousH ha hr.2)
  exact ⟨f,x.1,x.2,mem.mp hf,mem.mp hx.1,mem.mp hx.2,
    fun _ hz => lf (mem.mpr hz),
    fun u v hu hv => lx (show (u,v) ∈ box A r ×ˢ box A r from ⟨mem.mpr hu,mem.mpr hv⟩)⟩

/-- The uniform estimate can thus be instantiated before any choices
of relaxed spacings have been made. -/
theorem all_parameters {b : ℝ} (hb : 1 < b) (h : uniformEstimates b) :
    ∃ (C : Charts) (c : ℝ), C.valid ∧ 0 < c ∧
      ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
      ∃ L : Model, L.b = A.b ∧ L.s = A.s ∧ L.u = A.u ∧ L.gaussian = A.gaussian ∧
        L.relaxed C.box ∧ ∀ X : Periodic, ∃ K : Cut, K.valid C X ∧ K.bound C L c := by
  obtain ⟨C,c,hc,hc',all⟩ := Assembly.periodic b hb h
  refine ⟨C,c,hc,hc',?_⟩
  filter_upwards [all] with s h
  intro A h₁ h₂ ha
  obtain ⟨f,a,z,hr⟩ := exists_relaxed ha
    (show C.box ∈ Set.Ioo (0:ℝ) 1 from ⟨hc.2.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.2.1⟩)
  exact ⟨{A with zF := f, z₁ := a, z₂ := z},rfl,rfl,rfl,rfl,hr,h _ h₁ h₂ ha hr⟩

end Relaxation

end Crystal
