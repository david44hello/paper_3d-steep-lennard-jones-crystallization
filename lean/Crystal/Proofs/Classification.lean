-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Proofs.ProjectionLink
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology
open scoped Classical

namespace Classification

variable {S F : ℕ → Finset Point} {D : Branches}

def unclassified (D : Branches) (S F : Finset Point) (R ε : ℝ) :=
  S.filter fun x => ¬ matchesAt S x (if x ∈ F then D.F D.pStar else D.H D.pStar) R ε

theorem shrink {S : Finset Point} {V : Set Point} {x : Point} {R R' ε ε' : ℝ}
    (hr : R ≤ R') (he : ε' ≤ ε) (h : matchesAt S x V R' ε') :
    matchesAt S x V R ε := by
  obtain ⟨U,hu,hx,A,B,ha,hb,left,right,f,bij,fix,small⟩ := h
  exact ⟨U,hu,hx,A,B,ha,hb,
    fun y hy => left ⟨hy.1,Metric.closedBall_subset_closedBall hr hy.2⟩,
    fun y hy => right ⟨hy.1,Metric.closedBall_subset_closedBall hr hy.2⟩,
    f,bij,fix,fun y hy => (small y hy).trans_le he⟩

def size (k : ℕ) : ℝ := (k : ℝ) + 1
def tol (k : ℕ) : ℝ := (size k)⁻¹

theorem diverges : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
theorem vanishes : Tendsto tol atTop (𝓝 0) := diverges.inv_tendsto_atTop

/-- Choose the most demanding finite test up to n that misses at most
its tolerance fraction. The same classification then works for every
observation radius and every displacement tolerance. -/
theorem chooseLabels (h : localOrder S (winning D D.pStar)) : ∃ F, classified D S F := by
  let wrong (k n : ℕ) := (S n).filter (fun x =>
    ¬∃ V, winning D D.pStar V ∧ matchesAt (S n) x V (size k) (tol k))
  let success (n k : ℕ) := frequency (wrong k n) n ≤ tol k
  have pos (k : ℕ) : 0 < size k := by unfold size; positivity
  have holds (k : ℕ) : ∀ᶠ n in atTop, success n k :=
    (h _ _ (pos k) (inv_pos.mpr (pos k))).eventually_le_const (inv_pos.mpr (pos k))
  let stage := fun n => Nat.findGreatest (success n) n
  have grows : Tendsto stage atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [holds k,eventually_ge_atTop k] with n hn hnk
    exact Nat.le_findGreatest hnk hn
  have ok : ∀ᶠ n in atTop, success n (stage n) :=
    (holds 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  let F := fun n => (S n).filter fun x =>
    matchesAt (S n) x (D.F D.pStar) (size (stage n)) (tol (stage n))
  refine ⟨F,fun n => Finset.filter_subset _ _,fun R ε _ he => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes.comp grows)
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  filter_upwards [ok,(diverges.comp grows).eventually (eventually_ge_atTop R),
    (vanishes.comp grows).eventually_le_const he] with n sn radial eps
  apply le_trans _ sn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hmiss⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  rintro ⟨U,win,localFit⟩
  apply hmiss
  split
  next yes => exact shrink radial eps (Finset.mem_filter.mp yes).2
  next no =>
    rcases win with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact shrink radial eps localFit
    · exact False.elim (no (Finset.mem_filter.mpr ⟨hx,localFit⟩))

/-- Local lower comparison for a physical quantity, such as occupied
volume or energy. A fixed tolerance allows one observation radius and
one uniform lower bound on the contributions of the remaining sites. -/
def shares (D : Branches) (F H : ℝ) (capacity : Finset Point → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R ε B : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ (S : Finset Point) (L : ℝ), 0 < L → (S : Set Point) ⊆ cube L →
    ∃ u : Point → ℝ, (∑ x ∈ S, u x) ≤ capacity S (L+2*R) ∧
      ∀ x ∈ S, -B ≤ u x ∧
        (matchesAt S x (D.F D.pStar) R ε → F - η ≤ u x) ∧
        (matchesAt S x (D.H D.pStar) R ε → H - η ≤ u x)

def fccE (W : Potential) (D : Branches) := bulk W D.pStar - D.pStar * D.vF D.pStar
def hcpE (W : Potential) (D : Branches) := bulk W D.pStar - D.pStar * D.vH D.pStar

def comparisons (W : Potential) (D : Branches) : Prop :=
  shares D (D.vF D.pStar) (D.vH D.pStar) (fun _ L => L^3) ∧
  shares D (fccE W D) (hcpE W D) (fun S _ => finiteEnergy W S)

def mixture (a b t : ℝ) := t*a+(1-t)*b

theorem pointSum {S F : Finset Point} {D : Branches} {a b R ε η B : ℝ}
    (hF : F ⊆ S) (hη : 0 < η) {u : Point → ℝ}
    (term : ∀ x ∈ S, -B ≤ u x ∧
        (matchesAt S x (D.F D.pStar) R ε → a - η ≤ u x) ∧
        (matchesAt S x (D.H D.pStar) R ε → b - η ≤ u x)) :
    F.card * a + ((S.card:ℝ) - F.card) * b ≤
      (∑ x ∈ S, u x) + S.card * η +
      (unclassified D S F R ε).card * (|a| + |b| + |B|) := by
  let cost := |a| + |b| + |B|
  let bad := unclassified D S F R ε
  have atSite (x : Point) (hx : x ∈ S) :
      (if x ∈ F then a else b) ≤ u x + η + (if x ∈ bad then cost else 0) := by
    obtain ⟨lo,hf,hh⟩ := term x hx
    by_cases miss : x ∈ bad
    · rw [ite_eq_left miss]
      unfold cost
      split <;> linarith only [lo,hη,le_abs_self a,le_abs_self b,le_abs_self B,
        abs_nonneg a,abs_nonneg b]
    · have ok : matchesAt S x (if x ∈ F then D.F D.pStar else D.H D.pStar) R ε :=
        not_not.mp fun h => miss (Finset.mem_filter.mpr ⟨hx,h⟩)
      rw [ite_eq_right miss,add_zero]
      split
      next h => rw [ite_eq_left h] at ok; linarith only [hf ok]
      next h => rw [ite_eq_right h] at ok; linarith only [hh ok]
  have total := Finset.sum_le_sum atSite
  have good : S.filter (· ∈ F) = F := by rw [Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hF]
  have rem : ((S.filter (· ∉ F)).card : ℝ) = S.card - (F.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s:=S) (· ∈ F)
    rw [good] at h
    rw [eq_sub_iff_add_eq,← Nat.cast_add,Nat.add_comm,h]
  rw [Finset.sum_ite,good,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
      (show bad ⊆ S from Finset.filter_subset _ _)] at total
  simpa only [Finset.sum_const,nsmul_eq_mul,rem] using total

theorem estimate {L : ℕ → ℝ} {w a b : ℝ} {capacity : Finset Point → ℝ → ℝ}
    {bound : ℕ → ℝ} (sh : shares D a b capacity) (_hw : 0 < w) (hl : sizes w L)
    (hs : samples L S) (hf : classified D S F)
    (gap : ∀ R : ℝ, Tendsto (fun n => capacity (S n) (L n + 2*R) / n - bound n) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, mixture a b (frequency (F n) n) - bound n < η := by
  intro η hη
  obtain ⟨R,ε,B,hR,hε,sh'⟩ := sh _ (half_pos hη)
  have error := (gap R).add ((hf.2 R ε hR hε).mul_const (|a|+|b|+|B|))
  rw [zero_mul,zero_add] at error
  filter_upwards [hl.1,hs,eventually_gt_atTop 0,error.eventually_lt_const (half_pos hη)]
      with n hL hn hp small
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hp
  obtain ⟨u,hu,hterm⟩ := sh' _ _ hL hn.2
  have agg := pointSum (hf.1 n) (half_pos hη) hterm
  rw [hn.1] at agg
  change capacity (S n) (L n + 2*R) / n - bound n +
    frequency (unclassified D (S n) (F n) R ε) n * _ < _ at small
  unfold mixture frequency at *
  field_simp at small ⊢
  linarith only [agg,hu,small]

theorem typical {W : Potential} {L : ℕ → ℝ} {w : ℝ}
    (h : comparisons W D) (hw : 0 < w) (hl : sizes w L) (hs : samples L S)
    (ho : localOrder S (winning D D.pStar)) :
    ∃ F, classified D S F ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, mixV D (frequency (F n) n) ≤ w + err n ∧
        mixE W D (frequency (F n) n) ≤ specific W S n + err n := by
  obtain ⟨F,hf⟩ := chooseLabels ho
  have vol := estimate (bound := fun _ => w) h.1 hw hl hs hf (by
    intro R
    simpa using (Padded.sizesPad hl ((Padded.grows hw hl).const_div_atTop (2*R))).sub_const w)
  have en := estimate (bound := specific W S) h.2 hw hl hs hf (by
    intro R
    simp only [specific,sub_self]
    exact tendsto_const_nhds)
  let err := fun n => max 0 (max (mixV D (frequency (F n) n) - w)
    (mixE W D (frequency (F n) n) - specific W S n))
  refine ⟨F,hf,err,tendsto_order.mpr ⟨?_,?_⟩,Eventually.of_forall fun n => ?_⟩
  · exact fun _ hx => Eventually.of_forall fun _ => hx.trans_le (le_max_left _ _)
  · intro x hx
    filter_upwards [vol _ hx,en _ hx] with n hv he
    exact max_lt hx (max_lt hv he)
  · exact ⟨sub_le_iff_le_add'.mp ((le_max_left _ _).trans (le_max_right _ _)),
      sub_le_iff_le_add'.mp ((le_max_right _ _).trans (le_max_right _ _))⟩

end Classification

end Crystal
