-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Volume.FluxBounds
public import Crystal.Volume.Recenter
import Mathlib

/-!
# Transfers are bounded by the weights near by

The excess of the contacts near a site is a sum over sites, and each term is bounded by the
weight of that site. The transfers are bounded by the excess, and the number of sites within
range is bounded.
-/

@[expose] public section
noncomputable section
namespace Crystal.Volume
open MeasureTheory Hales
open scoped Classical

/-- The number of sites within distance `r` is bounded. -/
theorem sites_card (r : ℝ) : ∃ N : ℕ, ∀ Λ, Packing (double Λ) → ∀ i, ∀ F : Finset Point,
    (∀ x ∈ F, x ∈ Λ ∧ dist x i ≤ r) → F.card ≤ N := by
  obtain ⟨N, hN⟩ := occupancy (2 * r)
  refine ⟨N, fun Λ pack i F hF => ?_⟩
  have inj : Function.Injective fun x : Point => (2 : ℝ) • x - (2 : ℝ) • i := fun x y eq =>
    smul_right_injective Point (two_ne_zero' ℝ) (sub_left_injective eq)
  rw [← Finset.card_image_of_injective _ inj]
  refine hN _ ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [← dist_eq_norm, dist_smul₀, Real.norm_ofNat]
    linarith only [(hF y hy).2]
  · intro x hx y hy near
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    rw [dist_sub_right] at near
    exact congrArg (· - (2 : ℝ) • i)
      (pack _ ⟨x', (hF x' hx').1, rfl⟩ _ ⟨y', (hF y' hy').1, rfl⟩ near)

/-- The excess lengths at one site have a nonnegative sum. -/
theorem spokes_nonneg {Λ : Set Point} (pack : Packing (double Λ)) {z : Point} (hz : z ∈ Λ) :
    0 ≤ ∑ᶠ j ∈ spokes Λ z, (dist j z - 1) :=
  finsum_nonneg fun _ => finsum_nonneg fun hj =>
    sub_nonneg.mpr (packing_half pack hj.1 hz hj.2.1)

/-- The excess near `h` is bounded by the weights in a larger ball around `i`. -/
theorem excess_le_weights {Λ : Set Point} (pack : Packing (double Λ)) {i h : Point} {r ρ c : ℝ}
    (hc : 0 < c)
    (radial : ∀ z ∈ Λ, dist z i ≤ ρ → c * ∑ᶠ j ∈ spokes Λ z, (dist j z - 1) ≤ weight Λ z)
    (reach : dist h i + r ≤ ρ) :
    c * excess Λ h r ≤ ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z := by
  have inner := ball_finite pack h r
  have outer := ball_finite pack i ρ
  have sub : inner.toFinset ⊆ outer.toFinset := by
    intro x hx
    have hx' := inner.mem_toFinset.mp hx
    refine outer.mem_toFinset.mpr ⟨hx'.1, ?_⟩
    linarith only [hx'.2, reach, dist_triangle x h i]
  unfold excess
  rw [finsum_mem_eq_finite_toFinset_sum _ inner, finsum_mem_eq_finite_toFinset_sum _ outer,
    Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun x hx _ => ?_)
  · have hx' := outer.mem_toFinset.mp (sub hx)
    exact radial x hx'.1 hx'.2
  · have hx' := outer.mem_toFinset.mp hx
    exact (mul_nonneg hc.le (spokes_nonneg pack hx'.1)).trans (radial x hx'.1 hx'.2)

/-- A transfer is bounded by the reassigned volumes and the shares at both ends. -/
theorem flux_le {N : ℕ} (count : ∀ Λ, Saturated (double Λ) → ∀ i,
      ∀ F : Finset (Finset Point), ↑F ⊆ simplices Λ i → F.card ≤ N) {Λ : Set Point}
    (sat : Saturated (double Λ)) {i h : Point} {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (lost : h ≠ i → reassigned Λ i h ≤ V) (gained : h ≠ i → reassigned Λ h i ≤ V)
    (here : ∀ S ∈ simplices Λ i, |share Λ S i| ≤ B)
    (there : ∀ S ∈ simplices Λ h, |share Λ S h| ≤ B) : |flux Λ i h| ≤ V + N * B := by
  have hN : 0 ≤ (N : ℝ) * B := by positivity
  unfold flux
  split_ifs with eq
  · rw [abs_zero]
    exact add_nonneg hV hN
  · have sum : |∑ᶠ S ∈ simplices Λ i ∩ simplices Λ h, (share Λ S i - share Λ S h)| ≤
        N * (2 * B) := by
      refine sum_simplices_bound count sat Set.inter_subset_left (by positivity) fun S hS => ?_
      refine (abs_sub _ _).trans ?_
      linarith only [here S hS.1, there S hS.2]
    have lost' := lost (Ne.symm eq)
    have gained' := gained (Ne.symm eq)
    have p₁ : 0 ≤ reassigned Λ i h := measureReal_nonneg
    have p₂ : 0 ≤ reassigned Λ h i := measureReal_nonneg
    rw [abs_le] at sum ⊢
    constructor
    · linarith only [sum.1, lost', p₂, hN]
    · linarith only [sum.2, gained', p₁, hN]

/-- The sum of all transfers at a site is bounded by a bound for one transfer. -/
theorem sum_flux_le {N : ℕ} (count : ∀ Λ, Packing (double Λ) → ∀ i, ∀ F : Finset Point,
      (∀ x ∈ F, x ∈ Λ ∧ dist x i ≤ 3) → F.card ≤ N) {Λ : Set Point}
    (sat : Saturated (double Λ)) {i : Point} {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ h ∈ Λ, dist h i ≤ 3 → |flux Λ i h| ≤ K) : ∑ᶠ h ∈ Λ, |flux Λ i h| ≤ N * K := by
  have fin := ball_finite sat.1 i 3
  have total : ∑ᶠ h ∈ Λ, |flux Λ i h| = ∑ h ∈ fin.toFinset, |flux Λ i h| := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext h
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset, Set.mem_ofPred_eq,
      Function.mem_support, abs_ne_zero]
    refine ⟨fun hh => ⟨⟨hh.1, not_lt.mp fun far => hh.2 ?_⟩, hh.2⟩, fun hh => ⟨hh.1.1, hh.2⟩⟩
    exact flux_range sat (by rwa [dist_comm])
  rw [total]
  have := Finset.sum_le_card_nsmul fin.toFinset (fun h => |flux Λ i h|) K fun h hh =>
    bound h (fin.mem_toFinset.mp hh).1 (fin.mem_toFinset.mp hh).2
  rw [nsmul_eq_mul] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hK)
  exact_mod_cast count Λ sat.1 i fin.toFinset fun x hx => fin.mem_toFinset.mp hx

/-- The bound (5.4) follows from (5.3) and the bounds for shares and reassigned volumes. The
weights are those of a ball of radius `ρ`, inside any chart of radius at least `R` and tolerance
at most `ε`. In this ball they are nonnegative by (5.3). -/
theorem flux_bound_of
    (radial : ∃ r ε c : ℝ, 0 < r ∧ 0 < ε ∧ 0 < c ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
      accurate Λ i r ε → c * ∑ᶠ j ∈ spokes Λ i, (dist j i - 1) ≤ weight Λ i)
    (shares : ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
      accurate Λ i r ε → ∀ S ∈ simplices Λ i, |share Λ S i| ≤ C * excess Λ i r)
    (parts : ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
      accurate Λ i r ε → ∀ h ∈ Λ, h ≠ i → reassigned Λ i h ≤ C * excess Λ i r) :
    ∃ ρ R ε C : ℝ, 0 < ρ ∧ ρ ≤ R ∧ 0 < ε ∧ 0 ≤ C ∧ ∀ r η : ℝ, R ≤ r → η ≤ ε →
      ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r η →
        (∀ z ∈ Λ, dist z i ≤ ρ → 0 ≤ weight Λ z) ∧
          ∑ᶠ h ∈ Λ, |flux Λ i h| ≤ C * ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z := by
  obtain ⟨r₁, ε₁, c, hr₁, hε₁, hc, radial⟩ := radial
  obtain ⟨r₂, ε₂, C₂, hr₂, hε₂, shares⟩ := shares
  obtain ⟨r₃, ε₃, C₃, hr₃, hε₃, parts⟩ := parts
  obtain ⟨N, count⟩ := simplices_card
  obtain ⟨n, sites⟩ := sites_card 3
  let ρ : ℝ := r₂ + r₃ + 3
  let ε : ℝ := min (1 / 2) (min (ε₁ / 2) (min (ε₂ / 2) (ε₃ / 2)))
  have half : ε ≤ 1 / 2 := min_le_left _ _
  have tol₁ : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have tol₂ : ε ≤ ε₂ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have tol₃ : ε ≤ ε₃ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ : ρ = r₂ + r₃ + 3 := rfl
  refine ⟨ρ, ρ + r₁ + 2, ε, n * ((|C₃| + N * |C₂|) / c), by positivity, by linarith only [hr₁],
    by positivity, by positivity, fun R η hR hη Λ sat i hi acc => ?_⟩
  have move {z : Point} {q r θ : ℝ} (hz : z ∈ Λ) (near : dist z i ≤ q) (hr : 0 < r)
      (reach : q + r ≤ ρ + r₁) (tol : ε ≤ θ / 2) : accurate Λ z r θ :=
    recenter acc hz near (by linarith only [hr]) (by linarith only [reach, hR])
      (by linarith only [half, hη]) (by linarith only [tol, hη])
  have radial' : ∀ z ∈ Λ, dist z i ≤ ρ →
      c * ∑ᶠ j ∈ spokes Λ z, (dist j z - 1) ≤ weight Λ z := fun z hz near =>
    radial Λ sat z hz (move hz near hr₁ le_rfl tol₁)
  refine ⟨fun z hz near => (mul_nonneg hc.le (spokes_nonneg sat.1 hz)).trans (radial' z hz near), ?_⟩
  set M : ℝ := ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z with hM
  have total {h : Point} {r : ℝ} (near : dist h i ≤ 3) (reach : 3 + r ≤ ρ) :
      excess Λ h r ≤ M / c := by
    rw [le_div_iff₀' hc]
    exact excess_le_weights sat.1 hc radial' (by linarith only [near, reach])
  have scale (C : ℝ) {h : Point} {r : ℝ} (near : dist h i ≤ 3) (reach : 3 + r ≤ ρ) :
      C * excess Λ h r ≤ |C| * (M / c) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (excess_nonneg sat.1 h r)).trans
      (mul_le_mul_of_nonneg_left (total near reach) (abs_nonneg C))
  have center : dist i i ≤ 3 := by
    rw [dist_self]
    norm_num
  have positive : 0 ≤ M / c :=
    (excess_nonneg sat.1 i r₂).trans (total center (by linarith only [hρ, hr₃]))
  have reach₂ : 3 + r₂ ≤ ρ := by linarith only [hρ, hr₃]
  have reach₃ : 3 + r₃ ≤ ρ := by linarith only [hρ, hr₂]
  have share {h : Point} (hh : h ∈ Λ) (near : dist h i ≤ 3) :
      ∀ S ∈ simplices Λ h, |share Λ S h| ≤ |C₂| * (M / c) := fun S hS =>
    (shares Λ sat h hh (move hh near hr₂ (by linarith only [reach₂, hr₁]) tol₂) S hS).trans
      (scale C₂ near reach₂)
  have part {h k : Point} (hh : h ∈ Λ) (hk : k ∈ Λ) (near : dist h i ≤ 3) (ne : k ≠ h) :
      reassigned Λ h k ≤ |C₃| * (M / c) :=
    (parts Λ sat h hh (move hh near hr₃ (by linarith only [reach₃, hr₁]) tol₃) k hk ne).trans
      (scale C₃ near reach₃)
  have one : ∀ h ∈ Λ, dist h i ≤ 3 → |flux Λ i h| ≤ |C₃| * (M / c) + N * (|C₂| * (M / c)) :=
    fun h hh near => flux_le count sat (by positivity) (by positivity)
      (fun ne => part hi hh center ne) (fun ne => part hh hi near ne.symm)
      (share hi center) (share hh near)
  refine (sum_flux_le sites sat (by positivity) one).trans_eq ?_
  ring

end Crystal.Volume
