-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.EnergyTransport
public import Crystal.Patch.EnergyEdge
public import Crystal.Regular.Counts

/-! Linear terms in the contact lengths cancel at contacts whose cells are regular. The remaining
contacts lie at the boundary of the regular part. -/

@[expose] public section
noncomputable section
open Real Set Metric
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

variable {Z G : Set E3} {Λ : AddSubgroup E3} {D : Finset E3}

/-- The indicator function of the regular part. -/
def ind (G : Set E3) (x : E3) : ℝ := if x ∈ G then 1 else 0
/-- The number of regular vertices of a cell. -/
def gnum (G : Set E3) (S : Finset E3) : ℝ := ∑ x ∈ S, ind G x
/-- The indicator function of the cells with an exceptional vertex. -/
def mix (G : Set E3) (S : Finset E3) : ℝ := if ∀ y ∈ S, y ∈ G then 0 else 1

theorem ind_nonneg (G : Set E3) (x : E3) : 0 ≤ ind G x := by unfold ind; split_ifs <;> norm_num
theorem ind_le (G : Set E3) (x : E3) : ind G x ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem mix_nonneg (G : Set E3) (S : Finset E3) : 0 ≤ mix G S := by
  unfold mix; split_ifs <;> norm_num
theorem mix_le (G : Set E3) (S : Finset E3) : mix G S ≤ 1 := by unfold mix; split_ifs <;> norm_num

theorem gnum_nonneg (G : Set E3) (S : Finset E3) : 0 ≤ gnum G S :=
  Finset.sum_nonneg fun x _ => ind_nonneg G x

theorem gnum_le {S : Finset E3} (h : Cell Z S) : gnum G S ≤ 6 := by
  have h1 : gnum G S ≤ S.card := by
    unfold gnum
    refine (Finset.sum_le_card_nsmul S _ 1 fun x _ => ind_le G x).trans ?_
    simp
  have h2 : (S.card : ℝ) ≤ 6 := by exact_mod_cast h.card_le
  linarith

theorem gnum_full {S : Finset E3} (h : ∀ y ∈ S, y ∈ G) : gnum G S = S.card := by
  unfold gnum ind
  rw [Finset.sum_congr rfl fun x hx => ite_eq_left (h x hx)]
  simp

theorem gnum_ne {S : Finset E3} (h : gnum G S ≠ 0) : ∃ w ∈ S, w ∈ G := by
  obtain ⟨w, hw, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, hw, by by_contra h2; exact h1 (by simp [ind, h2])⟩

theorem mix_ne {S : Finset E3} (h : mix G S ≠ 0) : ∃ w ∈ S, w ∉ G := by
  unfold mix at h
  by_contra h1
  push Not at h1
  exact h (ite_eq_left h1)

theorem ind_sh (hG : Inv Λ G) {l : E3} (hl : l ∈ Λ) (x : E3) : ind G (l + x) = ind G x := by
  unfold ind; simp only [hG.mem l hl]

theorem mix_sh (hG : Inv Λ G) {l : E3} (hl : l ∈ Λ) (S : Finset E3) : mix G (sh l S) = mix G S := by
  unfold mix; simp only [forall_sh, hG.mem l hl]

theorem sum_ind (D : Finset E3) (G : Set E3) (f : E3 → ℝ) :
    ∑ x ∈ D with x ∈ G, f x = ∑ x ∈ D, ind G x * f x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ind; split_ifs <;> simp

/-! ### Balanced terms -/

/-- Terms that add up to zero over the vertices of a cell contribute only through the cells with an
exceptional vertex. -/
theorem balanced (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D) (hG : Inv Λ G)
    {δ : Finset E3 → E3 → ℝ} {e : Finset E3 → ℝ}
    (hδ : ∀ l ∈ Λ, ∀ S x, δ (sh l S) (l + x) = δ S x)
    (h0 : ∀ S, Cell Z S → ∑ x ∈ S, δ S x = 0)
    (h1 : ∀ S, Cell Z S → ∀ x ∈ S, x ∈ G → |δ S x| ≤ e S) :
    |∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, δ S x|
      ≤ ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, mix G S * e S := by
  have h2 := cell_transport (D := D) hZ hR (u := fun S x _ => (1 - mix G S) * δ S x / S.card)
    (fun l hl S x _ => by simp only [mix_sh hG hl, hδ l hl, card_sh])
  have h3 : ∀ x ∈ D, ∑ S ∈ cellsAt Z x, ∑ y ∈ S, (1 - mix G S) * δ S x / S.card
      = ∑ S ∈ cellsAt Z x, (1 - mix G S) * δ S x := fun x _ =>
    Finset.sum_congr rfl fun S hS => by
      have h4 : (S.card : ℝ) ≠ 0 := by
        rcases ((mem_cellsAt hZ).1 hS).1.card with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
  have h4 : ∀ y ∈ D, ∑ S ∈ cellsAt Z y, ∑ x ∈ S, (1 - mix G S) * δ S x / S.card = 0 := fun y _ =>
    Finset.sum_eq_zero fun S hS => by
      rw [← Finset.sum_div, ← Finset.mul_sum, h0 S ((mem_cellsAt hZ).1 hS).1]
      simp
  rw [Finset.sum_congr rfl h3, Finset.sum_congr rfl h4, Finset.sum_const_zero] at h2
  have h5 : ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, δ S x
      = ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, mix G S * δ S x := by
    have h6 : ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, (1 - mix G S) * δ S x
        = ∑ x ∈ D, ∑ S ∈ cellsAt Z x, (1 - mix G S) * δ S x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · refine (Finset.sum_eq_zero fun S hS => ?_).symm
        have h7 : mix G S = 1 := ite_eq_right fun h => hx (h x ((mem_cellsAt hZ).1 hS).2)
        rw [h7]; simp
    rw [h2] at h6
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h6]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h5]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [mem_cellsAt hZ] at hS
  rw [abs_mul, abs_of_nonneg (mix_nonneg G S)]
  exact mul_le_mul_of_nonneg_left (h1 S hS.1 x hS.2 (Finset.mem_filter.1 hx).2) (mix_nonneg G S)

/-! ### Sums over the edges of the cells -/

/-- A sum over the edges of the cells at the regular sites, collected at the contacts. -/
theorem edge_sum (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Reps Λ Z D) (hG : Inv Λ G)
    {τ : Finset E3 → ℝ} (hτ : ∀ l ∈ Λ, ∀ S, τ (sh l S) = τ S) (f : ℝ → ℝ) :
    ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, τ S * eSum Z f S
      = ∑ p ∈ D, ∑ q ∈ contactsAt Z p,
        f (dist p q) * (1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S) := by
  have hI := Inv.of hR.inv
  have h1 := cell_transport (D := D) hZ hR (u := fun S x p => ind G x * (τ S *
      (1/2*∑ q ∈ S, if Ct Z p q then f (dist p q) else 0)))
    (fun l hl S x p => by simp only [ind_sh hG hl, hτ l hl, sum_sh, hI.ct hl, dist_add_left])
  have h2 : ∀ x ∈ D, ind G x * ∑ S ∈ cellsAt Z x, τ S * eSum Z f S
      = ∑ S ∈ cellsAt Z x, ∑ p ∈ S, ind G x * (τ S *
      (1/2*∑ q ∈ S, if Ct Z p q then f (dist p q) else 0)) := fun x _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold eSum; ring
  have h3 : ∀ p ∈ D, ∑ S ∈ cellsAt Z p, ∑ x ∈ S, ind G x * (τ S *
      (1/2*∑ q ∈ S, if Ct Z p q then f (dist p q) else 0))
      = ∑ q ∈ contactsAt Z p,
        f (dist p q) * (1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S) := fun p _ => by
    have h4 : ∀ S : Finset E3, (∑ q ∈ S, if Ct Z p q then f (dist p q) else 0)
        = ∑ q ∈ contactsAt Z p, if q ∈ S then f (dist p q) else 0 := fun S => by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q
      rw [Finset.mem_filter, Finset.mem_filter, mem_contactsAt hZ, and_comm]
    calc _ = ∑ S ∈ cellsAt Z p, ∑ q ∈ contactsAt Z p,
          (if q ∈ S then f (dist p q) * (1/2*(τ S * gnum G S)) else 0) :=
          Finset.sum_congr rfl fun S _ => by
            rw [← Finset.sum_mul, h4]
            change gnum G S * _ = _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  rw [sum_ind, Finset.sum_congr rfl h2, h1, Finset.sum_congr rfl h3]

/-- A contact close to a regular and to an exceptional site. -/
def AtB (Z G : Set E3) (x y : E3) : Prop :=
  (∃ w ∈ G, min (dist x w) (dist y w) ≤ 4) ∧ ∃ w ∈ Z \ G, min (dist x w) (dist y w) ≤ 4

theorem bdry_eq (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (G : Set E3) (D : Finset E3) :
    Bdry Z G 4 D = 1/2*∑ x ∈ D, ∑ y ∈ contactsAt Z x, if AtB Z G x y then |dist x y - 1| else 0 := by
  unfold Bdry
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter]
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  congr 1; ext y
  rw [Finset.mem_coe, Finset.mem_filter, mem_contactsAt hZ]
  rfl

theorem bdry_nonneg (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (G : Set E3) (D : Finset E3) :
    0 ≤ Bdry Z G 4 D := by
  rw [bdry_eq hZ]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- A sum over the contacts whose coefficients are bounded, and vanish away from the boundary. -/
theorem bdry_bound (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {c : E3 → E3 → ℝ} {f : ℝ → ℝ}
    {M : ℝ} (hc : ∀ p q, Ct Z p q → |c p q| ≤ M) (h0 : ∀ p q, Ct Z p q → c p q ≠ 0 → AtB Z G p q)
    (hf : ∀ t, |f t| ≤ |t - 1|) (D : Finset E3) :
    |∑ p ∈ D, ∑ q ∈ contactsAt Z p, f (dist p q) * c p q| ≤ 2*M*Bdry Z G 4 D := by
  have h1 : 2*M*Bdry Z G 4 D = ∑ x ∈ D, ∑ y ∈ contactsAt Z x,
      M * if AtB Z G x y then |dist x y - 1| else 0 := by
    rw [bdry_eq hZ]
    simp only [← Finset.mul_sum]
    ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [mem_contactsAt hZ] at hq
  rw [abs_mul]
  by_cases h2 : c p q = 0
  · rw [h2, abs_zero, mul_zero]
    have h3 := (abs_nonneg _).trans (hc p q hq)
    refine mul_nonneg h3 ?_
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  · rw [ite_eq_left (h0 p q hq h2), mul_comm]
    exact mul_le_mul (hc p q hq) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hc p q hq))

/-- A cell with a regular vertex brings its edges close to the regular part. -/
theorem near_of_cell {A : Set E3} {S : Finset E3} (hS : Cell Z S) {p q w : E3} (hp : p ∈ S)
    (hw : w ∈ S) (hA : w ∈ A) : ∃ w ∈ A, min (dist p w) (dist q w) ≤ 4 :=
  ⟨w, hA, (min_le_left _ _).trans ((hS.dist_le hp hw).trans (by norm_num))⟩

/-- The coefficient of a contact collected from its cells is bounded. -/
theorem coef_bound {K : ℕ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y)
    (hK : ∀ x, (cellsAt Z x).card ≤ K) {τ : Finset E3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hτ : ∀ S, |τ S| ≤ M) (p q : E3) :
    |1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S| ≤ 3*K*M := by
  have h1 : |∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S| ≤ K*(M*6) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (M*6) fun S hS => ?_).trans ?_
    · rw [Finset.mem_filter, mem_cellsAt hZ] at hS
      rw [abs_mul, abs_of_nonneg (gnum_nonneg G S)]
      exact mul_le_mul (hτ S) (gnum_le hS.1.1) (gnum_nonneg G S) hM
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans (hK p)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

/-- The length errors in the cells with regular and exceptional vertices are boundary terms. -/
theorem mixed_edges : ∃ K > (0:ℝ), ∀ (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3),
    (Z.Pairwise fun x y => 0.99 ≤ dist x y) → Reps Λ Z D → Inv Λ G →
    ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, mix G S * eSum Z (fun l => |l - 1|) S
      ≤ K*Bdry Z G 4 D := by
  obtain ⟨K, hK⟩ := cells_count
  refine ⟨6*K+1, by positivity, fun Λ Z G D hZ hR hG => ?_⟩
  rw [edge_sum hZ hR hG (fun l hl S => mix_sh hG hl S)]
  have hb : ∀ p q, |1/2*∑ S ∈ cellsAt Z p with q ∈ S, mix G S * gnum G S| ≤ 3*K*1 :=
    coef_bound hZ (hK Z hZ) zero_le_one
      (fun S => by rw [abs_of_nonneg (mix_nonneg G S)]; exact mix_le G S)
  refine (le_abs_self _).trans ((bdry_bound (G := G) (f := fun l => |l - 1|)
    (c := fun p q => 1/2*∑ S ∈ cellsAt Z p with q ∈ S, mix G S * gnum G S) (M := 3*K*1) hZ
    (fun p q _ => hb p q) (fun p q hpq h => ?_) (fun t => by rw [abs_abs]) D).trans ?_)
  · obtain ⟨S, hS, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [Finset.mem_filter, mem_cellsAt hZ] at hS
    obtain ⟨w, hw, hwG⟩ := gnum_ne (right_ne_zero_of_mul h1)
    obtain ⟨v, hv, hvG⟩ := mix_ne (left_ne_zero_of_mul h1)
    exact ⟨near_of_cell hS.1.1 hS.1.2 hw hwG,
      near_of_cell hS.1.1 hS.1.2 hv ⟨hS.1.1.sub hv, hvG⟩⟩
  · have := bdry_nonneg hZ G D
    nlinarith

/-- The cells at a contact of a regular site: two tetrahedra and two octahedra. -/
theorem edge_cells_sum (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) {x y : E3} {r ε : ℝ}
    {a : ℤ → ℤ} {φ : Ix → E3} (h : Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50)
    (hy : Ct Z x y) (k4 k6 : ℝ) :
    ∑ S ∈ cellsAt Z x with y ∈ S, (if S.card = 4 then k4 else k6) = 2*k4 + 2*k6 := by
  obtain ⟨h1, h2⟩ := chart_edge_cells h hr hε hy
  have e1 : (((cellsAt Z x).filter (y ∈ ·)).filter (fun S => S.card = 4)).card = 2 := by
    rw [← h1, ← Set.ncard_coe_finset]
    congr 1; ext S
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_cellsAt hZ]
    constructor
    · rintro ⟨⟨⟨h3 | h3, h4⟩, h5⟩, h6⟩
      · exact ⟨⟨h3, h4⟩, h5⟩
      · rw [h3.1] at h6; norm_num at h6
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨Or.inl h3, h4⟩, h5⟩, h3.1⟩
  have e2 : (((cellsAt Z x).filter (y ∈ ·)).filter (fun S => ¬ S.card = 4)).card = 2 := by
    rw [← h2, ← Set.ncard_coe_finset]
    congr 1; ext S
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_cellsAt hZ]
    constructor
    · rintro ⟨⟨⟨h3 | h3, h4⟩, h5⟩, h6⟩
      · exact absurd h3.1 h6
      · exact ⟨⟨h3, h4⟩, h5⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨Or.inr h3, h4⟩, h5⟩, by rw [h3.1]; norm_num⟩
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, e1, e2]
  simp

/-- Linear terms in the contact lengths, with balanced coefficients, are boundary terms. -/
theorem linear_bound : ∃ K > (0:ℝ), ∀ (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3) (r ε : ℝ),
    Cfg Λ Z G D r ε → 5 ≤ r → ε ≤ 1/50 → ∀ w k4 k6 M : ℝ, w + 8*k4 + 12*k6 = 0 →
    |w| ≤ M → |k4| ≤ M → |k6| ≤ M →
    |∑ x ∈ D with x ∈ G, (1/2*w*∑ y ∈ contactsAt Z x, (dist x y - 1)
        + ∑ S ∈ cellsAt Z x, (if S.card = 4 then k4 else k6)*eSum Z (· - 1) S)|
      ≤ K*M*Bdry Z G 4 D := by
  obtain ⟨K, hK⟩ := cells_count
  refine ⟨6*K+1, by positivity, fun Λ Z G D r ε h hr hε w k4 k6 M h0 hw h4 h6 => ?_⟩
  have hZ := h.sep
  have hR := h.rep
  have hG : Inv Λ G := Inv.of h.inv
  have hM : 0 ≤ M := (abs_nonneg _).trans hw
  let τ : Finset E3 → ℝ := fun S => if S.card = 4 then k4 else k6
  have hτ : ∀ S, |τ S| ≤ M := fun S => by simp only [τ]; split_ifs <;> assumption
  have e1 : ∑ x ∈ D with x ∈ G, 1/2*w*∑ y ∈ contactsAt Z x, (dist x y - 1)
      = ∑ p ∈ D, ∑ q ∈ contactsAt Z p, (dist p q - 1)*(1/4*w*(ind G p + ind G q)) := by
    have e2 := contact_transport (D := D) hZ hR (u := fun x y => ind G x * (dist x y - 1))
      (fun l hl x y => by rw [ind_sh hG hl, dist_add_left])
    have e3 : ∑ x ∈ D with x ∈ G, 1/2*w*∑ y ∈ contactsAt Z x, (dist x y - 1)
        = 1/2*w*∑ x ∈ D, ∑ y ∈ contactsAt Z x, ind G x * (dist x y - 1) := by
      rw [sum_ind, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; ring
    have e4 : ∑ p ∈ D, ∑ q ∈ contactsAt Z p, (dist p q - 1)*(1/4*w*(ind G p + ind G q))
        = 1/4*w*(∑ x ∈ D, ∑ y ∈ contactsAt Z x, ind G x * (dist x y - 1)
          + ∑ y ∈ D, ∑ x ∈ contactsAt Z y, ind G x * (dist x y - 1)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [dist_comm y x]; ring
    rw [e3, e4, ← e2]; ring
  have e5 := edge_sum (D := D) hZ hR hG (τ := τ)
    (fun l _ S => by simp only [τ, card_sh]) (fun l => l - 1)
  rw [Finset.sum_add_distrib, e1]
  change |_ + ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, τ S * eSum Z (fun l => l - 1) S| ≤ _
  rw [e5, ← Finset.sum_add_distrib]
  have e6 : ∀ p ∈ D, ∑ q ∈ contactsAt Z p, (dist p q - 1)*(1/4*w*(ind G p + ind G q))
      + ∑ q ∈ contactsAt Z p, (dist p q - 1)*(1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S)
      = ∑ q ∈ contactsAt Z p, (dist p q - 1)*(1/4*w*(ind G p + ind G q)
        + 1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S) := fun p _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [Finset.sum_congr rfl e6]
  refine (bdry_bound (G := G) (f := fun t => t - 1)
    (c := fun p q => 1/4*w*(ind G p + ind G q)
      + 1/2*∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S) (M := 1/2*M + 3*K*M) hZ (fun p q _ => ?_)
    (fun p q hpq hc => ?_) (fun t => le_rfl) D).trans ?_
  · refine (abs_add_le _ _).trans (add_le_add ?_ (coef_bound hZ (hK Z hZ) hM hτ p q))
    have i1 := ind_nonneg G p
    have i2 := ind_nonneg G q
    have i3 := ind_le G p
    have i4 := ind_le G q
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
      abs_of_nonneg (by linarith : 0 ≤ ind G p + ind G q)]
    have i5 : |w| * (ind G p + ind G q) ≤ M*2 :=
      mul_le_mul hw (by linarith) (by linarith) hM
    linarith
  · constructor
    · by_contra hn
      push Not at hn
      have n1 : p ∉ G := fun hp => by
        have := hn p hp; rw [dist_self] at this
        exact absurd ((min_le_left _ _).trans (by norm_num)) (not_le.2 this)
      have n2 : q ∉ G := fun hq => by
        have := hn q hq; rw [dist_self] at this
        exact absurd ((min_le_right _ _).trans (by norm_num)) (not_le.2 this)
      refine hc ?_
      have n3 : ∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rw [Finset.mem_filter, mem_cellsAt hZ] at hS
          have : gnum G S = 0 := by
            by_contra hg
            obtain ⟨v, hv, hvG⟩ := gnum_ne hg
            obtain ⟨v', hv', hd⟩ := near_of_cell (q := q) hS.1.1 hS.1.2 hv hvG
            exact absurd hd (not_le.2 (hn v' hv'))
          rw [this, mul_zero]
      rw [n3]
      simp [ind, n1, n2]
    · by_contra hn
      push Not at hn
      have n1 : p ∈ G := by
        by_contra hp
        have := hn p ⟨hpq.1, hp⟩; rw [dist_self] at this
        exact absurd ((min_le_left _ _).trans (by norm_num)) (not_le.2 this)
      have n2 : q ∈ G := by
        by_contra hq
        have := hn q ⟨hpq.2.1, hq⟩; rw [dist_self] at this
        exact absurd ((min_le_right _ _).trans (by norm_num)) (not_le.2 this)
      refine hc ?_
      obtain ⟨a, φ, hch⟩ := h.cha p n1
      have n3 : ∑ S ∈ cellsAt Z p with q ∈ S, τ S * gnum G S
          = ∑ S ∈ cellsAt Z p with q ∈ S, (if S.card = 4 then 4*k4 else 6*k6) :=
        Finset.sum_congr rfl fun S hS => by
          rw [Finset.mem_filter, mem_cellsAt hZ] at hS
          have : ∀ y ∈ S, y ∈ G := by
            intro y hy
            by_contra hyG
            obtain ⟨v', hv', hd⟩ := near_of_cell (A := Z \ G) (q := q) hS.1.1 hS.1.2 hy
              ⟨hS.1.1.sub hy, hyG⟩
            exact absurd hd (not_le.2 (hn v' hv'))
          rw [gnum_full this]
          simp only [τ]
          rcases hS.1.1.card with hc4 | hc4 <;> rw [hc4] <;> norm_num <;> ring
      rw [n3, edge_cells_sum hZ hch hr hε hpq]
      simp only [ind, n1, n2, ite_true]
      linarith
  · have := bdry_nonneg hZ G D
    have h7 := mul_nonneg hM this
    nlinarith

/-! ### Sites near the exceptional part -/

/-- The sites close to an exceptional site are at most a constant times the exceptional sites. -/
theorem near_exceptional : ∃ K > (0:ℝ), ∀ (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3),
    (Z.Pairwise fun x y => 0.99 ≤ dist x y) → Reps Λ Z D → Inv Λ G →
    ∑ x ∈ D, (if ∃ w ∈ Z \ G, dist x w ≤ 5.1 then (1:ℝ) else 0) ≤ K*(D.filter (· ∉ G)).card := by
  obtain ⟨K, hK⟩ := near_count 5.1
  refine ⟨K+1, by positivity, fun Λ Z G D hZ hR hG => ?_⟩
  have hI := Inv.of hR.inv
  let u : E3 → E3 → ℝ := fun x w => if x ∈ Z ∧ w ∈ Z \ G ∧ dist x w ≤ 5.1 then 1 else 0
  have hu0 : ∀ x w, 0 ≤ u x w := fun x w => by simp only [u]; split_ifs <;> norm_num
  have h1 := Geo.mass_transport (ρ := 5.1) (u := u) (toGeo hR) (fun x => ball_finite hZ x _)
    (fun l hl x w => by simp only [u, mem_sdiff, hI.mem l hl, hG.mem l hl, dist_add_left])
    (fun x w h => by
      have h2 : x ∈ Z ∧ w ∈ Z \ G ∧ dist x w ≤ 5.1 := by
        by_contra h3; exact h (by simp only [u]; exact ite_eq_right h3)
      exact ⟨h2.1, h2.2.1.1, h2.2.2⟩)
  have hf : ∀ x, (Function.support (u x)).Finite := fun x =>
    (ball_finite hZ x 5.1).subset fun w hw => by
      have h2 : x ∈ Z ∧ w ∈ Z \ G ∧ dist x w ≤ 5.1 := by
        by_contra h3; exact hw (by simp only [u]; exact ite_eq_right h3)
      exact ⟨h2.2.1.1, by rw [mem_closedBall, dist_comm]; exact h2.2.2⟩
  have h2 : ∀ x ∈ D, (if ∃ w ∈ Z \ G, dist x w ≤ 5.1 then (1:ℝ) else 0) ≤ ∑ᶠ w, u x w := by
    intro x hx
    split_ifs with h
    · obtain ⟨w, hw, hd⟩ := h
      have h3 : u x w = 1 := ite_eq_left ⟨hR.sub hx, hw, hd⟩
      rw [← h3]
      exact single_le_finsum w (hf x) (hu0 x)
    · exact finsum_nonneg (hu0 x)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [h1, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : w ∈ G
  · have h3 : ∀ x, u x w = 0 := fun x => ite_eq_right fun h => h.2.1.2 hw
    simp [h3, hw]
  · rw [ite_eq_left hw, mul_one]
    rw [finsum_eq_sum_of_support_subset (s := (ball_finite hZ w 5.1).toFinset)]
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans ?_
      · simp only [u]; split_ifs <;> norm_num
      · have h4 : ((ball_finite hZ w 5.1).toFinset.card : ℝ) ≤ K := by
          rw [← Set.ncard_eq_toFinset_card _ (ball_finite hZ w 5.1)]
          exact_mod_cast (hK Z hZ w).2
        simp only [nsmul_eq_mul, mul_one]
        linarith
    · intro x hx
      have h3 : x ∈ Z ∧ w ∈ Z \ G ∧ dist x w ≤ 5.1 := by
        by_contra h3; exact hx (by simp only [u]; exact ite_eq_right h3)
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨h3.1, h3.2.2⟩

/-- The cells at the regular sites with an exceptional vertex are at most a constant times the
exceptional sites. -/
theorem mixed_count : ∃ K > (0:ℝ), ∀ (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3),
    (Z.Pairwise fun x y => 0.99 ≤ dist x y) → Reps Λ Z D → Inv Λ G →
    ∑ x ∈ D with x ∈ G, ∑ S ∈ cellsAt Z x, mix G S ≤ K*(D.filter (· ∉ G)).card := by
  obtain ⟨K, hK0, hK⟩ := near_exceptional
  obtain ⟨N, hN⟩ := cells_count
  refine ⟨(N+1)*K, by positivity, fun Λ Z G D hZ hR hG => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hK Λ Z G D hZ hR hG) (by positivity : (0:ℝ) ≤ N+1)
  rw [← mul_assoc] at h1
  refine le_trans ?_ h1
  rw [sum_ind, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 : 0 ≤ ∑ S ∈ cellsAt Z x, mix G S := Finset.sum_nonneg fun S _ => mix_nonneg G S
  have h3 : ind G x * ∑ S ∈ cellsAt Z x, mix G S ≤ ∑ S ∈ cellsAt Z x, mix G S := by
    nlinarith [ind_nonneg G x, ind_le G x]
  refine h3.trans ?_
  split_ifs with h
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun S _ => mix_le G S).trans ?_
    rw [nsmul_eq_mul]
    have : ((cellsAt Z x).card : ℝ) ≤ N := by exact_mod_cast hN Z hZ x
    linarith
  · rw [mul_zero]
    refine (Finset.sum_eq_zero fun S hS => ?_).le
    by_contra hm
    rw [mem_cellsAt hZ] at hS
    obtain ⟨v, hv, hvG⟩ := mix_ne hm
    exact h ⟨v, ⟨hS.1.sub hv, hvG⟩, (hS.1.dist_le hS.2 hv).trans (by norm_num)⟩

/-- The total length error at the boundary is at most a constant times the number of exceptional
sites. -/
theorem bdry_le : ∃ K > (0:ℝ), ∀ (Λ : AddSubgroup E3) (Z G : Set E3) (D : Finset E3),
    (Z.Pairwise fun x y => 0.99 ≤ dist x y) → Reps Λ Z D → Inv Λ G →
    Bdry Z G 4 D ≤ K*(D.filter (· ∉ G)).card := by
  obtain ⟨K, hK0, hK⟩ := near_exceptional
  refine ⟨125*K, by positivity, fun Λ Z G D hZ hR hG => ?_⟩
  have h1 := hK Λ Z G D hZ hR hG
  have h2 : ∀ x ∈ D, ∑ y ∈ contactsAt Z x, (if AtB Z G x y then |dist x y - 1| else 0)
      ≤ 125 * (if ∃ w ∈ Z \ G, dist x w ≤ 5.1 then (1:ℝ) else 0) := by
    intro x _
    split_ifs with h
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun y hy => ?_).trans ?_
      · split_ifs
        · rw [mem_contactsAt hZ] at hy
          have h3 := hy.2.2.2
          have h4 := dist_nonneg (x := x) (y := y)
          rw [abs_le]; constructor <;> linarith
        · norm_num
      · have h3 : ((contactsAt Z x).card : ℝ) ≤ 125 := by
          rw [contacts_card hZ]; exact_mod_cast (contact_count hZ x).2
        rw [nsmul_eq_mul]; linarith
    · rw [mul_zero]
      refine (Finset.sum_eq_zero fun y hy => ite_eq_right fun hb => h ?_).le
      rw [mem_contactsAt hZ] at hy
      obtain ⟨w, hw, hd⟩ := hb.2
      refine ⟨w, hw, ?_⟩
      have h3 := hy.2.2.2
      have h4 := dist_triangle x y w
      rcases min_le_iff.1 hd with h5 | h5 <;> linarith
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h3
  have h4 : 0 ≤ K*((D.filter (· ∉ G)).card : ℝ) := by positivity
  have h5 := bdry_eq hZ G D
  linarith

end Crystal.Patch
