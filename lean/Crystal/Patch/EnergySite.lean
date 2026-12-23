-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Patch.EnergyTransport
public import Crystal.Patch.EnergyEdge
public import Crystal.Patch.Defs

/-! The energy of a regular site as its residual, a constant, linear terms in the contact lengths
and terms that add up to zero over each cell. -/

@[expose] public section
noncomputable section
open Real Set Metric
open scoped Classical
namespace Crystal.Patch
open Crystal.Branch Crystal.Regular Crystal.Tail

variable {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Ix → E3}

/-! ### Octahedral partners -/

/-- Half the energy of a vertex with its partner in an octahedron. -/
def dd6 (W : ℝ → ℝ) (Z : Set E3) (S : Finset E3) (x : E3) : ℝ :=
  1/2*∑ y ∈ S, if x ≠ y ∧ ¬ Ct Z x y then W (dist x y) else 0

theorem oct_partner {S : Finset E3} (hS : isOct Z S) (hx : x ∈ S) (f : E3 → ℝ) :
    ∃ o ∈ S, (o ≠ x ∧ ¬ Ct Z x o) ∧ ∑ y ∈ S, (if x ≠ y ∧ ¬ Ct Z x y then f y else 0) = f o := by
  obtain ⟨o, ⟨h1, h2, h3⟩, h4⟩ := hS.2.2 x hx
  refine ⟨o, h1, ⟨h2, h3⟩, ?_⟩
  rw [Finset.sum_eq_single_of_mem o h1 fun y hy hne => ite_eq_right fun h =>
    hne (h4 y ⟨hy, h.1.symm, h.2⟩)]
  exact ite_eq_left ⟨h2.symm, h3⟩

/-- The partners of a regular site correspond to its octahedra. -/
theorem partner_sum (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) (f : E3 → ℝ) :
    ∑ᶠ y ∈ {y | Opp Z x y}, f y = ∑ S ∈ cellsAt Z x with ¬ S.card = 4,
      ∑ y ∈ S, if x ≠ y ∧ ¬ Ct Z x y then f y else 0 := by
  have hc := (chart_counts h hr hε).2
  have hfin : {y | Opp Z x y}.Finite := Set.finite_of_ncard_ne_zero (by rw [hc]; norm_num)
  have h6 := (chart_cells h hr hε).2
  set F := (cellsAt Z x).filter (fun S => ¬ S.card = 4) with hF
  have hmem : ∀ S, S ∈ F ↔ isOct Z S ∧ x ∈ S := fun S => by
    rw [hF, Finset.mem_filter, mem_cellsAt hZ]
    constructor
    · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
      · exact absurd h1.1 h3
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Or.inr h1, h2⟩, by rw [h1.1]; norm_num⟩
  have hFc : F.card = 6 := by
    rw [← h6, ← Set.ncard_coe_finset]
    congr 1; ext S
    exact hmem S
  have hex : ∀ S ∈ F, ∃ o ∈ S, (o ≠ x ∧ ¬ Ct Z x o) ∧
      ∀ f : E3 → ℝ, ∑ y ∈ S, (if x ≠ y ∧ ¬ Ct Z x y then f y else 0) = f o := fun S hS => by
    obtain ⟨h1, h2⟩ := (hmem S).1 hS
    obtain ⟨o, ho1, ho2, -⟩ := oct_partner h1 h2 (fun _ => 0)
    refine ⟨o, ho1, ho2, fun f => ?_⟩
    obtain ⟨o', ho1', ho2', he⟩ := oct_partner h1 h2 f
    obtain ⟨z, -, hz⟩ := h1.2.2 x h2
    rw [he, hz o ⟨ho1, ho2⟩, hz o' ⟨ho1', ho2'⟩]
  choose! o ho1 ho2 ho3 using hex
  have hmaps : ∀ S ∈ F, o S ∈ hfin.toFinset := fun S hS => by
    rw [Set.Finite.mem_toFinset]
    obtain ⟨h1, h2⟩ := (hmem S).1 hS
    exact ⟨S, h1, h2, ho1 S hS, (ho2 S hS).1.symm, (ho2 S hS).2⟩
  have hsurj : SurjOn o F hfin.toFinset := by
    intro y hy
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy
    obtain ⟨S, h1, h2, h3, h4, h5⟩ := hy
    have hS : S ∈ F := (hmem S).2 ⟨h1, h2⟩
    obtain ⟨z, -, hz⟩ := h1.2.2 x h2
    exact ⟨S, hS, by rw [hz y ⟨h3, h4.symm, h5⟩, hz _ ⟨ho1 S hS, ho2 S hS⟩]⟩
  have hinj : InjOn o F := Finset.injOn_of_surjOn_of_card_le o hmaps hsurj (by
    rw [hFc, ← Set.ncard_eq_toFinset_card _ hfin, hc])
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact (Finset.sum_nbij o hmaps hinj hsurj fun S hS => ho3 S hS f).symm

/-! ### Splitting the energy -/

/-- The energy of a site splits into contacts, octahedral partners and the remaining pairs. -/
theorem energy_split {b s P : ℝ} {W A : ℝ → ℝ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y)
    (hx : x ∈ Z) (hb : 1 < b) (hs : 4 ≤ s) (hW : Adm b s W A P)
    (hO : {y | Opp Z x y}.Finite) :
    ∑' y : {y // y ∈ Z ∧ y ≠ x}, W (dist x y)
      = ∑ᶠ y ∈ {y | Ct Z x y}, W (dist x y) + ∑ᶠ y ∈ {y | Opp Z x y}, W (dist x y)
        + ∑' y : {y // y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y}, W (dist x y) := by
  let f : E3 → ℝ := fun y => W (dist x y)
  have hC := (contact_count hZ x).1
  have h1 : Summable (fun y : {y | y ∈ Z ∧ y ≠ x} => f y) :=
    site_summable hZ hx hb hs hW fun _ hy => hy
  have h2 : Summable (fun y : {y | y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} => f y) :=
    res_summable hZ hx hb hs hW
  have h3 : Summable (fun y : {y | Ct Z x y} => f y) := hC.summable f
  have h4 : Summable (fun y : {y | Opp Z x y} => f y) := hO.summable f
  have hsub : ∀ y, Opp Z x y → y ∈ Z ∧ y ≠ x := fun y ⟨S, hS, _, hy, hne, _⟩ =>
    ⟨hS.2.1 hy, hne.symm⟩
  have e1 : {y | y ∈ Z ∧ y ≠ x} = ({y | Ct Z x y} ∪ {y | Opp Z x y})
      ∪ {y | y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} := by
    ext y
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨h5, h6⟩
      by_cases h7 : Ct Z x y
      · exact Or.inl (Or.inl h7)
      · by_cases h8 : Opp Z x y
        · exact Or.inl (Or.inr h8)
        · exact Or.inr ⟨h5, h6, h7, h8⟩
    · rintro ((h5 | h5) | h5)
      · exact ⟨h5.2.1, h5.2.2.1.symm⟩
      · exact hsub y h5
      · exact ⟨h5.1, h5.2.1⟩
  have d1 : Disjoint {y | Ct Z x y} {y | Opp Z x y} := by
    rw [Set.disjoint_left]
    rintro y h5 ⟨S, -, -, -, -, h6⟩
    exact h6 h5
  have d2 : Disjoint ({y | Ct Z x y} ∪ {y | Opp Z x y})
      {y | y ∈ Z ∧ y ≠ x ∧ ¬ Ct Z x y ∧ ¬ Opp Z x y} := by
    rw [Set.disjoint_left]
    rintro y (h5 | h5) h6
    · exact h6.2.2.1 h5
    · exact h6.2.2.2 h5
  have h34 : Summable (fun y : ({y | Ct Z x y} ∪ {y | Opp Z x y} : Set E3) => f y) :=
    (hC.union hO).summable f
  change ∑' y : {y | y ∈ Z ∧ y ≠ x}, f y = _
  rw [tsum_congr_set_coe f e1, Summable.tsum_union_disjoint (f := f) d2 h34 h2,
    Summable.tsum_union_disjoint (f := f) d1 h3 h4,
    finsum_mem_eq_finite_toFinset_sum _ hC, finsum_mem_eq_finite_toFinset_sum _ hO]
  congr 2
  · rw [← Finset.tsum_subtype', hC.coe_toFinset]
  · rw [← Finset.tsum_subtype', hO.coe_toFinset]

/-! ### The identity at one site -/

/-- The coefficient of the length errors in a cell. -/
def kap (W : ℝ → ℝ) (P : ℝ) (S : Finset E3) : ℝ :=
  if S.card = 4 then √2*P/96 else √2*P/72 + √2*deriv W √2/24
/-- The partner energy of a vertex of an octahedron, and zero for a tetrahedron. -/
def dg (W : ℝ → ℝ) (Z : Set E3) (S : Finset E3) (x : E3) : ℝ :=
  if S.card = 4 then 0 else dd6 W Z S x

theorem oSum_eq (W : ℝ → ℝ) (Z : Set E3) (S : Finset E3) : oSum Z W S = ∑ y ∈ S, dd6 W Z S y := by
  unfold oSum dd6
  rw [← Finset.mul_sum]; ring

/-- An octahedron has three opposite pairs. -/
theorem oSum_sub {S : Finset E3} (hS : isOct Z S) (W : ℝ → ℝ) (w : ℝ) :
    oSum Z (fun l => W l - w) S = oSum Z W S - 3*w := by
  have h1 : ∀ y ∈ S, ∑ z ∈ S, (if y ≠ z ∧ ¬ Ct Z y z then W (dist y z) - w else 0)
      = ∑ z ∈ S, (if y ≠ z ∧ ¬ Ct Z y z then W (dist y z) else 0) - w := fun y hy => by
    obtain ⟨o, h2, h3, h4⟩ := oct_partner hS hy (fun _ => w)
    conv_rhs => rw [← h4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  unfold oSum
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, hS.1]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- The contribution of one cell at a regular site. -/
theorem cell_term {S : Finset E3} (hS : Cell Z S) (W : ℝ → ℝ) (P v : ℝ) (x : E3) :
    P*v + dg W Z S x = DC W P Z S / S.card + P*(v - vol S/S.card) + kap W P S*eSum Z (· - 1) S
      + (dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card)
      + (if S.card = 4 then √2*P/48 else √2*P/18 + W √2/2) := by
  rcases hS with hS | hS
  · have h4 := hS.1
    unfold DC kap dg
    simp only [h4, ite_true, Finset.sum_const_zero]
    push_cast
    ring
  · have h6 := hS.1
    have h4 : ¬ S.card = 4 := by rw [h6]; norm_num
    unfold DC kap dg
    simp only [h4, ite_false]
    rw [oSum_sub hS, oSum_eq, h6]
    push_cast
    ring

/-- The energy and the volume of a regular site, compared with its residual. -/
theorem site_identity {b s P : ℝ} {W A : ℝ → ℝ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y)
    (hx : x ∈ Z) (hb : 1 < b) (hs : 4 ≤ s) (hW : Adm b s W A P) (h : Chart Z x r ε a φ)
    (hr : 5 ≤ r) (hε : ε ≤ 1/50) (v : Finset E3 → ℝ) :
    1/2*∑' y : {y // y ∈ Z ∧ y ≠ x}, W (dist x y) + P*∑ S ∈ cellsAt Z x, v S
      = Res W P Z x + H0 W P
        + (1/2*deriv W 1*∑ y ∈ contactsAt Z x, (dist x y - 1)
          + ∑ S ∈ cellsAt Z x, kap W P S*eSum Z (· - 1) S)
        + P*∑ S ∈ cellsAt Z x, (v S - vol S/S.card)
        + ∑ S ∈ cellsAt Z x, (dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card) := by
  have hc := chart_counts h hr hε
  have hO : {y | Opp Z x y}.Finite := Set.finite_of_ncard_ne_zero (by rw [hc.2]; norm_num)
  have h2 : ∑ y ∈ contactsAt Z x, W (dist x y) = 12*W 1
      + deriv W 1*∑ y ∈ contactsAt Z x, (dist x y - 1)
      + ∑ y ∈ contactsAt Z x, FF W (dist x y) := by
    have h3 : ((contactsAt Z x).card : ℝ) = 12 := by
      rw [contacts_card hZ, hc.1]; norm_num
    rw [← h3, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold FF; ring
  have h4 : 1/2*∑ᶠ y ∈ {y | Opp Z x y}, W (dist x y) = ∑ S ∈ cellsAt Z x, dg W Z S x := by
    rw [partner_sum hZ h hr hε, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold dg dd6
    by_cases hS : S.card = 4 <;> simp [hS]
  have h5 : P*∑ S ∈ cellsAt Z x, v S + ∑ S ∈ cellsAt Z x, dg W Z S x
      = ∑ S ∈ cellsAt Z x, DC W P Z S / S.card
        + P*∑ S ∈ cellsAt Z x, (v S - vol S/S.card)
        + ∑ S ∈ cellsAt Z x, kap W P S*eSum Z (· - 1) S
        + ∑ S ∈ cellsAt Z x, (dg W Z S x - (∑ y ∈ S, dg W Z S y)/S.card)
        + ∑ S ∈ cellsAt Z x, (if S.card = 4 then √2*P/48 else √2*P/18 + W √2/2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S hS => cell_term ((mem_cellsAt hZ).1 hS).1 W P (v S) x
  have h6 : ∑ S ∈ cellsAt Z x, (if S.card = 4 then √2*P/48 else √2*P/18 + W √2/2)
      = √2*P/2 + 3*W √2 := by
    obtain ⟨n1, n2⟩ := chart_cells h hr hε
    have e1 : ((cellsAt Z x).filter (fun S => S.card = 4)).card = 8 := by
      rw [← n1, ← Set.ncard_coe_finset]
      congr 1; ext S
      rw [Finset.mem_coe, Finset.mem_filter, mem_cellsAt hZ]
      constructor
      · rintro ⟨⟨h3 | h3, h7⟩, h8⟩
        · exact ⟨h3, h7⟩
        · rw [h3.1] at h8; norm_num at h8
      · rintro ⟨h3, h7⟩
        exact ⟨⟨Or.inl h3, h7⟩, h3.1⟩
    have e2 : ((cellsAt Z x).filter (fun S => ¬ S.card = 4)).card = 6 := by
      rw [← n2, ← Set.ncard_coe_finset]
      congr 1; ext S
      rw [Finset.mem_coe, Finset.mem_filter, mem_cellsAt hZ]
      constructor
      · rintro ⟨⟨h3 | h3, h7⟩, h8⟩
        · exact absurd h3.1 h8
        · exact ⟨h3, h7⟩
      · rintro ⟨h3, h7⟩
        exact ⟨⟨Or.inr h3, h7⟩, by rw [h3.1]; norm_num⟩
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, e1, e2]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have h7 : P/√2 = √2*P/2 := by
    have h8 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
    have h9 : (√2:ℝ) ≠ 0 := by positivity
    rw [div_eq_iff h9]
    calc P = (√2*√2)*P/2 := by rw [h8]; ring
      _ = _ := by ring
  rw [energy_split hZ hx hb hs hW hO, finsum_contacts hZ]
  unfold Res H0
  rw [finsum_contacts hZ, finsum_cells hZ, h7]
  linarith

end Crystal.Patch
