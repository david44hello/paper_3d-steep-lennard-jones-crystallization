-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Main.ExactFit
public import Crystal.Main.NearFitMatch
public import Crystal.Main.NearFitPrice
public import Crystal.Main.NearFitStrain
public import Crystal.Proofs.Consequences

/-!
# Patches of small price are close to patches of a winning crystal

A small price near a site leaves only one type there, which must be a winning type, and all contact
lengths are close to those of the relaxed crystal. The charts then fit together to a labelling with
small displacements, first in normalized and then in physical units.
-/

@[expose] public section
noncomputable section
open Set
namespace Crystal.Main
open Filter Topology
open Crystal.Branch (Ix Cr pt)

variable {K : Cut} {C : Charts} {U : Periodic} {A : Model} {D : Branches} {T : PathData}
  {b s p : ℝ}

/-! ### The winning type -/

/-- The distance of the enthalpies of the two crystals, or `1` when they agree. -/
def lead (A : Model) : ℝ := if A.gF = A.gH then 1 else |A.gF - A.gH|

theorem lead_pos (A : Model) : 0 < lead A := by
  unfold lead
  split_ifs with h
  · exact one_pos
  · exact abs_pos.mpr (sub_ne_zero.mpr h)

/-- A type that costs less than the lead costs nothing. -/
theorem wins {cubic : Bool} (h : (if cubic then A.gF else A.gH) - A.best < lead A) :
    (if cubic then A.gF else A.gH) = A.best := by
  by_cases e : A.gF = A.gH
  · unfold Model.best
    rw [e, min_self, ite_self]
  · rw [lead, ite_eq_right e] at h
    unfold Model.best at h ⊢
    rcases lt_or_gt_of_ne e with lt | lt
    · rw [min_eq_left lt.le] at h ⊢
      cases cubic
      · rw [abs_of_neg (sub_neg.mpr lt)] at h
        simp only [Bool.false_eq_true, ite_false] at h
        linarith
      · simp
    · rw [min_eq_right lt.le] at h ⊢
      cases cubic
      · simp
      · rw [abs_of_pos (sub_pos.mpr lt)] at h
        simp only [ite_true] at h
        linarith

/-- The physical crystal of a type. -/
def physical (D : Branches) (p : ℝ) (cubic : Bool) : Set Point := if cubic then D.F p else D.H p

/-- The crystal of a type that costs nothing is a winning crystal. -/
theorem winning_physical (br : BranchEstimates b s D T)
    (units : ∀ p, 0 ≤ p → 0 < T.unitLength p) (hp : 0 ≤ p) {cubic : Bool}
    (h : (if cubic then (T.model p).gF else (T.model p).gH) = (T.model p).best) :
    winning D p (physical D p cubic) := by
  have mono := br.decreasing units
  obtain ⟨positive, root⟩ := br.crossing mono
  cases cubic
  · refine Or.inl ⟨?_, rfl⟩
    by_contra! lt
    have step := mono positive.le hp lt
    rw [root] at step
    have : (T.model p).gH ≤ (T.model p).gF := by
      simp only [Bool.false_eq_true, ite_false] at h
      rw [h]
      exact min_le_left _ _
    exact absurd step (not_lt.mpr (sub_nonneg.mpr this))
  · refine Or.inr ⟨?_, rfl⟩
    rw [br.first]
    refine csInf_le ⟨0, fun q hq => hq.1⟩ ⟨hp, sub_nonpos.mpr ?_⟩
    simp only [ite_true] at h
    rw [h]
    exact min_le_right _ _

/-- The physical crystal is the relaxed crystal in physical units. -/
theorem physical_eq (a : AtPressure b s p D T C) (cubic : Bool) :
    physical D p cubic = Dilate.cloud (T.unitLength p) (Patches.basic (T.model p) cubic) := by
  cases cubic
  · change hcp (D.a p) (D.d p) = Dilate.cloud _ (hcp _ _)
    rw [Physical.hex_image a.unit_pos, a.spacings.2.1, a.spacings.2.2]
  · change fcc (D.f p) = Dilate.cloud _ (fcc _)
    rw [Dilate.fcc_image a.unit_pos, a.spacings.1]

/-! ### One patch -/

/-- A patch in which all lengths are nearly those of the relaxed crystals has a labelling by the
relaxed crystal of the type of its centre. -/
theorem near_patch {τ CS E : ℝ} {m : ℕ} {z : Point} (hc : C.valid) (h : K.valid C U)
    (hτ : C.ε ≤ τ/2) (hE : 0 ≤ E) (hz : z ∈ K.Z.sites)
    (ctx : Paths.Ctx (kind (K.cubic z)) (lengths A (K.cubic z)) τ CS)
    (steps : ∀ q, Paths.Step q (1,1)) (hH : 72*CS*(m+2)^2*E ≤ 1/50)
    (hκ : ∀ k, Paths.dsq3 (kind (K.cubic z)) 0 k ≤ 12 → dist (pt (kind (K.cubic z)) (1,1) k)
      (pt (kind (K.cubic z)) (lengths A (K.cubic z)) k) ≤ τ/2)
    (good : ∀ y ∈ K.Z.sites, dist y z ≤ 1.02*(m+1) + 5 → y ∈ K.G ∧ ∀ w ∈ K.nbr y,
      K.cubic w = K.cubic y ∧ |dist y w - Patches.target K A y w| ≤ E) :
    ∃ φ Ψ g, φ 0 = z ∧ Paths.Labelled (kind (K.cubic z)) (lengths A (K.cubic z)) K.Z.sites τ E CS
      0 m φ Ψ g := by
  have bounds := Paths.adz_bounds ctx.adm
  have p2 : 0 ≤ (lengths A (K.cubic z)).2 := by linarith [(abs_le.mp ctx.adm.2.1).1]
  have m0 : (0:ℝ) ≤ m := m.cast_nonneg
  have types : ∀ y ∈ K.Z.sites, dist y z ≤ 1.02*(m+1) + 3 → K.cubic y = K.cubic z := by
    intro y hy hd
    obtain ⟨N, hN⟩ := exists_nat_gt (25/2 * dist y z)
    refine same_type hc h steps (R := 1.02*(m+1) + 3) (by positivity) hz (fun w hw hwd => ?_) N y
      hy hd (by linarith)
    obtain ⟨e1, e2⟩ := good w hw (by linarith)
    exact ⟨e1, fun v hv => (e2 v hv).1⟩
  have charts : ∀ y ∈ K.Z.sites, dist y z ≤ 1.02*(m+1) →
      Paths.GoodAt (kind (K.cubic z)) (lengths A (K.cubic z)) K.Z.sites τ E y := by
    intro y hy hd
    have ty := types y hy (by linarith)
    have := goodAt_strain (A := A) (τ := τ) (E := E) hc h hy hτ (fun w hw hwd => by
      have hwz := dist_triangle w y z
      obtain ⟨e1, e2⟩ := good w hw (by linarith)
      exact ⟨e1, (types w hw (by linarith)).trans ty.symm, fun v hv => (e2 v hv).2⟩)
      (by rw [ty]; exact bounds.1.le) (by rw [ty]; exact p2) (by rw [ty]; exact bounds.2.1.le)
      (by rw [ty]; exact hκ)
    rwa [ty] at this
  obtain ⟨φ, hφ, e⟩ := charts z hz (by rw [dist_self]; positivity)
  obtain ⟨Ψ, g, hL⟩ := Paths.labelling ctx hE hH hφ fun y hy hd => charts y hy (by rwa [e] at hd)
  exact ⟨φ, Ψ, g, e, hL⟩

/-! ### The matching -/

/-- Patches of small cost are close to patches of a winning crystal. -/
theorem exists_fixedFit {b : ℝ} (_hb : 1 < b) : ∃ ε₀ > 0, ∀ C : Charts, C.valid → C.ε ≤ ε₀ →
    ∀ (D : ℝ → Branches) (T : ℝ → PathData) (c d B p₀ : ℝ), Scales c d B p₀ →
      ∀ᶠ s : ℝ in atTop, BranchEstimates b s (D s) (T s) →
        (∀ p, 0 ≤ p → AtPressure b s p (D s) (T s) C ∧ Estimates C c d B p₀ ((T s).model p)) →
        ∀ p, 0 ≤ p →
          Defects.fixedFit (winning (D s) p) ((T s).unitLength p) C ((T s).model p) := by
  obtain ⟨τ, κ, CS, CI, hτ, hτ', hκ, hκ', hCS, -, hin, hext⟩ := Paths.inputs
  obtain ⟨κ₂, hκ₂, hnear⟩ := pt_near (half_pos hτ)
  have hm : 0 < min κ κ₂ := lt_min hκ hκ₂
  refine ⟨τ/2, half_pos hτ, fun C hc hε D T c d B p₀ sc => ?_⟩
  filter_upwards [eventually_ge_atTop (1/min κ κ₂)] with s hs br all p hp
  intro R ε hR hε'
  have aP := (all p hp).1
  set A := (T s).model p with hA
  set a := (T s).unitLength p with ha'
  have ha : 0 < a := aP.unit_pos
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  -- the relaxed spacings
  have hbox : C.box / A.s ≤ min κ κ₂ := by
    rw [aP.exponent, div_le_iff₀ hs0]
    rw [div_le_iff₀ hm] at hs
    linarith [hc.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨hF, hz1, hz2, -, -⟩ := aP.relaxation
  have adz : ∀ cubic, |(lengths A cubic).1 - 1| ≤ min κ κ₂ ∧
      |(lengths A cubic).2 - 1| ≤ min κ κ₂ := by
    intro cubic
    cases cubic
    · exact ⟨hz1.trans hbox, hz2.trans hbox⟩
    · exact ⟨hF.trans hbox, hF.trans hbox⟩
  have hadz : ∀ cubic, Paths.Adz (kind cubic) κ (lengths A cubic) := by
    intro cubic
    refine ⟨(adz cubic).1.trans (min_le_left _ _), (adz cubic).2.trans (min_le_left _ _),
      fun hk => ?_⟩
    cases cubic
    · exact absurd hk (by simp [kind])
    · rfl
  have ctx : ∀ cubic, Paths.Ctx (kind cubic) (lengths A cubic) τ CS := fun cubic =>
    ⟨⟨(hadz cubic).1.trans hκ', (hadz cubic).2.1.trans hκ', (hadz cubic).2.2⟩, hτ.le, hτ', hCS,
      (hin _ _ (hadz cubic)).1, hext _⟩
  -- the constants
  obtain ⟨m, hmR⟩ := exists_nat_gt (10*(R/a))
  have m0 : (0:ℝ) ≤ m := m.cast_nonneg
  have hC : 0 < CS := by linarith
  set H := 72*CS*((m:ℝ)+2)^2 with hH
  have H0 : 0 < H := by positivity
  set E := min (1/(50*H)) (ε/(2*a*H)) with hE
  have E0 : 0 < E := by positivity
  have HE : H*E ≤ 1/50 := by
    calc H*E ≤ H*(1/(50*H)) := by gcongr; exact min_le_left _ _
      _ = 1/50 := by field_simp
  have aHE : a*(H*E) < ε := by
    calc a*(H*E) ≤ a*(H*(ε/(2*a*H))) := by gcongr; exact min_le_right _ _
      _ = ε/2 := by field_simp
      _ < ε := half_lt_self hε'
  have hL : 4 ≤ C.L := hc.2.2.2.2.1
  refine ⟨1.02*(m+1) + C.L + 7, min (E^2) (min 1 (lead A)), by positivity,
    lt_min (by positivity) (lt_min one_pos (lead_pos A)),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro U K h z hz S x _ sample low
  have hzs : z ∈ K.Z.sites := Copies.rep hz
  have incl : ∀ w ∈ K.Z.sites, w ∈ K.Y.sites := by
    rintro _ ⟨w, hw, j, rfl⟩
    exact ⟨w, h.2.2.2.2.1 hw, j, by rw [Periodic.shift, Periodic.shift, h.2.2.1]⟩
  have one : min (E^2) (min 1 (lead A)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨-, -, cost, -⟩ := cheap h one low (incl z hzs)
    (by rw [dist_self]; positivity)
  have win := wins (cost.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨φ, Ψ, g, h0, hLab⟩ := near_patch (A := A) (E := E) (m := m) hc h hε E0.le hzs
    (ctx _) (fun q => (hin q (1,1) (Paths.adz_one q hκ.le)).2.2) HE
    (hnear _ _ ((adz _).1.trans (min_le_right _ _)) ((adz _).2.trans (min_le_right _ _)))
    (fun y hy hd => cheap_target hc h one low E0.le (min_le_left _ _) hy (by linarith))
  refine ⟨_, winning_physical br (fun q hq => (all q hq).1.unit_pos) hp win, ?_⟩
  refine matches_of_labelled (r := 1.02*(m+1) + C.L + 7) (ctx _).adm hC.le E0.le
    (hin _ _ (hadz _)).2.2 HE hLab h0 ha (by linarith) aHE (by linarith) (fun y hy => ?_) ?_
  · have hy' : a⁻¹ * dist y x ≤ 1.02*(m+1) + C.L + 7 := by rwa [inv_mul_le_iff₀ ha]
    rw [← sample y hy', ← h.1]
    refine ⟨incl _, fun hi => (cheap h one low hi ?_).1⟩
    rwa [dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      ← dist_eq_norm]
  · obtain ⟨f, hf⟩ := basic_range (A := A) (by linarith [(abs_le.mp ((hadz true).1.trans hκ')).1,
      show (lengths A true).1 = A.zF from rfl]) (K.cubic z)
    have move := carry_congruent a x z (f.trans g) (Patches.basic A (K.cubic z))
    rwa [show f.trans g '' Patches.basic A (K.cubic z) = g '' (f '' Patches.basic A (K.cubic z)) by
      rw [image_image]; rfl, hf, ha', hA, ← physical_eq aP] at move

end Crystal.Main
