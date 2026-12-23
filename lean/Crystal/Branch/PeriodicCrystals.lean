-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Branch.Defs
public import Crystal.Proofs.Physical

/-! The pure crystals as periodic sets: cells, volumes, site sums and enthalpies. -/

@[expose] public section
noncomputable section
open Real Metric Filter Topology Set
namespace Crystal.Branch

/-! ### Coordinates of the sites -/

theorem off_zero (q : Cr) : off q 0 = 0 := by cases q <;> simp [off]

/-- The index zero is the site at the origin. -/
theorem pt_zero (q : Cr) (z : ℝ × ℝ) : pt q z 0 = 0 := by
  ext i
  fin_cases i <;> simp [pt, off_zero]

theorem hcpH_pos {z : ℝ × ℝ} (h2 : z.1^2 < 3*z.2^2) : 0 < hcpH z :=
  sqrt_pos.2 (by linarith)

/-- Different indices give different sites. -/
theorem pt_injective {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) (q : Cr) :
    Function.Injective (pt q z) := by
  rintro ⟨m, n, j⟩ ⟨m', n', j'⟩ h
  have h0 := hcpH_pos h2
  have h3 : 0 < √3 := by positivity
  have e0 : z.1*((m:ℝ) + n/2 + off q j/2) = z.1*((m':ℝ) + n'/2 + off q j'/2) :=
    congrArg (fun x : E3 ↦ x 0) h
  have e1 : z.1*(√3/2*n + √3/6*off q j) = z.1*(√3/2*n' + √3/6*off q j') :=
    congrArg (fun x : E3 ↦ x 1) h
  have e2 : (j:ℝ)*hcpH z = j'*hcpH z := congrArg (fun x : E3 ↦ x 2) h
  have hj : j = j' := by exact_mod_cast mul_right_cancel₀ h0.ne' e2
  subst hj
  have hn : n = n' := by
    have := mul_left_cancel₀ h1.ne' e1
    have h4 : √3/2*(n:ℝ) = √3/2*n' := by linarith
    exact_mod_cast mul_left_cancel₀ (by positivity : √3/2 ≠ 0) h4
  subst hn
  have hm : m = m' := by
    have := mul_left_cancel₀ h1.ne' e0
    have h4 : (m:ℝ) = m' := by linarith
    exact_mod_cast h4
  rw [hm]

/-! ### Symmetries -/

/-- Sites of an even layer, and all sites of the cubic stacking, act by translations. -/
theorem pt_add {q : Cr} {i : Ix} (h : q = .F ∨ Even i.2.2) (z : ℝ × ℝ) (k : Ix) :
    pt q z i + pt q z k = pt q z (i+k) := by
  have e : off q (i.2.2+k.2.2) = off q i.2.2 + off q k.2.2 := by
    cases q with
    | F => rfl
    | H =>
      have h' : Even i.2.2 := h.resolve_left (by simp)
      by_cases hk : Even k.2.2 <;> simp [off, h', hk, Int.even_add]
  ext t
  fin_cases t <;> simp [pt, e] <;> ring

/-- Sites of an odd layer of the hexagonal stacking act by inversions. -/
theorem pt_sub {i : Ix} (h : ¬ Even i.2.2) (z : ℝ × ℝ) (k : Ix) :
    pt .H z i - pt .H z k = pt .H z (i-k) := by
  have e : off .H (i.2.2-k.2.2) = off .H i.2.2 - off .H k.2.2 := by
    by_cases hk : Even k.2.2 <;> simp [off, h, hk, Int.even_sub]
  ext t
  fin_cases t <;> simp [pt, e] <;> ring

/-- Some isometry of the crystal carries the origin to any given site. -/
theorem crystal_homogeneous (q : Cr) (z : ℝ × ℝ) (i : Ix) :
    ∃ g : E3 ≃ᵢ E3, g '' range (pt q z) = range (pt q z) ∧ g 0 = pt q z i := by
  by_cases h : q = .F ∨ Even i.2.2
  · refine ⟨IsometryEquiv.addLeft (pt q z i), ?_, by simp⟩
    rw [← range_comp]
    have e : ⇑(IsometryEquiv.addLeft (pt q z i)) ∘ pt q z = pt q z ∘ Equiv.addLeft i :=
      funext fun k ↦ pt_add h z k
    rw [e, (Equiv.addLeft i).surjective.range_comp]
  · obtain ⟨hq, hi⟩ := not_or.1 h
    have hq' : q = .H := by cases q <;> simp_all
    subst hq'
    refine ⟨IsometryEquiv.subLeft (pt .H z i), ?_, by simp⟩
    rw [← range_comp]
    have e : ⇑(IsometryEquiv.subLeft (pt .H z i)) ∘ pt .H z = pt .H z ∘ Equiv.subLeft i :=
      funext fun k ↦ pt_sub hi z k
    rw [e, (Equiv.subLeft i).surjective.range_comp]

/-- The isometries of a pure crystal act transitively on its sites. -/
theorem crystal_transitive (q : Cr) (z : ℝ × ℝ) (i k : Ix) :
    ∃ g : E3 ≃ᵢ E3, g '' range (pt q z) = range (pt q z) ∧ g (pt q z i) = pt q z k := by
  obtain ⟨g, hg, g0⟩ := crystal_homogeneous q z i
  obtain ⟨g', hg', g0'⟩ := crystal_homogeneous q z k
  refine ⟨g.symm.trans g', ?_, ?_⟩
  · have h1 : g.symm '' range (pt q z) = range (pt q z) := by
      conv_lhs => rw [← hg]
      rw [← image_comp]
      simp
    change (g' ∘ g.symm) '' _ = _
    rw [image_comp, h1, hg']
  · change g' (g.symm (pt q z i)) = _
    rw [← g0, g.symm_apply_apply, g0']

/-! ### Comparison with the two reference crystals -/

theorem off_even (k : ℤ) : off .H (2*k) = 0 := by simp [off]

theorem off_odd (k : ℤ) : off .H (2*k+1) = 1 :=
  ite_eq_right (Int.not_even_iff_odd.2 ⟨k, rfl⟩)

/-- The hexagonal stacking is the reference HCP crystal. -/
theorem range_pt_H (z : ℝ × ℝ) : range (pt .H z) = hcp z.1 (hcpH z) := by
  ext x
  constructor
  · rintro ⟨⟨m, n, j⟩, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' j
    · refine ⟨m, n, k, 0, Or.inl rfl, ?_, ?_, ?_⟩ <;>
        simp only [pt, off_even] <;> simp <;> ring
    · refine ⟨m, n, k, 1, Or.inr rfl, ?_, ?_, ?_⟩ <;>
        simp only [pt, off_odd] <;> simp <;> ring
  · rintro ⟨m, n, k, t, ht | ht, h0, h1, h2⟩
    · refine ⟨(m, n, 2*k), ?_⟩
      simp only [pt, off_even]
      ext i
      fin_cases i
      · simp [h0, ht]
      · simp [h1, ht]; ring
      · simp [h2, ht]; ring
    · refine ⟨(m, n, 2*k+1), ?_⟩
      simp only [pt, off_odd]
      ext i
      fin_cases i
      · simp [h0, ht]
      · simp [h1, ht]; ring
      · simp [h2, ht]; ring

/-- The rotation that carries the layer axis to a space diagonal of the cube. -/
def cubeRotation : E3 →ₗᵢ[ℝ] E3 where
  toFun x := !₂[x 0/√2 + x 1/(√2*√3) - x 2/√3, x 0/√2 - x 1/(√2*√3) + x 2/√3,
    2*x 1/(√2*√3) + x 2/√3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' x := by
    have h2 : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
    have h3 : √3^2 = (3:ℝ) := sq_sqrt (by norm_num)
    have p2 : √2 ≠ 0 := by positivity
    have p3 : √3 ≠ 0 := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [norm_eq_abs, sq_abs]
    simp
    field_simp
    ring_nf
    simp only [h2, h3]
    ring

theorem hcpH_diag {z : ℝ} (hz : 0 ≤ z) : hcpH (z,z) = z*(√2/√3) := by
  rw [hcpH, ← sqrt_div (by norm_num), show z^2 - z^2/3 = z^2*(2/3) by ring,
    sqrt_mul (sq_nonneg z), sqrt_sq hz]

/-- With equal parameters, the cubic stacking is a rotated copy of the reference FCC crystal. -/
theorem range_pt_F {z : ℝ} (hz : 0 ≤ z) : congruent (range (pt .F (z,z))) (fcc z) := by
  have h2 : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have h3 : √3^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have p2 : √2 ≠ 0 := by positivity
  have p3 : √3 ≠ 0 := by positivity
  let g : E3 ≃ₗᵢ[ℝ] E3 := cubeRotation.toLinearIsometryEquiv rfl
  have key (m n j : ℤ) (i : Fin 3) : g (pt .F (z,z) (m,n,j)) i =
      z*((![m+n, m+j, n+j] i : ℤ) : ℝ)/√2 := by
    change cubeRotation (pt .F (z,z) (m,n,j)) i = _
    have e : hcpH (z,z) = z*(√2/√3) := hcpH_diag hz
    fin_cases i
    · simp [cubeRotation, pt, off, e]
      field_simp
      ring_nf
      simp only [h2, h3]
      ring
    · simp [cubeRotation, pt, off, e]
      field_simp
      ring_nf
      simp only [h2, h3]
      ring
    · simp [cubeRotation, pt, off, e]
      field_simp
      ring_nf
      simp only [h2, h3]
      ring
  refine ⟨g.toIsometryEquiv, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨⟨m, n, j⟩, rfl⟩, rfl⟩
    exact ⟨![m+n, m+j, n+j], ⟨m+n+j, by simp; ring⟩, key m n j⟩
  · rintro ⟨j, ⟨k, hk⟩, hx⟩
    refine ⟨_, ⟨(k - j 2, k - j 1, k - j 0), rfl⟩, ?_⟩
    ext i
    refine (key _ _ _ i).trans ?_
    rw [hx i]
    congr 3
    fin_cases i <;> simp <;> omega

/-! ### Cells and volumes -/

/-- The generators of the cubic stacking with two parameters. -/
def trigMatrix (a h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, a/2, a/2;
     0, a*(√3/2), a*(√3/6);
     0, 0, h]

theorem det_trig (a h : ℝ) :
    LinearMap.det (Matrix.toEuclideanLin (trigMatrix a h)) = √3/2*a^2*h := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_fin_three]
  simp [trigMatrix]
  left
  ring

/-- A primitive cell of the cubic stacking. -/
def trigCell {a h : ℝ} (ha : 0 < a) (hh : 0 < h) : Periodic where
  origin := 0
  frame := LinearMap.equivOfDetNeZero (Matrix.toEuclideanLin (trigMatrix a h))
    (by rw [det_trig]; positivity)
  reps := {0}
  inhabitedCell := Finset.singleton_nonempty _
  inCell := by
    intro x hx i
    rw [Finset.mem_singleton.mp hx, sub_zero, map_zero]
    exact ⟨le_rfl, zero_lt_one⟩

/-- Every pure crystal is periodic, and its volume per site is `hcpVol`. -/
theorem exists_cell {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) (q : Cr) :
    ∃ X : Periodic, X.sites = range (pt q z) ∧ X.volume = hcpVol z := by
  have h0 := hcpH_pos h2
  cases q with
  | H =>
    exact ⟨Hexagonal.cell h1 h0, (Hexagonal.sites h1 h0).trans (range_pt_H z).symm,
      Hexagonal.volume h1 h0⟩
  | F =>
    have shift (j : Fin 3 → ℤ) :
        (trigCell h1 h0).shift j = pt .F z (j 0, j 1, j 2) := by
      ext i
      change (trigMatrix z.1 (hcpH z)).mulVec (fun k ↦ (j k : ℝ)) i = _
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, trigMatrix, pt, off] <;> ring
    refine ⟨trigCell h1 h0, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, hy, j, rfl⟩
        rw [Finset.mem_singleton.mp hy, zero_add, shift]
        exact mem_range_self _
      · rintro ⟨⟨m, n, j⟩, rfl⟩
        refine ⟨0, Finset.mem_singleton_self _, ![m, n, j], ?_⟩
        rw [zero_add, shift]
        rfl
    · change |LinearMap.det (Matrix.toEuclideanLin (trigMatrix z.1 (hcpH z)))| /
        (({0} : Finset E3).card : ℝ) = _
      rw [det_trig, abs_of_pos (by positivity), Finset.card_singleton, Nat.cast_one, div_one]
      rfl

/-- With equal parameters the volume per site is the FCC volume. -/
theorem hcpVol_diag {z : ℝ} (hz : 0 ≤ z) : hcpVol (z,z) = z^3/√2 := by
  have h2 : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
  have p2 : √2 ≠ 0 := by positivity
  have p3 : √3 ≠ 0 := by positivity
  rw [hcpVol, hcpH_diag hz]
  field_simp
  linear_combination z^3*h2

/-! ### Site sums and enthalpies -/

/-- The energy of the site at the origin as a sum over nonzero indices, for every interaction. -/
theorem siteEnergy_range {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) (q : Cr)
    (Φ : ℝ → ℝ) :
    siteEnergy Φ (range (pt q z)) = 1/2*∑' i : {i : Ix // i ≠ 0}, Φ ‖pt q z i‖ := by
  have inj := pt_injective h1 h2 q
  let f : {i : Ix // i ≠ 0} → {y : E3 // y ∈ range (pt q z) ∧ y ≠ 0} := fun i ↦
    ⟨pt q z i, mem_range_self _, fun h ↦ i.2 (inj (h.trans (pt_zero q z).symm))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i k h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨⟨i, fun h0 ↦ h (by rw [h0, pt_zero])⟩, rfl⟩
  unfold siteEnergy pointedEnergy
  rw [← (Equiv.ofBijective f hf).tsum_eq
    (fun y : {y : E3 // y ∈ range (pt q z) ∧ y ≠ 0} ↦ Φ (dist 0 y.val))]
  simp only [dist_zero_left, Equiv.ofBijective_apply, f]
  ring

/-- If the isometries of a periodic set carry the origin to every site, then the energy per site is
the energy of the site at the origin. -/
theorem energy_of_homogeneous {S : Set E3}
    (hS : ∀ x ∈ S, ∃ g : E3 ≃ᵢ E3, g '' S = S ∧ g 0 = x) {X : Periodic} (hX : X.sites = S)
    (Φ : ℝ → ℝ) : X.energy Φ = siteEnergy Φ S := by
  have cost : ∀ x ∈ X.reps, pointedEnergy Φ X.sites x = siteEnergy Φ S := by
    intro x hx
    have site : x ∈ S := by
      rw [← hX]
      refine ⟨x, hx, 0, ?_⟩
      have : X.shift 0 = 0 := by
        rw [Periodic.shift, ← map_zero X.frame]
        congr 1
        ext i
        simp
      rw [this, add_zero]
    obtain ⟨g, hg, g0⟩ := hS x site
    have h : pointedEnergy Φ S (g 0) = 1*pointedEnergy Φ S 0 :=
      changePointed g.toEquiv hg fun y _ ↦ by
        change Φ (dist (g 0) (g y)) = _
        rw [g.dist_eq, one_mul]
    rw [hX, ← g0, h, one_mul]
    rfl
  unfold Periodic.energy Periodic.total
  rw [Finset.sum_congr rfl cost, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ X.n_pos.ne'

/-- Every periodic presentation of a congruent copy of a pure crystal has volume `hcpVol` per site,
the site sum of the crystal as energy, and the enthalpy `H2`. The interaction is arbitrary. -/
theorem crystal_enthalpy {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) (q : Cr)
    {X : Periodic} (hX : congruent X.sites (range (pt q z))) :
    X.volume = hcpVol z ∧
      (∀ Φ, X.energy Φ = 1/2*∑' i : {i : Ix // i ≠ 0}, Φ ‖pt q z i‖) ∧
      ∀ Φ P, enthalpy Φ P X = H2 q Φ P z := by
  obtain ⟨Y, hY, hv⟩ := exists_cell h1 h2 q
  have hc : congruent X.sites Y.sites := by rw [hY]; exact hX
  have hvol : X.volume = hcpVol z := ((Motion.invariant hc 0).1).trans hv
  have hen (Φ : ℝ → ℝ) : X.energy Φ = 1/2*∑' i : {i : Ix // i ≠ 0}, Φ ‖pt q z i‖ := by
    rw [(Motion.invariant hc Φ).2, energy_of_homogeneous _ hY, siteEnergy_range h1 h2]
    rintro _ ⟨i, rfl⟩
    exact crystal_homogeneous q z i
  refine ⟨hvol, hen, fun Φ P ↦ ?_⟩
  rw [enthalpy, hen, hvol, H2]
  ring

/-! ### The enthalpies of the normalized models -/

/-- The enthalpy of the reference FCC crystal is the crystal enthalpy with equal parameters, for
every interaction and pressure. -/
theorem H2_F_eq (Φ : ℝ → ℝ) (P : ℝ) {z : ℝ} (hz : 0 < z) :
    H2 .F Φ P (z,z) = siteEnergy Φ (fcc z) + P*(z^3/√2) := by
  have h2 : (z,z).1^2 < 3*(z,z).2^2 := by nlinarith [pow_pos hz 2]
  obtain ⟨-, he, -⟩ := crystal_enthalpy (z := (z,z)) hz h2 .F (X := Cubic.lattice hz) (by
    rw [Cubic.sites]
    obtain ⟨g, hg⟩ := range_pt_F hz.le
    exact ⟨g.symm, by rw [← hg, ← image_comp]; simp⟩)
  have h3 : congruent (Cubic.lattice hz).sites (fcc z) :=
    ⟨IsometryEquiv.refl _, (image_id _).trans (Cubic.sites hz)⟩
  rw [H2, hcpVol_diag hz.le, ← he, Cubic.invariant Φ h3]
  ring

/-- The enthalpy of the reference HCP crystal is the crystal enthalpy, for every interaction and
pressure. -/
theorem H2_H_eq (Φ : ℝ → ℝ) (P : ℝ) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) :
    H2 .H Φ P z = siteEnergy Φ (hcp z.1 (hcpH z)) + P*(√3/2*z.1^2*hcpH z) := by
  rw [← range_pt_H, siteEnergy_range h1 h2, H2, hcpVol]
  ring

/-- The FCC enthalpy of a normalized model is the crystal enthalpy of the cubic stacking. -/
theorem H2_eq_HF (A : Model) {z : ℝ} (hz : 0 < z) : H2 .F A.W A.P (z,z) = A.HF z :=
  H2_F_eq A.W A.P hz

/-- The HCP enthalpy of a normalized model is the crystal enthalpy of the hexagonal stacking. -/
theorem H2_eq_HH (A : Model) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.1^2 < 3*z.2^2) :
    H2 .H A.W A.P z = A.HH z.1 z.2 :=
  H2_H_eq A.W A.P h1 h2

/-- The envelope of a normalized model. -/
def modelEnvelope (A : Model) : ℝ → ℝ :=
  if A.gaussian then Wg A.s else Apow A.b A.s A.u

/-- The interaction and the pressure of an allowed normalized model are admissible. -/
theorem adm_of_allowed {A : Model} (h : A.allowed) :
    Adm A.b A.s A.W (modelEnvelope A) A.P := by
  obtain ⟨hb, hs, hu⟩ := h
  have p2 : √2 ≠ 0 := by positivity
  cases hg : A.gaussian with
  | true =>
    have e1 : A.W = Wg A.s := by
      funext r
      simp [Model.W, hg, Wg]
    have e2 : A.P = Pg A.s := by
      simp only [Model.P, hg, ite_true, vCell, Pg]
      field_simp
    have e3 : modelEnvelope A = Wg A.s := by simp [modelEnvelope, hg]
    rw [e1, e2, e3]
    exact .gauss
  | false =>
    obtain ⟨h0, h1⟩ := hu hg
    have e1 : A.W = Wpow A.b A.s A.u := by
      funext r
      simp [Model.W, hg, Wpow]
    have e2 : A.P = Ppow A.b A.s A.u := by
      simp only [Model.P, hg, Bool.false_eq_true, ite_false, vCell, Ppow]
      field_simp
    have e3 : modelEnvelope A = Apow A.b A.s A.u := by simp [modelEnvelope, hg]
    rw [e1, e2, e3]
    exact .pow A.u h0 h1

/-- Every admissible interaction with its pressure comes from an allowed normalized model, with any
prescribed spacings. -/
theorem exists_model {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 4 < s) (h : Adm b s W A P)
    (zF z₁ z₂ : ℝ) : ∃ B : Model, B.b = b ∧ B.s = s ∧ B.allowed ∧ B.W = W ∧ B.P = P ∧
      modelEnvelope B = A ∧ B.zF = zF ∧ B.z₁ = z₁ ∧ B.z₂ = z₂ := by
  have p2 : √2 ≠ 0 := by positivity
  cases h with
  | pow u h0 h1 =>
    refine ⟨⟨b, s, u, false, zF, z₁, z₂⟩, rfl, rfl, ⟨hb, hs, fun _ ↦ ⟨h0, h1⟩⟩, ?_, ?_, ?_,
      rfl, rfl, rfl⟩
    · funext r
      simp [Model.W, Wpow]
    · simp only [Model.P, Bool.false_eq_true, ite_false, vCell, Ppow]
      field_simp
    · simp [modelEnvelope]
  | gauss =>
    refine ⟨⟨b, s, 0, true, zF, z₁, z₂⟩, rfl, rfl, ⟨hb, hs, fun h ↦ by simp at h⟩, ?_, ?_, ?_,
      rfl, rfl, rfl⟩
    · funext r
      simp [Model.W, Wg]
    · simp only [Model.P, ite_true, vCell, Pg]
      field_simp
    · simp [modelEnvelope]

end Crystal.Branch
