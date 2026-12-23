-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Cells.Defs

/-! Gluing infinitesimally rigid pieces along common triangles. -/

@[expose] public section
noncomputable section
open Module Metric Set
namespace Crystal.Cells
open Crystal.Geo (E3)
open scoped InnerProductSpace

/-- A skew operator is antisymmetric for the inner product. -/
theorem Skew.inner_eq_neg {D : E3 →L[ℝ] E3} (hD : Skew D) (x y : E3) :
    ⟪D x, y⟫_ℝ = -⟪D y, x⟫_ℝ := by
  have h := hD (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hD x, hD y] at h
  linarith

/-- The difference of two skew operators is skew. -/
theorem Skew.sub {S T : E3 →L[ℝ] E3} (hS : Skew S) (hT : Skew T) : Skew (S - T) := by
  intro x
  have h1 := hS x
  have h2 := hT x
  rw [sub_apply, inner_sub_left, h1, h2, sub_zero]

/-- In dimension three a skew operator that kills two independent vectors is zero. -/
theorem skew_eq_zero {D : E3 →L[ℝ] E3} {v w : E3} (hD : Skew D)
    (h : LinearIndependent ℝ ![v, w]) (hv : D v = 0) (hw : D w = 0) : D = 0 := by
  set U : Submodule ℝ E3 := Submodule.span ℝ (range ![v, w]) with hUdef
  have hU2 : finrank ℝ U = 2 := by
    rw [hUdef, finrank_span_eq_card h, Fintype.card_fin]
  have hU1 : finrank ℝ Uᗮ = 1 := by
    have h1 := U.finrank_add_finrank_orthogonal
    rw [hU2, finrank_euclideanSpace_fin] at h1
    omega
  have hker : U ≤ LinearMap.ker (D : E3 →ₗ[ℝ] E3) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv
    · exact hw
  have hzero : ∀ x ∈ U, D x = 0 := fun x hx => hker hx
  have horth : ∀ z ∈ Uᗮ, D z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]
    have hDz : D z ∈ Uᗮ := by
      refine (Submodule.mem_orthogonal U _).mpr fun x hx => ?_
      rw [real_inner_comm, hD.inner_eq_neg, hzero x hx, inner_zero_left, neg_zero]
    have hne : (⟨z, hz⟩ : Uᗮ) ≠ 0 := fun h0 => hz0 (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hU1 ⟨D z, hDz⟩
    have hc' : D z = c • z := (congrArg Subtype.val hc).symm
    have h1 := hD z
    rw [hc', real_inner_smul_left] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [hc', h2, zero_smul]
    · exact absurd (inner_self_eq_zero.mp h2) hz0
  ext1 x
  obtain ⟨y, hy, z, hz, rfl⟩ := U.exists_add_mem_mem_orthogonal x
  rw [map_add, hzero y hy, horth z hz, add_zero, zero_apply]

/-- Three points are affinely independent exactly if two difference vectors are independent. -/
theorem affineIndependent_triple_iff {a b c : E3} :
    AffineIndependent ℝ ![a, b, c] ↔ LinearIndependent ℝ ![b - a, c - a] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  refine (linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 3)) ?_).symm
  funext i
  fin_cases i <;> rfl

/-- The corners of an equilateral triangle with side one are affinely independent. -/
theorem affineIndependent_of_unit_triangle {a b c : E3} (hab : dist a b = 1) (hac : dist a c = 1)
    (hbc : dist b c = 1) : AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_triple_iff, LinearIndependent.pair_iff]
  have h1 : ⟪b - a, b - a⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hab, one_pow]
  have h2 : ⟪c - a, c - a⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hac, one_pow]
  have h3 : ⟪b - a, c - a⟫_ℝ = 1 / 2 := by
    have h4 : ‖(b - a) - (c - a)‖ = 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hbc]
    have h5 := norm_sub_sq_real (b - a) (c - a)
    rw [h4, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, h2] at h5
    linarith
  have h3' : ⟪c - a, b - a⟫_ℝ = 1 / 2 := by rw [real_inner_comm, h3]
  intro s t hst
  have h6 := congrArg (fun x => ⟪b - a, x⟫_ℝ) hst
  have h7 := congrArg (fun x => ⟪c - a, x⟫_ℝ) hst
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right, h1, h2, h3, h3'] at h6 h7
  constructor <;> linarith

/-- A rigid velocity is determined by its values at three noncollinear points. -/
theorem rigid_velocity_unique {S S' : E3 →L[ℝ] E3} {t t' a b c : E3} (hS : Skew S)
    (hS' : Skew S') (h : AffineIndependent ℝ ![a, b, c]) (ha : S a + t = S' a + t')
    (hb : S b + t = S' b + t') (hc : S c + t = S' c + t') : S = S' ∧ t = t' := by
  have key : ∀ x, S x + t = S' x + t' → (S - S') (x - a) = 0 := by
    intro x hx
    have h1 : (S - S') (x - a) = (S x + t) - (S' x + t') - ((S a + t) - (S' a + t')) := by
      rw [sub_apply, map_sub, map_sub]; abel
    rw [h1, hx, ha, sub_self, sub_self, sub_zero]
  have h0 : S - S' = 0 :=
    skew_eq_zero (hS.sub hS') (affineIndependent_triple_iff.mp h) (key b hb) (key c hc)
  have h1 : S = S' := sub_eq_zero.mp h0
  refine ⟨h1, ?_⟩
  rw [h1] at ha
  exact add_left_cancel ha

variable {ι κ : Type*}

/-- More prescribed edges keep a framework infinitesimally rigid. -/
theorem InfRigid.mono {A B : Set (ι × ι)} {q : ι → E3} (h : InfRigid A q) (hAB : A ⊆ B) :
    InfRigid B q :=
  fun u hu => h u fun e he => hu e (hAB he)

/-- Infinitesimal rigidity passes to a relabelled framework. -/
theorem InfRigid.of_surjective {A : Set (ι × ι)} {B : Set (κ × κ)} {q : ι → E3} {f : κ → ι}
    (h : InfRigid B (q ∘ f)) (hf : Function.Surjective f) (hB : ∀ e ∈ B, (f e.1, f e.2) ∈ A) :
    InfRigid A q := by
  intro u hu
  obtain ⟨S, hS, t, ht⟩ := h (u ∘ f) fun e he => hu _ (hB e he)
  refine ⟨S, hS, t, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := hf i
  exact ht k

/-- Infinitesimally rigid pieces that are joined by chains with three common noncollinear points
form an infinitesimally rigid framework. -/
theorem glue {A : Set (ι × ι)} {q : ι → E3} {𝒦 : Set (Set ι)} (hne : 𝒦.Nonempty)
    (hcov : ⋃₀ 𝒦 = univ)
    (hr : ∀ K ∈ 𝒦, InfRigid {e : K × K | ((e.1 : ι), (e.2 : ι)) ∈ A} (fun i : K => q i))
    (hc : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, Relation.ReflTransGen (fun a b => b ∈ 𝒦 ∧
      ∃ i j k, {i, j, k} ⊆ a ∩ b ∧ AffineIndependent ℝ ![q i, q j, q k]) K K') :
    InfRigid A q := by
  intro u hu
  have hpiece : ∀ K ∈ 𝒦, ∃ S, Skew S ∧ ∃ t, ∀ i ∈ K, u i = S (q i) + t := by
    intro K hK
    obtain ⟨S, hS, t, ht⟩ := hr K hK (fun i => u i) fun e he => hu _ he
    exact ⟨S, hS, t, fun i hi => ht ⟨i, hi⟩⟩
  obtain ⟨K₀, hK₀⟩ := hne
  obtain ⟨S, hS, t, ht⟩ := hpiece K₀ hK₀
  have hall : ∀ K, Relation.ReflTransGen (fun a b => b ∈ 𝒦 ∧
      ∃ i j k, {i, j, k} ⊆ a ∩ b ∧ AffineIndependent ℝ ![q i, q j, q k]) K₀ K →
      ∀ i ∈ K, u i = S (q i) + t := by
    intro K hK
    induction hK with
    | refl => exact ht
    | @tail a b _ hstep ih =>
      obtain ⟨hb, i, j, k, hsub, hind⟩ := hstep
      obtain ⟨S', hS', t', ht'⟩ := hpiece b hb
      have hi : i ∈ a ∩ b := hsub (by simp)
      have hj : j ∈ a ∩ b := hsub (by simp)
      have hk : k ∈ a ∩ b := hsub (by simp)
      obtain ⟨rfl, rfl⟩ := rigid_velocity_unique hS hS' hind
        ((ih i hi.1).symm.trans (ht' i hi.2)) ((ih j hj.1).symm.trans (ht' j hj.2))
        ((ih k hk.1).symm.trans (ht' k hk.2))
      exact ht'
  refine ⟨S, hS, t, fun i => ?_⟩
  obtain ⟨K, hK, hi⟩ := mem_sUnion.mp (hcov ▸ mem_univ i : i ∈ ⋃₀ 𝒦)
  exact hall K (hc K₀ hK₀ K hK) i hi

end Crystal.Cells
