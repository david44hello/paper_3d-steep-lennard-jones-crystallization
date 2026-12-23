-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Crystal.Paper.Statements
public import Crystal.Branch.StackingBalance
public import Crystal.Branch.UnitExists
public import Crystal.Geo.CellList
public import Crystal.Patch.ResidualWall
public import Crystal.Paths.Compatibility
public import Crystal.Paths.LongPairs
public import Crystal.Paths.ZeroStrain
public import Crystal.Pure.InputBranches
public import Crystal.Pure.InputTails
public import Crystal.Pure.PressureAsymptotics
public import Crystal.Pure.VolumeJump
public import Crystal.Regular.PathsAndCollars
public import Crystal.Tail.CellModels

/-!
# The numbered results of the paper

Lemmas 2.1 to 2.4, the formulas of Section 3, Proposition 4.1, Proposition 5.1, Lemma 5.2 and the
separate statements of Sections 6 and 7. The main theorems are in `Crystal.Paper.Statements`. Every
proof refers to the library. The comment of each statement names its place in the paper and says
where it differs from the printed text.

Published theorems of others are hypotheses, and each statement takes only those that it needs. For
packings they are the members of `Defect.ScoreFacts` and `Defect.ContactFacts`.
-/

@[expose] public section
noncomputable section
namespace Crystal
open Filter Topology Set Metric MeasureTheory
open scoped Classical InnerProductSpace

/-! ## Section 2: geometry of close-packed patches -/

section Geometry
open Geo (E3)

/-- Lemma 2.1, existence of charts. Let the sites have mutual distances at least `1 - δ`. If all
sites within `L` of a site `x` have twelve neighbours at distance at most `1 + δ`, a rigid motion
about `x` and a matching of displacement at most `ε` carry the sites near `x` to a packing of
hexagonal layers. The matching contains all points within `r` on both sides and uses points within
`r + 1`. The bound `ε < 1` of the paper is not needed. -/
theorem lemma_2_1_fixed_charts (twelve : Geo.Hales12) (kissing : Geo.Kiss12) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : ∃ L > r + 2, ∃ δ > 0, ∀ (S : Set E3), ∀ x ∈ S,
      S.Pairwise (fun a b => 1 - δ ≤ dist a b) →
      (∀ y ∈ S, dist y x ≤ L → 12 ≤ {z ∈ S | z ≠ y ∧ dist z y ≤ 1 + δ}.encard) →
        ∃ σ g A f, Geo.IsChart S x r ε σ g A f :=
  Geo.fixed_charts_near twelve kissing hr hε

/-- Lemma 2.1, the labelled form of a chart. A chart as in `lemma_2_1_fixed_charts` with radius at
least `9` and tolerance at most `1/100` labels the sites near `x` by the sites of an ideal stacking.
The next three statements use this form. -/
theorem lemma_2_1_labelled_chart {S : Set E3} {x : E3} {r ε : ℝ} (hr : 9 ≤ r) (h0 : 0 < ε)
    (hε : ε ≤ 1/100) (h : ∃ σ g A f, Geo.IsChart S x r ε σ g A f) :
    ∃ a φ, Regular.Chart S x r ε a φ := by
  obtain ⟨σ, g, A, f, chart⟩ := h
  obtain ⟨_, hc⟩ := Defect.chart_form_exact ⟨1/200, 1/1000, 4, r, ε, 1/2, 1⟩ ⟨σ, g, A, f, chart⟩
  obtain ⟨a, φ, h, -⟩ := Patch.chart_of_chartAt hc (chart.dom chart.root.1).1
    (by linarith) le_rfl le_rfl (hε.trans (by norm_num))
  exact ⟨a, φ, h⟩

/-- Lemma 2.1, contacts and types. Inside a chart the pairs at distance less than `1.1` are the
contacts of the ideal stacking, and a site has type H exactly if the two layers next to it have the
same letter. The contact relation `Ct` and the type `isH` are defined by the set of sites alone, so
they agree on overlaps of charts. Here the chart has radius `r ≥ 5` and tolerance at most `1/50`,
and the statement holds for the sites within `r - 3` of the centre. -/
theorem lemma_2_1_contacts_and_types {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ}
    {φ : Branch.Ix → E3} (h : Regular.Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50)
    {i : Branch.Ix} (hi : (Regular.q3 a 0 i : ℝ) ≤ 3*(r-3)^2) :
    BijOn φ {k | Regular.q3 a i k = 3} {y | Regular.Ct Z (φ i) y} ∧
      (Regular.isH Z (φ i) ↔ (3:ℤ) ∣ a (i.2.2+1) - a (i.2.2-1)) ∧
      (Regular.isH Z (φ i) → ∀ k, Regular.q3 a i k = 3 →
        (Regular.isBasal Z (φ i) (φ k) ↔ k.2.2 = i.2.2)) :=
  ⟨h.contacts_bijOn hr hε hi, h.isH_iff hr hε hi, fun hH _ hk => h.isBasal_iff hr hε hi hH hk⟩

/-- Lemma 2.1, cells. In a chart of radius `r ≥ 5` and tolerance at most `1/50` the tetrahedra and
octahedra of contacts at a site within `r - 4` of the centre are images of the cells of the ideal
stacking. They are defined by the set of sites alone, so they agree on overlaps of charts. -/
theorem lemma_2_1_cells {Z : Set E3} {x : E3} {r ε : ℝ} {a : ℤ → ℤ} {φ : Branch.Ix → E3}
    (h : Regular.Chart Z x r ε a φ) (hr : 5 ≤ r) (hε : ε ≤ 1/50) {i : Branch.Ix}
    (hi : (Regular.q3 a 0 i : ℝ) ≤ 3*(r-4)^2) :
    BijOn (fun T : Finset Branch.Ix => T.image φ)
      {T | Regular.idTet a T ∧ i ∈ T} {S | Regular.isTet Z S ∧ φ i ∈ S} ∧
    BijOn (fun T : Finset Branch.Ix => T.image φ)
      {T | Regular.idOct a T ∧ i ∈ T} {S | Regular.isOct Z S ∧ φ i ∈ S} :=
  ⟨h.tet_bijOn hr hε hi, h.oct_bijOn hr hε hi⟩

/-- Lemma 2.1, end of its proof. Let `ρ ≥ 1`, and let `x` have a chart of radius at least `ρ + 4`
and tolerance at most `1/50`. If no site within `ρ + 2` of `x` is exceptional or touches a regular
site of the other type, the layers near `x` are those of one pure crystal, up to a half turn about
the axis. -/
theorem lemma_2_1_pure_patch {Z G : Set E3} {x : E3} {r ε ρ : ℝ} {a : ℤ → ℤ} {φ : Branch.Ix → E3}
    (h : Regular.Chart Z x r ε a φ) (hε : ε ≤ 1/50) (hρ : 1 ≤ ρ) (hr : ρ+4 ≤ r)
    (hB : ∀ w ∈ Regular.Bad Z G, ρ+2 < dist x w) {J : ℕ} (hJ : 2/3*(J:ℝ)^2 + 1/3 ≤ ρ^2) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∃ e : Branch.Ix ≃ Branch.Ix, e 0 = 0 ∧ (∀ i, (e i).2.2 = i.2.2) ∧
      ∀ i : Branch.Ix, |i.2.2| ≤ J+1 → ∀ z : ℝ × ℝ,
        Regular.bar a z (e i) - Regular.bar a z 0 =
          Regular.turn c (Branch.pt (Regular.crOf Z x) z i) :=
  Regular.pure_patch h hε hρ hr hB hJ

/-- Lemma 2.1, the passage from stars to layers in its proof. A nonempty unit-separated set all of
whose contact stars are cubic or hexagonal is a packing of hexagonal layers. It is the cubic close
packing if all stars are cubic, and the hexagonal close packing if all are hexagonal. -/
theorem lemma_2_1_layers {Y : Set E3} {y₀ : E3} (hs : Y.Pairwise fun a b => 1 ≤ dist a b)
    (h0 : y₀ ∈ Y) :
    ((∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, Geo.starOf Y y = g '' Geo.starF ∨
        Geo.starOf Y y = g '' Geo.starH) → ∃ (σ : ℤ → ZMod 3) (g : E3 ≃ₗᵢ[ℝ] E3),
          Geo.Adj σ ∧ σ 0 = 0 ∧ (fun y => g (y - y₀)) '' Y = Geo.Bar σ) ∧
    ((∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, Geo.starOf Y y = g '' Geo.starF) →
      ∃ g : E3 ≃ₗᵢ[ℝ] E3, (fun y => g (y - y₀)) '' Y = Geo.Bar Geo.wF) ∧
    ((∀ y ∈ Y, ∃ g : E3 ≃ₗᵢ[ℝ] E3, Geo.starOf Y y = g '' Geo.starH) →
      ∃ g : E3 ≃ₗᵢ[ℝ] E3, (fun y => g (y - y₀)) '' Y = Geo.Bar Geo.wH) :=
  ⟨fun h => Geo.barlow_of_stars hs h h0, fun h => Geo.pure_of_stars_F hs h h0,
    fun h => Geo.pure_of_stars_H hs h h0⟩

/-- Lemma 2.1, the incidences in its proof. In every packing of layers a site belongs to eight
regular tetrahedra and six regular octahedra, a contact to two of each, and a pair of sites at
distance `√2` to exactly one octahedron. -/
theorem lemma_2_1_incidences {σ : ℤ → ZMod 3} (h : Geo.Adj σ) {P : Geo.Z3} (hP : P ∈ Geo.Site σ) :
    ({S | S ⊆ Geo.Site σ ∧ Geo.IsTet Geo.nz S ∧ P ∈ S}.ncard = 8 ∧
      {S | S ⊆ Geo.Site σ ∧ Geo.IsOct Geo.nz Geo.fz S ∧ P ∈ S}.ncard = 6) ∧
    (∀ Q ∈ Geo.Site σ, Geo.nz P Q →
      {S | S ⊆ Geo.Site σ ∧ Geo.IsTet Geo.nz S ∧ P ∈ S ∧ Q ∈ S}.ncard = 2 ∧
      {S | S ⊆ Geo.Site σ ∧ Geo.IsOct Geo.nz Geo.fz S ∧ P ∈ S ∧ Q ∈ S}.ncard = 2) ∧
    ∀ Q ∈ Geo.Site σ, Geo.fz P Q →
      ∃! S : Set Geo.Z3, S ⊆ Geo.Site σ ∧ Geo.IsOct Geo.nz Geo.fz S ∧ P ∈ S ∧ Q ∈ S :=
  ⟨Geo.count_vertex h hP, fun _ hQ hn => Geo.count_edge h hP hQ hn,
    fun _ hQ hn => Geo.oct_of_second h hP hQ hn⟩

/-- Lemma 2.2, length coordinates of the tetrahedron. Near the regular tetrahedron with unit edges
the six edge lengths are coordinates modulo rigid motions. The inverse map is proved to be twice
continuously differentiable at the unit lengths, which is what is used. The paper says smooth. -/
theorem lemma_2_2_tetrahedron :
    ∃ (Ψ : (Tail.Ed Tail.tetLt → ℝ) → Fin 4 → E3) (ε : ℝ), 0 < ε ∧ Ψ 1 = Cells.tetQ ∧
      ContDiffAt ℝ 2 Ψ 1 ∧ (∀ᶠ l in 𝓝 1, Tail.len Tail.tetLt (Ψ l) = l) ∧
      ∀ p : Fin 4 → E3, (∀ i, dist (p i) (Cells.tetQ i) ≤ ε) →
        ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (Tail.len Tail.tetLt p) i) :=
  Tail.tetModel.coordinates

/-- Lemma 2.2, length coordinates of the octahedron. Near the regular octahedron with unit edges the
twelve edge lengths are coordinates modulo rigid motions, with the same regularity as for the
tetrahedron. -/
theorem lemma_2_2_octahedron :
    ∃ (Ψ : (Tail.Ed Tail.octLt → ℝ) → Fin 3 × Bool → E3) (ε : ℝ), 0 < ε ∧ Ψ 1 = Cells.octQ ∧
      ContDiffAt ℝ 2 Ψ 1 ∧ (∀ᶠ l in 𝓝 1, Tail.len Tail.octLt (Ψ l) = l) ∧
      ∀ p : Fin 3 × Bool → E3, (∀ i, dist (p i) (Cells.octQ i) ≤ ε) →
        ∃ g : E3 ≃ᵢ E3, ∀ i, p i = g (Ψ (Tail.len Tail.octLt p) i) :=
  Tail.octModel.coordinates

/-- Lemma 2.2, rigidity of patches. On a face-connected union of cells within `r` of a site,
two maps near the identity whose edge lengths differ by at most `E` agree up to an isometry and a
vertex error `C * E`. The second map is the changed reference of the paper. The constants depend on
`r` only. -/
theorem lemma_2_2_rigidity (r : ℝ) : ∃ τ > 0, ∃ C > 0, ∀ σ : ℤ → ZMod 3, ∀ x ∈ Geo.Bar σ,
    ∀ 𝒦 : Finset (Finset E3), 𝒦.Nonempty →
    (∀ K ∈ 𝒦, K ∈ Cells.cells (Geo.Bar σ) ∧ (K : Set E3) ⊆ closedBall x r) →
    Cells.FaceConnected 𝒦 → ∀ p q : E3 → E3,
    (∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) y ≤ τ ∧ dist (q y) y ≤ τ) → ∀ E ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 →
      |dist (p y) (p y') - dist (q y) (q y')| ≤ E) →
    ∃ g : E3 ≃ᵢ E3, ∀ K ∈ 𝒦, ∀ y ∈ K, dist (p y) (g (q y)) ≤ C * E :=
  Cells.patch_rigidity r

/-- Lemma 2.2, infinitesimal rigidity. On a patch as in `lemma_2_2_rigidity`, a velocity field along
a map near the identity that changes the squared edge lengths at a rate at most `2 * ρ` is an
infinitesimal rigid motion up to an error `C * ρ`. -/
theorem lemma_2_2_linear_rigidity (r : ℝ) : ∃ τ > 0, ∃ C > 0, ∀ σ : ℤ → ZMod 3, ∀ x ∈ Geo.Bar σ,
    ∀ 𝒦 : Finset (Finset E3), 𝒦.Nonempty →
    (∀ K ∈ 𝒦, K ∈ Cells.cells (Geo.Bar σ) ∧ (K : Set E3) ⊆ closedBall x r) →
    Cells.FaceConnected 𝒦 → ∀ m : E3 → E3, (∀ K ∈ 𝒦, ∀ y ∈ K, dist (m y) y ≤ τ) →
    ∀ (u : E3 → E3), ∀ ρ ≥ 0,
    (∀ K ∈ 𝒦, ∀ y ∈ K, ∀ y' ∈ K, dist y y' = 1 → |⟪m y - m y', u y - u y'⟫_ℝ| ≤ ρ) →
    ∃ S, Cells.Skew S ∧ ∃ t, ∀ K ∈ 𝒦, ∀ y ∈ K, ‖u y - S (m y) - t‖ ≤ C * ρ :=
  Cells.patch_rigidity_linear r

/-- Lemma 2.2, change of the reference. Independent changes of the basal and the sloping contact
length by at most `t ≤ 1/10` move points within `r` of a point `x` by at most `5 r t`. For small
`t` the two rigidity statements therefore apply with this map as `q` or `m`. -/
theorem lemma_2_2_changed_reference {z : ℝ × ℝ} {t r : ℝ} (h1 : |z.1 - 1| ≤ t) (h2 : |z.2 - 1| ≤ t)
    (ht : t ≤ 1 / 10) {x y : E3} (hy : dist y x ≤ r) :
    dist (x + Cells.relax z (y - x)) y ≤ 5 * r * t :=
  Cells.relaxed_reference h1 h2 ht hy

/-- Lemma 2.3, the cells tile space locally. In a chart of radius `r ≥ 6` and tolerance at most
`1/100` the actual cells cover the ball of radius `r - 4`, and different cells meet in a null set.
-/
theorem lemma_2_3_tiling {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3}
    {D : Set E3} (h : Cells.AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) :
    closedBall o (r - 4) ⊆
      (⋃ C ∈ {C ∈ Cells.cells (Geo.Bar σ) | (C : Set E3) ⊆ closedBall o (r - 2)},
        Cells.act φ C) ∧
    ∀ C₁ ∈ Cells.cells (Geo.Bar σ), ∀ C₂ ∈ Cells.cells (Geo.Bar σ),
      (C₁ : Set E3) ⊆ closedBall o (r - 2) → (C₂ : Set E3) ⊆ closedBall o (r - 2) → C₁ ≠ C₂ →
        volume (Cells.act φ C₁ ∩ Cells.act φ C₂) = 0 := by
  refine ⟨Cells.chart_cover h hr hε, fun C₁ h1 C₂ h2 b1 b2 hne => ?_⟩
  refine (Cells.face_to_face (Geo.bar_separated h.adj) h1 h2 hne fun y hy => ?_).2
  rcases hy with hy | hy
  · exact (h.near y (h.cell_subset_dom h1 b1 hy)).2.trans hε
  · exact (h.near y (h.cell_subset_dom h2 b2 hy)).2.trans hε

/-- Lemma 2.3, Voronoi cells. In a chart of radius `r ≥ 6` and tolerance at most `1/100` the Voronoi
cell of a site within `r - 5` of the centre lies in the union of the actual cells at this site. -/
theorem lemma_2_3_voronoi {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3}
    {D : Set E3} (h : Cells.AChart X o r ε σ φ D) (hr : 6 ≤ r) (hε : ε ≤ 1 / 100) {y : E3}
    (hy : y ∈ Geo.Bar σ) (hyo : dist y o ≤ r - 5) :
    Cells.Vor X (φ y) ⊆ ⋃ C ∈ {C ∈ Cells.cells (Geo.Bar σ) | y ∈ C}, Cells.act φ C :=
  Cells.voronoi_in_cells h hr hε hy hyo

/-- Lemma 2.3, partition of a cell. Each actual cell in the interior of a chart of tolerance at most
`1/100` is the union of its
parts in the Voronoi cells of its vertices, and these overlap in null sets. The part of a vertex
consists of the points of the cell for which no other vertex of the cell is nearer. -/
theorem lemma_2_3_partition {X : Set E3} {o : E3} {r ε : ℝ} {σ : ℤ → ZMod 3} {φ : E3 → E3}
    {D : Set E3} (h : Cells.AChart X o r ε σ φ D) (hε : ε ≤ 1 / 100) {C : Finset E3}
    (hC : C ∈ Cells.cells (Geo.Bar σ)) (hCb : (C : Set E3) ⊆ closedBall o (r - 2)) :
    Cells.act φ C = (⋃ i ∈ C, Cells.act φ C ∩ Cells.Vor X (φ i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → volume ((Cells.act φ C ∩ Cells.Vor X (φ i)) ∩
        (Cells.act φ C ∩ Cells.Vor X (φ j))) = 0) ∧
      ∀ i, Cells.act φ C ∩ Cells.Vor X (φ i) =
        {z ∈ Cells.act φ C | ∀ j ∈ C, dist z (φ i) ≤ dist z (φ j)} := by
  have dom := h.cell_subset_dom hC hCb
  have ne : C.Nonempty := by
    rcases hC.2 with ht | ⟨c, ho⟩
    · exact Finset.card_pos.1 (by rw [ht.1]; norm_num)
    · exact Finset.card_pos.1 (by rw [ho.1]; norm_num)
  simp only [Cells.act_inter_vor h hε hC hCb]
  exact ⟨Cells.act_eq_iUnion_share φ ne, fun i hi j hj hij =>
    Cells.volume_share_inter φ hi hj fun e => hij (h.injOn hε (dom hi) (dom hj) e), fun _ => rfl⟩

/-- Lemma 2.3, share of a vertex. If the vertices of a regular cell are moved to within `ε₀` of a
rigid copy, stay distinct, and every edge length differs from one by at most `E`, the part of the
cell nearest to a vertex differs from the equal share of the volume by at most `C * E`. The
statement concerns one cell. By `lemma_2_3_partition` the part nearest to a vertex is its part in
the Voronoi cell. -/
theorem lemma_2_3_share : ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ (K : Finset E3) (ψ : E3 → E3)
    (m : E3 ≃ᵢ E3), (Cells.IsTet K ∨ ∃ c, Cells.IsOctAt c K) → (∀ y ∈ K, dist (ψ y) (m y) ≤ ε₀) →
    (K.image ψ).card = K.card → ∀ E ≥ (0:ℝ),
    (∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → |dist (ψ x) (ψ y) - 1| ≤ E) →
    ∀ x ∈ K, |Patch.sv (K.image ψ) (ψ x) - Regular.vol (K.image ψ) / (K.image ψ).card| ≤ C*E :=
  Patch.cell_share

/-- Lemma 2.3, the ideal volumes and the differentials at the ideal reference. The linear form
`rate q e` is the differential of the length of the edge `e` at a cell with unit edges. The volume
coefficients are `3V/m`, with `V = √2/12`, `m = 6` for the tetrahedron and `V = √2/3`, `m = 12` for
the octahedron. The coefficient of the sum of the three diagonals is `√2/4`. -/
theorem lemma_2_3_differentials :
    (HasFDerivAt (Tail.len Tail.tetLt)
        (ContinuousLinearMap.pi fun e => Tail.rate Cells.tetQ e.1) Cells.tetQ ∧
      HasFDerivAt (Tail.len Tail.octLt)
        (ContinuousLinearMap.pi fun e => Tail.rate Cells.octQ e.1) Cells.octQ) ∧
    (Tail.hullVol Cells.tetQ = √2/12 ∧ Tail.hullVol Cells.octQ = √2/3) ∧
    HasFDerivAt Tail.hullVol ((√2/24) • ∑ e : Tail.Ed Tail.tetLt, Tail.rate Cells.tetQ e.1)
      Cells.tetQ ∧
    HasFDerivAt Tail.hullVol ((√2/12) • ∑ e : Tail.Ed Tail.octLt, Tail.rate Cells.octQ e.1)
      Cells.octQ ∧
    HasFDerivAt (fun p => ∑ i, Tail.diags p i)
      ((√2/4) • ∑ e : Tail.Ed Tail.octLt, Tail.rate Cells.octQ e.1) Cells.octQ :=
  ⟨⟨Tail.tetModel.hasFDerivAt_len, Tail.octModel.hasFDerivAt_len⟩,
    ⟨Tail.hullVol_tetQ, Tail.hullVol_octQ⟩, Tail.hasFDerivAt_hullVol_tet,
    Tail.hasFDerivAt_hullVol_oct, Tail.hasFDerivAt_diags⟩

/-- Lemma 2.4 with formula (G1), long pairs. For spacings within `κ` of one and every `Λ ≥ 1` the
estimates `Paths.LongPairs` hold with constants that depend on `Λ` only: one labelling of the graph
ball of radius `⌈C₂ D⌉` covering both balls of radius `Λ D`, displacements of size `D² E`, and the
length of every long pair at the root to first order in the contact lengths, with an error of size
`D⁶ E²` and coefficients of absolute sum at most `C D²`, supported on the graph ball and invariant
under the space group. The paper has `Λ = 4` and allows every larger constant. The hypothesis is
that every site within `C₁ D` of the root, `D ≥ 1`, has a chart of a fixed tolerance `τ` whose
contact lengths differ from the reference by at most `E ≤ c / D³`. Two labellings whose centres
have the same image differ by one element of the space group. -/
theorem lemma_2_4_long_pairs : ∃ τ κ CS : ℝ, 0 < τ ∧ 0 < κ ∧ 1 ≤ CS ∧
    (∀ Λ ≥ 1, ∃ C₁ C₂ c C : ℝ, 1 < C₂ ∧ C₂ < C₁ ∧ 0 < c ∧ 0 < C ∧
      ∀ q z, Paths.Adz q κ z → Paths.LongPairs q z τ CS Λ C₁ C₂ c C) ∧
    ∀ q z, Paths.Adz q κ z → ∀ (X : Set E3) (E : ℝ) (n : ℕ) (a b : Branch.Ix)
      (Ψ₁ Ψ₂ : Branch.Ix → E3), Paths.IsLab q z X τ E a n Ψ₁ → Paths.IsLab q z X τ E b n Ψ₂ →
        Ψ₁ a = Ψ₂ b → ∃! π : Equiv.Perm Branch.Ix, π ∈ Paths.Sym q ∧ π b = a ∧
          ∀ k ∈ Paths.B q b (n + 1), Ψ₂ k = Ψ₁ (π k) := by
  obtain ⟨τ, κ, CS, CI, hτ, hτ', hκ, hκ', hCS, hCI, hin, hext⟩ := Paths.inputs
  exact ⟨τ, κ, CS, hτ, hκ, hCS,
    fun Λ hΛ => Paths.long_pairs ⟨hτ.le, hτ'⟩ hκ' hCS hCI hin hext hΛ,
    fun q z hz X E n a b Ψ₁ Ψ₂ h1 h2 h => Paths.compat (CS := CS)
      ⟨hz.mono hκ', hτ.le, hτ', hCS, (hin q z hz).1, hext q⟩ h1 h2 h⟩

/-- The remark after Lemma 2.4, for spacings near one and charts of a small fixed tolerance. If
every site in the contact component of a site has a chart without strain, the whole set is a rigid
copy of the pure crystal. -/
theorem lemma_2_4_zero_strain : ∃ τ κ : ℝ, 0 < τ ∧ 0 < κ ∧ ∀ q z, Paths.Adz q κ z →
    ∀ (X : Set E3), ∀ x₀ ∈ X, (∀ n, ∀ y ∈ Paths.XB X x₀ n, Paths.GoodAt q z X τ 0 y) →
      ∃ g : E3 ≃ᵢ E3, X = g '' range (Branch.pt q z) := by
  obtain ⟨τ, κ, CS, CI, hτ, hτ', hκ, hκ', hCS, -, hin, hext⟩ := Paths.inputs
  exact ⟨τ, κ, hτ, hκ, fun q z hz X x₀ hx hG => Paths.zero_strain (CS := CS)
    ⟨hz.mono hκ', hτ.le, hτ', hCS, (hin q z hz).1, hext q⟩ (hin q z hz).2.2 hx hG⟩

end Geometry

/-! ## Section 3: the pure crystals and the pressure parameter

`Branch.Adm b s W A P` says that `W` is one of the normalized interactions of the paper, with its
absolute envelope `A` and its pressure `P`: the two powers with weight `0 ≤ u ≤ u_max`, or the
Gaussian. `Pure.Good b c C₁ m s 1 H z` says that `u ↦ z u` is a branch of minimizers of `H u` in
the closed box of radius `c / s`, with the bounds (3.3) and curvature between `m s²` and `C₁ s²`.
Unless a comment gives a range, `s` is large, depending on the other constants. -/

section PureCrystals
open Branch (Adm T0)

/-- Formula (3.1), first equality. For every interaction of the paper the pressure is given by the
derivatives at the two shortest distances. It is nonnegative and at most of order `s`. -/
theorem formula_3_1_pressure {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) :
    3*(1/√2)*P = -6*deriv W 1 - 3*√2*deriv W √2 ∧ 0 ≤ P ∧ P ≤ (5*b+12)*s :=
  Branch.unit_condition hb hs h

/-- Formula (3.1), the unit of length. For every physical pressure `p ≥ 0` exactly one unit `a > 0`
satisfies the condition, written with `P = p a^(bs+3)` and `u = b a^((b-1)s)`. -/
theorem formula_3_1_unit {b s p : ℝ} (hb : 1 < b) (hs : 0 < s) (hp : 0 ≤ p) : ∃! a : ℝ, 0 < a ∧
    3*(1/√2)*p*a^(b*s+3) = 3*s*(b*(2+√2^(-(b*s))) - b*a^((b-1)*s)*(2+√2^(-s))) :=
  Branch.exists_unique_unit hb hs hp

/-- After formula (3.1). As the weight `u` increases from zero to `u_max`, the physical pressure
decreases continuously from infinity to zero. -/
theorem section_3_1_parameter {b s : ℝ} (hb : 1 < b) (hs : 0 < s) :
    StrictAntiOn (Branch.pOf b s) (Ioc 0 (Branch.umax b s)) ∧
      ContinuousOn (Branch.pOf b s) (Ioc 0 (Branch.umax b s)) ∧
      Tendsto (Branch.pOf b s) (𝓝[>] 0) atTop ∧ Branch.pOf b s (Branch.umax b s) = 0 ∧
      BijOn (Branch.pOf b s) (Ioc 0 (Branch.umax b s)) (Ici 0) :=
  Branch.pOf_bij hb hs

/-- Formula (3.2), the common stress. -/
theorem formula_3_2_balance {b s P : ℝ} {W A : ℝ → ℝ} (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) : deriv W 1 + √2/2*deriv W √2 + 1/√2/2*P = 0 :=
  Branch.balance hb hs h

/-- Formula (3.2) on every stacking. Assume the balance (3.2). If each contact that changes its
length is an edge of two tetrahedra and two octahedra, the first variations of the contacts, the
octahedral diagonals and the volume cancel. The cells are given as finite families of edge sets.
The incidences hold by `lemma_2_1_incidences`, and the coefficients are those of
`lemma_2_3_differentials`. -/
theorem formula_3_2_stackings {Ed Ct : Type*} [DecidableEq Ed] {W1 WR P : ℝ} (E : Finset Ed)
    (Te Oc : Finset Ct) (ed : Ct → Finset Ed) (dl : Ed → ℝ) (h0 : ∀ e ∉ E, dl e = 0)
    (ht : ∀ e ∈ E, (Te.filter (e ∈ ed ·)).card = 2)
    (ho : ∀ e ∈ E, (Oc.filter (e ∈ ed ·)).card = 2) (hb : W1 + √2/2*WR + 1/√2/2*P = 0) :
    W1*∑ e ∈ E, dl e + WR*(√2/4)*∑ C ∈ Oc, ∑ e ∈ ed C, dl e + P*(3*(√2/12)/6*∑ C ∈ Te,
      ∑ e ∈ ed C, dl e + 3*(√2/3)/12*∑ C ∈ Oc, ∑ e ∈ ed C, dl e) = 0 :=
  Branch.balance_stacking E Te Oc ed dl h0 ht ho hb

/-- Formula (3.3), the relaxed crystals. In the closed box of radius `c / s` both enthalpies have
exactly one minimizer. It is interior, its distance from the unit crystal is at most `C B / s`, the
saving is at most `C B²`, and the enthalpy grows at least quadratically around it, by
`Branch.RelaxedAt`. Here `B` is the envelope at `√(8/3)`. The cubic crystal is varied by its scale
only. -/
theorem formula_3_3_relaxed {b : ℝ} (hb : 1 < b) : ∃ c₁ > 0, ∃ C > 0, ∀ c, 0 < c → c ≤ c₁ →
    ∃ s₀ ≥ 5, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
    (∃ z : ℝ × ℝ, Branch.RelaxedAt (Branch.H2 .H W P) (1,1) (c/s) (Branch.kap b*s^2) (C*A T0/s)
      (C*A T0^2) z ∧ Branch.G1 .H W P z = 0 ∧ Branch.G2 .H W P z = 0) ∧
    ∃ z : ℝ, Branch.RelaxedAt (fun x => Branch.H2 .F W P (x,x)) 1 (c/s) (Branch.kap b*s^2)
      (C*A T0/s) (C*A T0^2) z ∧ Branch.G1 .F W P (z,z) + Branch.G2 .F W P (z,z) = 0 :=
  Branch.box_minimizer hb

/-- Formula (3.4), the gap of the two relaxed crystals, for all interactions of the paper. The
relaxed crystals are given by `Tail.Relx`: stationary points near the unit crystal with the bounds
(3.3). -/
theorem formula_3_4_gap {b : ℝ} (hb : 1 < b) (C₀ : ℝ) : ∃ C ≥ 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
    Adm b s W A P → ∀ zF zH, Tail.Relx s W A P C₀ .F (zF,zF) → Tail.Relx s W A P C₀ .H zH →
      |Branch.H2 .F W P (zF,zF) - Branch.H2 .H W P zH + W T0| ≤ C*(A √3 + A T0^2) :=
  Patch.relaxed_gap hb C₀

/-- The two branches of Section 3.2 exist: for some small box and all large `s` both crystals have
branches of box minimizers in the sense of `Pure.Good`, with uniform constants. The statements below
hold for all such branches. -/
theorem section_3_2_branches {b : ℝ} (hb : 1 < b) : ∃ c C m s₀ : ℝ, 0 < c ∧ c ≤ 1/100 ∧ 0 < C ∧
    0 < m ∧ 3 < s₀ ∧ ∀ s ≥ s₀, ∃ zF zH, Pure.Good b c C m s (1:ℝ) (Pure.HF b s) zF ∧
      Pure.Good b c C m s (1:Pure.R2) (Pure.HH b s) zH :=
  Pure.in3 b hb

variable {b c m : ℝ}

/-- Formula (3.5), the derivative of the gap in `u`. It exists on the whole range of `u`, and it is
`(√(8/3))^(-s)` up to a relative error `C θ^s` with `θ = √(8/9)`. -/
theorem formula_3_5_derivative (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zF zH, Pure.Good b c C₁ m s 1 (Pure.HF b s) zF →
      Pure.Good b c C₁ m s 1 (Pure.HH b s) zH → ∀ u ∈ Icc 0 (Pure.umax b s),
        HasDerivWithinAt (fun v => Pure.HF b s v (zF v) - Pure.HH b s v (zH v))
          (Pure.KF s (zF u) - Pure.KH s (zH u)) (Icc 0 (Pure.umax b s)) u ∧
        |Pure.TT^s*(Pure.KF s (zF u) - Pure.KH s (zH u)) - 1| ≤ C*Pure.th^s := by
  obtain ⟨C, s₀, hC, h⟩ := Pure.gap_derivative hb hc hc' hm (Pure.in2 b c hb hc') C₁
  exact ⟨C, s₀, hC, fun s hs zF zH gF gH => (h s hs zF zH gF gH).2.1⟩

/-- The single crossing of Section 3.2. The branches cross at exactly one weight
`u_* = (1 + o(1)) (√(8/3))^(-(b-1)s)`, hence at exactly one positive physical pressure. In physical
units HCP is lower below this pressure and FCC above it, and at the crossing FCC has the smaller
volume. -/
theorem section_3_2_crossing (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zF zH, Pure.Good b c C₁ m s 1 (Pure.HF b s) zF →
      Pure.Good b c C₁ m s 1 (Pure.HH b s) zH →
      ∃ us ∈ Ioo 0 (Pure.umax b s), |us/Pure.lam b s - 1| ≤ C*Pure.th^s ∧
        (∀ u ∈ Icc 0 (Pure.umax b s), (Pure.HF b s u (zF u) < Pure.HH b s u (zH u) ↔ u < us) ∧
          (Pure.HF b s u (zF u) = Pure.HH b s u (zH u) ↔ u = us)) ∧
        0 < Pure.pp b s us ∧
        (∀ p ≥ 0,
          (Pure.physF b s p (Pure.aa b s (Pure.UU b s p)*zF (Pure.UU b s p)) <
            Pure.physH b s p (Pure.aa b s (Pure.UU b s p) • zH (Pure.UU b s p)) ↔
              Pure.pp b s us < p) ∧
          (Pure.physH b s p (Pure.aa b s (Pure.UU b s p) • zH (Pure.UU b s p)) <
            Pure.physF b s p (Pure.aa b s (Pure.UU b s p)*zF (Pure.UU b s p)) ↔
              p < Pure.pp b s us)) ∧
        Pure.volF (Pure.aa b s us*zF us) < Pure.volH (Pure.aa b s us • zH us) := by
  obtain ⟨C, s₀, hC, h⟩ := Pure.physical_crossing hb hc hc' hm (Pure.in2 b c hb hc') C₁
  refine ⟨C, s₀, hC, fun s hs zF zH gF gH => ?_⟩
  obtain ⟨us, hus, near, order, pos, phys, -, drop⟩ := h s hs zF zH gF gH
  exact ⟨us, hus, near, order, pos, fun p hp => ⟨(phys p hp).1, (phys p hp).2.2⟩, drop⟩

/-- The pressure dependence of Section 3.2. Along a branch the derivative of the physical enthalpy
in the pressure is the specific volume. The specific volume decreases strictly and tends to zero as
the pressure tends to infinity. The paper states the last limit for FCC only. -/
theorem section_3_2_volumes (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) {s : ℝ} (hs : 3 < s)
    (hm : 0 < m) {C₁ : ℝ} {zF : ℝ → ℝ} {zH : ℝ → Pure.R2}
    (gF : Pure.Good b c C₁ m s 1 (Pure.HF b s) zF)
    (gH : Pure.Good b c C₁ m s 1 (Pure.HH b s) zH) :
    let yF := fun p => Pure.aa b s (Pure.UU b s p)*zF (Pure.UU b s p)
    let yH := fun p => Pure.aa b s (Pure.UU b s p) • zH (Pure.UU b s p)
    ((∀ p ≥ 0, HasDerivWithinAt (fun q => Pure.physF b s q (yF q)) (Pure.volF (yF p)) (Ici 0) p) ∧
      StrictAntiOn (fun p => Pure.volF (yF p)) (Ici 0) ∧
      Tendsto (fun p => Pure.volF (yF p)) atTop (𝓝 0)) ∧
    (∀ p ≥ 0, HasDerivWithinAt (fun q => Pure.physH b s q (yH q)) (Pure.volH (yH p)) (Ici 0) p) ∧
      StrictAntiOn (fun p => Pure.volH (yH p)) (Ici 0) ∧
      Tendsto (fun p => Pure.volH (yH p)) atTop (𝓝 0) :=
  ⟨⟨(Pure.dh_dp_F hb hc hc' hs hm gF).1, Pure.volume_decreasing_F hb hc hc' hs hm gF⟩,
    (Pure.dh_dp_H hb hc hc' hs hm gH).1, Pure.volume_decreasing_H hb hc hc' hs hm gH⟩

/-- Formula (3.6), the transition pressure. If the two branches have equal enthalpies at the weight
`us s` for all large `s`, the physical pressure of this weight is asymptotic to
`(2bs/v) b^(b/(b-1)) (√(8/3))^(bs+3)` with `v = 1/√2`. By `section_3_2_crossing` it is unique.
The statement concerns the pure crystals alone. In the phase diagram it is the clause `pressure` of
`Main.PhaseDiagram`. -/
theorem formula_3_6_pressure (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) {C₁ : ℝ}
    {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → Pure.R2} {us : ℝ → ℝ}
    (gF : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HF b s) (zF s))
    (gH : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HH b s) (zH s))
    (cross : ∀ᶠ s in atTop, us s ∈ Icc 0 (Pure.umax b s) ∧
      Pure.HF b s (us s) (zF s (us s)) = Pure.HH b s (us s) (zH s (us s))) :
    Tendsto (fun s => Pure.pp b s (us s) /
      (2*b*s/(1/√2) * b^(b/(b-1)) * √(8/3)^(b*s+3))) atTop (𝓝 1) := by
  obtain ⟨C, s₀, -, H⟩ := Pure.crossing hb hc hc' hm (Pure.in2 b c hb hc') C₁
  have near : ∀ᶠ s in atTop, |us s/Pure.lam b s - 1| ≤ C*Pure.th^s ∧ 0 < us s := by
    filter_upwards [gF, gH, cross, eventually_ge_atTop s₀] with s h1 h2 h3 hs
    obtain ⟨u, hu, close, order⟩ := H s hs _ _ h1 h2
    rw [(order (us s) h3.1).2.1 h3.2]
    exact ⟨close, hu.1⟩
  have small : Tendsto (fun s => us s/Pure.lam b s - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' (near.mono fun _ h => h.1) (by simpa using Pure.th_tendsto.const_mul C)
  have ratio : Tendsto (fun s => us s*Pure.TT^((b-1)*s)) atTop (𝓝 1) := by
    have h := small.add_const 1
    rw [zero_add] at h
    refine h.congr fun s => ?_
    rw [sub_add_cancel, Pure.lam, Real.rpow_neg Pure.TT_pos.le, div_inv_eq_mul]
  have hb0 : 0 < b := one_pos.trans hb
  have lim := (Pure.p_asymp hb one_pos (near.mono fun _ h => h.2) ratio).div_const
    ((b/1)^(b/(b-1)))
  rw [div_self (Real.rpow_pos_of_pos (by positivity) _).ne'] at lim
  refine lim.congr fun s => ?_
  rw [div_div, div_one, Pure.TT, one_div, div_inv_eq_mul]
  congr 1
  ring

/-- Formula (3.6), the relative volume jump. If the two branches have equal enthalpies at the weight
`us s` for all large `s`, the relative excess of the HCP volume over the FCC volume in physical
units is asymptotic to `((b-1)/(2b²s)) (√(8/3))^(-bs)` there. The statement concerns the pure
crystals alone. In the phase diagram it is the clause `jump` of `Main.PhaseDiagram`. -/
theorem formula_3_6_jump (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) {C₁ : ℝ}
    {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → Pure.R2} {us : ℝ → ℝ}
    (gF : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HF b s) (zF s))
    (gH : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HH b s) (zH s))
    (cross : ∀ᶠ s in atTop, us s ∈ Icc 0 (Pure.umax b s) ∧
      Pure.HF b s (us s) (zF s (us s)) = Pure.HH b s (us s) (zH s (us s))) :
    let VF := fun s => Pure.volF (Pure.aa b s (us s) * zF s (us s))
    let VH := fun s => Pure.volH (Pure.aa b s (us s) • zH s (us s))
    Tendsto (fun s => (VH s - VF s) / VF s / ((b-1)/(2*b^2*s) * √(8/3)^(-(b*s)))) atTop (𝓝 1) :=
  (Pure.jump hb hc hc' hm (Pure.in2 b c hb hc') (gF.and gH) cross).1

/-- Formula (3.7), the distortion of the relaxed crystals, with `Y = u T^(-s) - b T^(-bs)` and
`T = √(8/3)`. The error is `O(B/s²)` for HCP and exponentially smaller than `B/s` for FCC, where the
paper has `o(B/s)`. The axial ratio is below `T` at pressure zero and above `T` at the crossing. -/
theorem formula_3_7_shape (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zF zH, Pure.Good b c C₁ m s 1 (Pure.HF b s) zF →
      Pure.Good b c C₁ m s 1 (Pure.HH b s) zH →
        (∀ u ∈ Icc 0 (Pure.umax b s),
          ‖zH u - 1 - ((u*Pure.TT^(-s) - b*Pure.TT^(-(b*s)))/(6*s*(b^2-u))) • ((1,-3) : Pure.R2)‖ ≤
            C*Pure.BB b s u/s^2 ∧ |zF u - 1| ≤ C*Pure.th^s*Pure.BB b s u/s) ∧
        Pure.axr (zH (Pure.umax b s)) < Pure.TT ∧
        ∀ us ∈ Icc 0 (Pure.umax b s), Pure.HF b s us (zF us) = Pure.HH b s us (zH us) →
          Pure.TT < Pure.axr (zH us) := by
  obtain ⟨C, s₀, hC, h⟩ := Pure.shape hb hc hc' hm (Pure.in2 b c hb hc') C₁
  refine ⟨C, s₀, hC, fun s hs zF zH gF gH => ?_⟩
  obtain ⟨h1, -, h2, h3⟩ := h s hs zF zH gF gH
  exact ⟨h1, h2, fun us hus e => (h3 us hus e).2.2.2⟩

/-- The derivative of the HCP branch before formula (3.8). Its components have opposite signs for
all weights, and the axial ratio increases strictly with the physical pressure on `[0, ∞)`. -/
theorem section_3_2_axial_ratio (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) (C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zH, Pure.Good b c C₁ m s 1 (Pure.HH b s) zH →
      (∀ u ∈ Icc 0 (Pure.umax b s), ∃ z' : Pure.R2,
        HasDerivWithinAt zH z' (Icc 0 (Pure.umax b s)) u ∧ 0 < z'.1 ∧ z'.2 < 0 ∧
        ‖z' - ((b^2*Pure.TT^(-s) - b*Pure.TT^(-(b*s)))/(6*s*(b^2-u)^2)) • ((1,-3) : Pure.R2)‖ ≤
          C*Pure.TT^(-s)/s^2) ∧
      StrictMonoOn (fun p => Pure.axr (Pure.aa b s (Pure.UU b s p) • zH (Pure.UU b s p)))
        (Ici 0) := by
  obtain ⟨C, s₀, hC, h⟩ := Pure.dzH hb hc hc' hm (Pure.in2 b c hb hc') C₁
  obtain ⟨s₁, h'⟩ := Pure.axial_monotone hb hc hc' hm (Pure.in2 b c hb hc') C₁
  exact ⟨C, max s₀ s₁, hC, fun s hs zH gH => ⟨h s ((le_max_left _ _).trans hs) zH gH,
    h' s ((le_max_right _ _).trans hs) zH gH⟩⟩

/-- Before formula (3.8), the pressure of the ideal axial ratio. The HCP branch has the axial ratio
`√(8/3)` at exactly one weight, which is `b λ` up to a relative error of order `1/s` with
`λ = (√(8/3))^(-(b-1)s)`. Its physical pressure is positive and below the transition pressure, so
the ideal ratio is passed inside the HCP phase. The ratio is smaller at lower and larger at higher
pressures. -/
theorem section_3_2_axial_pressure (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m)
    (C₁ : ℝ) : ∃ C s₀ : ℝ, 0 < C ∧ ∀ s ≥ s₀, ∀ zF zH,
      Pure.Good b c C₁ m s 1 (Pure.HF b s) zF → Pure.Good b c C₁ m s 1 (Pure.HH b s) zH →
      ∀ us ∈ Icc 0 (Pure.umax b s), Pure.HF b s us (zF us) = Pure.HH b s us (zH us) →
      let ratio := fun p => Pure.axr (Pure.aa b s (Pure.UU b s p) • zH (Pure.UU b s p))
      ∃ uax ∈ Ioo us (Pure.umax b s), |uax/Pure.lam b s - b| ≤ C/s ∧
        (∀ u ∈ Icc 0 (Pure.umax b s), Pure.axr (zH u) = √(8/3) ↔ u = uax) ∧
        0 < Pure.pp b s uax ∧ Pure.pp b s uax < Pure.pp b s us ∧
        ∀ p ≥ 0, (ratio p = √(8/3) ↔ p = Pure.pp b s uax) ∧
          (ratio p < √(8/3) ↔ p < Pure.pp b s uax) ∧
          (√(8/3) < ratio p ↔ Pure.pp b s uax < p) := by
  obtain ⟨C, s₀, hC, h⟩ := Pure.axial_crossing hb hc hc' hm (Pure.in2 b c hb hc') C₁
  refine ⟨C, max s₀ 4, hC, fun s hs zF zH gF gH us hus e => ?_⟩
  obtain ⟨uax, hax, near, unique, rest⟩ := h s ((le_max_left _ _).trans hs) zF zH gF gH us hus e
  have hs3 : 3 < s := by linarith [(le_max_right s₀ 4).trans hs]
  exact ⟨uax, hax, near, fun u hu =>
    (Pure.axr_order (gH.adm hc hc' hs3 hu)).2.2.trans (unique u hu), rest⟩

/-- Formula (3.8). If the two branches have equal enthalpies at the weight `us s` and the HCP branch
has the ideal axial ratio `√(8/3)` at the weight `uax s`, for all large `s`, the quotient of the two
physical pressures tends to `b^(-b/(b-1))`. By `section_3_2_crossing` and
`section_3_2_axial_pressure` both weights exist and are unique. The statement concerns the pure
crystals alone. In the phase diagram it is the clause `axialPressure` of `Main.PhaseDiagram`. -/
theorem formula_3_8_axis (hb : 1 < b) (hc : 0 < c) (hc' : c ≤ 1/100) (hm : 0 < m) {C₁ : ℝ}
    {zF : ℝ → ℝ → ℝ} {zH : ℝ → ℝ → Pure.R2} {us uax : ℝ → ℝ}
    (gF : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HF b s) (zF s))
    (gH : ∀ᶠ s in atTop, Pure.Good b c C₁ m s 1 (Pure.HH b s) (zH s))
    (cross : ∀ᶠ s in atTop, us s ∈ Icc 0 (Pure.umax b s) ∧
      Pure.HF b s (us s) (zF s (us s)) = Pure.HH b s (us s) (zH s (us s)))
    (ideal : ∀ᶠ s in atTop, uax s ∈ Icc 0 (Pure.umax b s) ∧
      Pure.axr (zH s (uax s)) = √(8/3)) :
    Tendsto (fun s => Pure.pp b s (uax s) / Pure.pp b s (us s)) atTop (𝓝 (b^(-b/(b-1)))) := by
  have equal : ∀ᶠ s in atTop, uax s ∈ Icc 0 (Pure.umax b s) ∧
      (zH s (uax s)).2 = (zH s (uax s)).1 := by
    filter_upwards [gH, ideal, eventually_gt_atTop 3] with s g h hs
    exact ⟨h.1, (Pure.axr_order (g.adm hc hc' hs h.1)).2.2.1 h.2⟩
  rw [neg_div]
  exact (Pure.p_axis hb hc hc' hm (Pure.in2 b c hb hc') (gF.and gH) cross equal).1

/-- The end of Section 3.2, the gap for the repulsive interactions. If `W` equals its envelope at
`√(8/3)`, as for the pure power and for the Gaussian, the gap is `-(1 + o(1)) B`. -/
theorem section_3_2_repulsive_gap (hb : 1 < b) (C₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ s₀ > 0, ∀ s ≥ s₀,
    ∀ W A P, Adm b s W A P → W T0 = A T0 → ∀ zF zH, Tail.Relx s W A P C₀ .F (zF,zF) →
      Tail.Relx s W A P C₀ .H zH →
        |Branch.H2 .F W P (zF,zF) - Branch.H2 .H W P zH + A T0| ≤ η*A T0 := by
  obtain ⟨C, hC, s₁, p₁, h1⟩ := Patch.relaxed_gap hb C₀
  have e0 : 0 < η/(2*(C+1)) := by positivity
  obtain ⟨s₂, p₂, h2⟩ := Main.envelope_third hb e0
  obtain ⟨s₃, p₃, h3⟩ := Branch.env_small hb (show 1 < T0 by linarith [Regular.T0_lower]) 0 e0
  refine ⟨max s₁ (max s₂ s₃), by positivity, fun s hs W A P h hW zF zH hF hH => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  have g1 := h1 s hs.1 W A P h zF zH hF hH
  have g2 := h2 s hs.2.1 W A P h
  have g3 := h3 s hs.2.2 W A P h
  have hA := Branch.env_pos h Regular.T0_pos
  rw [pow_zero, one_mul] at g3
  rw [hW] at g1
  have g4 : A T0^2 ≤ η/(2*(C+1))*A T0 := by nlinarith
  have g5 : C*(η/(2*(C+1))) ≤ η/2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc _ ≤ C*(A √3 + A T0^2) := g1
    _ ≤ C*(2*(η/(2*(C+1))*A T0)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 2*(C*(η/(2*(C+1))))*A T0 := by ring
    _ ≤ η*A T0 := mul_le_mul_of_nonneg_right (by linarith) hA.le

/-- The end of Section 3.2, the parameter of the Gaussian. After normalization of the relaxed FCC
spacing `z_F(s)` to one the exponential parameter is `s z_F(s)²`. It takes every sufficiently large
value. For these models FCC has the lower enthalpy of the two relaxed crystals. -/
theorem section_3_2_gaussian_parameter : ∃ (box s₀ : ℝ) (M : ℝ → Model), 0 < box ∧ 4 < s₀ ∧
    ContinuousOn (fun s => (M s).zF) (Ici s₀) ∧
    (∀ s ≥ s₀, (M s).s = s ∧ (M s).gaussian = true ∧ (M s).relaxed box ∧ (M s).gF < (M s).gH) ∧
    ∀ y : ℝ, s₀ * (M s₀).zF^2 ≤ y → ∃ s ≥ s₀, s * (M s).zF^2 = y := by
  obtain ⟨box₀, hbox₀, branches⟩ := Main.exists_repulsive true
  obtain ⟨ε₁, hε₁, s₁, fit⟩ := Main.exists_finiteFit
  have valid : (⟨1/200, 1/1000, 4, 9, min ε₁ (1/100), min box₀ (1/2), 1⟩ : Charts).valid :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
      lt_min hε₁ (by norm_num), min_le_right _ _, lt_min hbox₀ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), one_pos⟩
  have boxpos : 0 < min box₀ (1/2) := lt_min hbox₀ (by norm_num)
  obtain ⟨s₀, M, large, cont, all⟩ := branches _ boxpos (min_le_left _ _)
  have shells : ∀ s, max s₀ s₁ ≤ s → Repulsive.Shells true
      ⟨1/200, 1/1000, 4, 9, min ε₁ (1/100), min box₀ (1/2), 1⟩ s (M s) := by
    intro s hs
    obtain ⟨ratio, exp, fam, weight, allowed, relaxed, gap, save⟩ :=
      all s ((le_max_left _ _).trans hs)
    exact ⟨ratio, exp, fam, weight, relaxed, gap, save, (Patches.both valid allowed relaxed
      (fit _ valid (min_le_left _ _) _ allowed (exp.symm ▸ (le_max_right _ _).trans hs)
        relaxed)).2⟩
  have four : 4 < max s₀ s₁ := large.trans_le (le_max_left _ _)
  have cont' := (cont rfl).mono (Ici_subset_Ici.mpr (le_max_left s₀ s₁))
  exact ⟨min box₀ (1/2), max s₀ s₁, M, boxpos, four, cont',
    fun s hs => ⟨(shells s hs).exponent, (shells s hs).type_eq, (shells s hs).relaxed,
      Repulsive.gap (shells s hs) valid (four.trans_le hs)⟩,
    Repulsive.parameterRange valid four cont' shells⟩

/-- Formula (3.9) and estimates in the band `T^(-(b-1)s)/2 ≤ u ≤ 2 T^(-(b-1)s)`. The first clause
is the printed bound, with the constant `18`. The second says `-W(√6) = (1 + o(1)) J`, and the third
`s^k B_-² = o(J)` for the envelope `B_-` at a distance `√(8/3) - ε` with `0 ≤ ε ≤ 1/16`. The paper
allows `ε` to depend on `b`. -/
theorem formula_3_9_band (hb : 1 < b) :
    (∀ s u : ℝ, 0 < s → T0^(-((b-1)*s))/2 ≤ u → u ≤ 2*T0^(-((b-1)*s)) →
      Branch.Apow b s u T0^2 ≤ 18*(√6/T0^(b+1))^s*Branch.Apow b s u √6) ∧ √6/T0^(b+1) < 1 ∧
    ∀ (k : ℕ), ∀ η > (0:ℝ), ∃ s₀ > 0, ∀ s ≥ s₀, ∀ ε ∈ Icc (0:ℝ) (1/16), ∀ u : ℝ,
      T0^(-((b-1)*s))/2 ≤ u → u ≤ 2*T0^(-((b-1)*s)) →
        |Branch.Wpow b s u √6 + Branch.Apow b s u √6| ≤ η*Branch.Apow b s u √6 ∧
        s^k*Branch.Apow b s u (T0-ε)^2 ≤ η*Branch.Apow b s u √6 :=
  ⟨fun _ _ hs h1 h2 => Regular.band_sq_center hb hs h1 h2, Regular.band_base_lt_one hb,
    fun k _ hη => Regular.band_small hb k hη⟩

/-- Section 3.3 off the band. A number `Δ` that satisfies (3.4) is at least a quarter of `B` in
absolute value, for the powers off the band and for the Gaussian. The envelope at `√6` and
`s^k B_-²` are `o(B)` for all interactions. -/
theorem section_3_3_off_band (hb : 1 < b) (C : ℝ) :
    (∃ s₀ > 0, ∀ s ≥ s₀,
      (∀ u Δ : ℝ, 0 ≤ u → u ≤ Branch.umax b s →
        (u ≤ T0^(-((b-1)*s))/2 ∨ 2*T0^(-((b-1)*s)) ≤ u) →
        |Δ + Branch.Wpow b s u T0| ≤ C*(Branch.Apow b s u √3 + Branch.Apow b s u T0^2) →
          Branch.Apow b s u T0/4 ≤ |Δ|) ∧
      ∀ Δ : ℝ, |Δ + Branch.Wg s T0| ≤ C*(Branch.Wg s √3 + Branch.Wg s T0^2) →
        Branch.Wg s T0/4 ≤ |Δ|) ∧
    ∀ (k : ℕ), ∀ η > (0:ℝ), ∃ s₀ > 0, ∀ s ≥ s₀, ∀ ε ∈ Icc (0:ℝ) (1/16), ∀ W A P,
      Adm b s W A P → A √6 ≤ η*A T0 ∧ s^k*A (T0-ε)^2 ≤ η*A T0 :=
  ⟨Regular.off_band_gap hb C, fun k _ hη => Regular.off_band_small hb k hη⟩

/-- Formula (3.10), coercivity of the nearest contacts for small changes of the length, at every
reference length `ℓ` with `|ℓ - 1| ≤ C B / s`. -/
theorem formula_3_10_tangent {K : ℝ} (hb : 1 < b) (hK : 0 < K) : ∃ δ > 0, ∀ C ≥ 0, ∃ s₀ > 0,
    ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ ℓ d : ℝ, |ℓ - 1| ≤ C*A T0/s → |d| ≤ δ →
      K*(1+P)*d^2 ≤ W (ℓ+d) - W ℓ - deriv W ℓ*d :=
  Regular.coercive hb hK

end PureCrystals

/-! ## Section 4: selection among stackings and control of the regular energy

`Tail.Cfg Λ Z G D r ε` is a configuration `Z` with separation at least `0.99`, a regular part `G`
with a chart of radius `r` and tolerance `ε` at each site, and representatives `D` modulo the group
of periods `Λ`. The trivial group gives the finite configurations. The exceptional part `I` is
`Z \ G`. Unless a comment gives a range, `s` is large, depending on the other constants. -/

section RegularEnergy
open Branch (Adm T0)
open Regular Tail Patch

/-- Proposition 4.1, formula (4.2). The left side of the inequality is the right side of (4.2) with
the terms in the printed order, `c = 1/12` and `J = A(√6)`. The number `η` stands for the `o(1)` at
`|I|`: for every `η > 0` the bound holds for all large `s`, uniformly in the interaction, the
pressure and the configuration. `zF` and `zH` are the minimizers in the closed box of radius
`c / s`, and `gType` is `g_{q_x}`. `Mcount`, `Qct` and `Qext` are the numbers `M`, `Q` and `Q_ext`,
and `Res` is the residual (4.1). The collar `L₀ ≥ 1` of the reference lengths is arbitrary. -/
theorem prop_4_1 {b : ℝ} (hb : 1 < b) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ c₁ > 0, ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ c, 0 < c → c ≤ c₁ → ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀,
      ∀ W A P, Adm b s W A P →
        ∀ zF ∈ closedBall (1:ℝ) (c/s),
          IsMinOn (fun x => Branch.H2 .F W P (x,x)) (closedBall 1 (c/s)) zF →
        ∀ zH ∈ closedBall ((1,1) : ℝ × ℝ) (c/s),
          IsMinOn (Branch.H2 .H W P) (closedBall (1,1) (c/s)) zH →
        ∀ Λ Z G D, Cfg Λ Z G D r ε →
          let g := min (Branch.H2 .F W P (zF,zF)) (Branch.H2 .H W P zH)
          (D.filter (· ∈ G)).card*(g - H0 W P)
              + 1/2*∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - g) + 1/12*A √6*Mcount Z G D
              + (1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D - η*(D.filter (· ∉ G)).card
            ≤ ∑ x ∈ D with x ∈ G, Res W P Z x :=
  residual_wall_min hb hL

/-- Proposition 4.1 for the residuals (4.1), before the wall term is compared with the bulk gap. The
wall coefficient is `-(W(√6)/6 + loss)`. Either it is at least `J/12`, or the gap of the crystals
is so large that half the bulk gap of the sites of the losing type pays for the difference. The
comparison is carried out in `prop_4_1_cut`. `Mcount`, `Qct` and `Qext` are the numbers `M`, `Q` and
`Q_ext` of the paper. -/
theorem prop_4_1_regular_energy {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ loss ≥ 0, (W √6/6 + loss ≤ -A √6/12 ∨
            24*(W √6/6 + loss + A √6/12) ≤ |Branch.H2 .F W P (zF,zF) - Branch.H2 .H W P zH|) ∧
          ∀ Λ Z G D, Cfg Λ Z G D r ε →
            ∑ x ∈ D with x ∈ G, (gType W P Z zF zH x - H0 W P) + (1+P)*Qct Z G L₀ zF zH D
                - (W √6/6 + loss)*Mcount Z G D - C*P*Qext Z G D - η*(D.filter (· ∉ G)).card
              ≤ ∑ x ∈ D with x ∈ G, Res W P Z x :=
  residual_bound hb C₀ hL

/-- Proposition 4.1 in the form (4.2) for the regular part of a cut, with the wall term `J M / 12`.
Differences from the paper: the left side of (4.2) is replaced by the energy and the pressure times
the volume of the ordinary Voronoi cells of the regular sites, and the strain of the edges between
exceptional sites is bounded by the boundary term. All sites near a regular site must have twelve
neighbours. -/
theorem prop_4_1_cut {b box₀ ε₀ : ℝ} (hb : 1 < b) (hbox₀ : 0 < box₀) (hε₀ : 0 < ε₀) :
    ∃ L collar ε box δ₁ B : ℝ, 4 ≤ L ∧ L + 5 ≤ collar ∧ 0 < ε ∧ ε ≤ 1/100 ∧ 0 < box ∧ box < 1 ∧
      ε ≤ ε₀ ∧ box ≤ box₀ ∧ 0 < δ₁ ∧ 0 < B ∧
      ∀ C : Charts, C.valid → C.L = L → C.collar = collar → C.ε = ε → C.box = box → C.δ ≤ δ₁ →
        ∀ c : ℝ, 0 < c → ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed →
          A.relaxed C.box → ∀ (X : Periodic) (K : Cut), K.valid C X → Defect.Collared K C →
            K.regular.card*A.best + K.gaps A/2 + A.J/12*K.M + (1+A.P)*K.Q C A
                - A.P*B*K.boundary C - c*K.bad ≤
              K.regularEnergy A + A.P*K.regularVolume := by
  obtain ⟨L, collar, ε, box, δ₁, B, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, main⟩ :=
    regular_patch hb hbox₀ hε₀
  refine ⟨L, collar, ε, box, δ₁, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun C valid e1 e2 e3 e4 e5 c hc => ?_⟩
  filter_upwards [main C valid e1 e2 e3 e4 e5 c hc] with s hs A eb es ha hr X K hv col
  obtain ⟨loss, -, split, bound⟩ := hs A eb es ha hr
  have h := bound X K hv col
  have charge := Edge.charge hv A
  have wall : A.J/12*K.M + K.gaps A/2 ≤ K.gaps A - (A.W √6/6 + loss)*K.M := by
    rcases split with sp | sp
    · nlinarith [mul_le_mul_of_nonneg_right sp (Cut.M_nonneg K), Cut.gap_nonneg K A]
    · nlinarith [mul_le_mul_of_nonneg_right sp (Cut.M_nonneg K)]
  linarith

/-- The ideal site sum before formula (4.3). In every stacking the truncated site sum depends on the
word only through the types `f` and the second-order types `h` of the layers. -/
theorem section_4_1_site_sum {a : ℤ → ℤ} (ha : IsWord a) (W : ℝ → ℝ) (i : Branch.Ix) :
    Sid W a i = SH W + D2 W*(fw a i.2.2 + Lw (fw a) i.2.2/6)
      + W √6*(hw a i.2.2 + Lw (hw a) i.2.2/3) ∧ SF W = SH W + D2 W + W √6 :=
  ⟨ideal_sum ha W i, SF_eq W⟩

/-- Formula (4.3), count of the contacts between regular sites of different type. The constant of
the error `O(B |I|)` is `600`. The charts at different sites need no common layer axis. -/
theorem formula_4_3_stacking {Λ : AddSubgroup Branch.E3} {Z G : Set Branch.E3}
    {D : Finset Branch.E3} {a : Branch.E3 → ℤ → ℤ} {φ : Branch.E3 → Branch.Ix → Branch.E3}
    {b s P : ℝ} {W A : ℝ → ℝ} (hZ : Z.Pairwise fun x y => 0.99 ≤ dist x y) (hR : Regular.Reps Λ Z D)
    (hG : G ⊆ Z) (hGi : ∀ l ∈ Λ, ∀ x ∈ G, l + x ∈ G)
    (hc : ∀ x ∈ G, Regular.Chart Z x 5 (1/50) (a x) (φ x)) (hb : 1 < b) (hs : 0 < s)
    (h : Adm b s W A P) :
    |∑ x ∈ D with x ∈ G, (Sid W (a x) 0 - (if isH Z x then SH W else SF W))
      + W √6*Mcount Z G D/6| ≤ 600*A T0*(D.filter (· ∉ G)).card :=
  stacking_identity hZ hR hG hGi hc hb hs h

/-- Formula (4.4). In a pure crystal with spacings in the box, the near part `r0` and the dyadic
pieces `rD` of the residual add up to the enthalpy minus `H₀`. The cutoff width of the library is
`η₀ = 1/50`. -/
theorem formula_4_4_value {b s P : ℝ} {W A : ℝ → ℝ} {q : Branch.Cr} {z : ℝ × ℝ} (hb : 1 < b)
    (hs : 125 ≤ s) (h : Adm b s W A P) (hz : z ∈ Branch.box b s) :
    HasSum (fun n => rD W q z n) (Branch.H2 q W P z - (6*W 1 + 3*W √2 + P/√2) - r0 W P q z) :=
  pure_split hb hs h hz

/-- Formula (4.5). At the relaxed crystal the near part is the ideal site sum up to `O(B²)`. -/
theorem formula_4_5_constant {b : ℝ} (hb : 1 < b) (C₀ : ℝ) : ∃ C > 0, ∃ s₀ > 0, ∀ s ≥ s₀,
    ∀ W A P, Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      z ∈ Branch.box b s ∧ |r0 W P q z - Sid W (Branch.off q) 0| ≤ C*A T0^2 :=
  r0_near_S hb C₀

/-- Formula (4.6). The weighted sums of the sizes `m_D` of the dyadic pieces are `o(J)`. -/
theorem formula_4_6_tail {b : ℝ} (hb : 1 < b) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      Summable (fun n => dy n^k*mD A s n) ∧ ∑' n, dy n^k*mD A s n ≤ η*A √6 :=
  tail_small hb k hη

/-- Formula (4.7), first estimate, for all spacings near one. The second one is the bound in the
clauses `Variation` of `formula_4_9_far`. -/
theorem formula_4_7_value {b : ℝ} (hb : 1 < b) : ∃ C > 0, ∀ s ≥ 1, ∀ W A P, Adm b s W A P →
    ∀ (q : Branch.Cr) (n : ℕ) (z : ℝ × ℝ), ‖z - (1,1)‖ < 1/1000 →
      |rD W q z n| ≤ C*dy n^3*mD A s n := by
  obtain ⟨C, hC, h⟩ := rD_bounds hb
  exact ⟨C, hC, fun s hs W A P adm q n z hz => (h s hs W A P adm q n z hz).1⟩

/-- Formula (4.8), cancellation. At a relaxed crystal the total coefficients of the near part and
of all dyadic pieces add up to zero on every contact. It holds for every choice of coefficients that
represent the first variations. -/
theorem formula_4_8_cancel {b : ℝ} (hb : 1 < b) (C₀ : ℝ) :
    ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P → ∀ q z, Relx s W A P C₀ q z →
      ∀ (m₀ : ℕ) (K₀ : ℝ) (a₀ : Branch.Ix → Branch.Ix → Branch.Ix → ℝ) (m : ℕ → ℕ) (K : ℕ → ℝ)
        (a : ℕ → Branch.Ix → Branch.Ix → Branch.Ix → ℝ),
        Variation q z m₀ K₀ (r0 W P q) a₀ →
        (∀ n, Variation q z (m n) (K n) (fun y => rD W q y n) (a n)) →
        ∀ k l, Paths.dsq3 q k l = 3 →
          HasSum (fun n => alph q (m n) (a n) k l) (-alph q m₀ a₀ k l) :=
  cancel hb C₀

/-- Formula (4.9), the tail at the regular sites. Up to the linear terms of the contacts it is the
tail of the pure crystals, with an error `o(J)(|I| + M + Q)`. The clauses `Variation` contain the
second estimate (4.7). -/
theorem formula_4_9_far {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ ε > 0, ∃ C₂ > 0, ∃ K : ℝ, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P, Adm b s W A P →
      ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ a : ℕ → Branch.Cr → Branch.Ix → Branch.Ix → Branch.Ix → ℝ,
          (∀ n, Variation .F (zF,zF) ⌈C₂*dy n⌉₊ (K*dy n^5*mD A s n) (fun y => rD W .F y n)
            (a n .F)) ∧
          (∀ n, Variation .H zH ⌈C₂*dy n⌉₊ (K*dy n^5*mD A s n) (fun y => rD W .H y n)
            (a n .H)) ∧
          ∀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε →
            |∑ x ∈ D with x ∈ G, ∑' n, (RV (WD W n) Z x - atType Z zF zH (fun q z => rD W q z n) x)
              - ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
                  ∑' n, assigned Z G L₀ ⌈C₂*dy n⌉₊ (a n) y y' * dd Z G L₀ zF zH y y' else 0)|
            ≤ η*A √6*((D.filter (· ∉ G)).card + Mcount Z G D + Qct Z G L₀ zF zH D) :=
  tail_sum hb C₀ hL

/-- Formula (4.10), the near part at the regular sites. The width of the shell in `σ = s² B_-²` is
`1/16`. -/
theorem formula_4_10_near {b : ℝ} (hb : 1 < b) (C₀ : ℝ) {L₀ : ℝ} (hL : 1 ≤ L₀) :
    ∃ ε > 0, ε ≤ 1/100 ∧ ∃ m₀ : ℕ, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Adm b s W A P → ∀ zF zH, Relx s W A P C₀ .F (zF,zF) → Relx s W A P C₀ .H zH →
        ∃ a₀ : Branch.Cr → Branch.Ix → Branch.Ix → Branch.Ix → ℝ,
          Variation .F (zF,zF) m₀ (C*s*A T0) (r0 W P .F) (a₀ .F) ∧
          Variation .H zH m₀ (C*s*A T0) (r0 W P .H) (a₀ .H) ∧
          ∀ Λ Z G D r, 6 ≤ r → Cfg Λ Z G D r ε →
            ∀ (a : Branch.E3 → ℤ → ℤ) (φ : Branch.E3 → Branch.Ix → Branch.E3),
              (∀ x ∈ G, Regular.Chart Z x r ε (a x) (φ x)) →
              ∑ y ∈ D, ∑ᶠ y', (if tG Z G y y' then
                  assigned Z G L₀ m₀ a₀ y y' * dd Z G L₀ zF zH y y' else 0)
                + 2*(1+P)*Qct Z G L₀ zF zH D - C*P*Qext Z G D - η*(D.filter (· ∉ G)).card
                - C*sig A s*Mcount Z G D
              ≤ ∑ x ∈ D with x ∈ G, (Res0 W P Z x - atType Z zF zH (r0 W P) x
                  - Sid W (a x) 0 + (if isH Z x then Sid W (Branch.off .H) 0
                    else Sid W (Branch.off .F) 0)) :=
  near_sum hb C₀ hL

end RegularEnergy

/-! ## Section 5: the volume cost of defects

`Λ` is a packing with unit separation in the units of the paper. `Hales.Saturated (Hales.double Λ)`
says that the packing with doubled lengths is saturated in the sense of the source, so that every
point of space has distance less than one from `Λ`. All statements of this section assume it, except
the definition of the weights and the periodicity. -/

section VolumeCost
open Hales Volume

/-- Proposition 5.1, the localized volume bound. The coefficient `B` of the boundary term is the
arbitrary `K₀` of the paper. Differences: the regular sites carry their ordinary Voronoi volumes
instead of the equal shares `V_i`; the boundary term counts contacts within the distance `C.L` of
both parts; `Z` is given with the set from which it was pruned, with all periods at least ten; and
the statement holds for one choice of `δ` and `η`, not for all sufficiently small `η`. The clauses
`𝒟 ⊆ I` and `#I ≤ C #𝒟` are part of `K.valid`. -/
theorem prop_5_1_localized_volume (score : Defect.ScoreFacts) (contact : Defect.ContactFacts)
    {L collar ε box δ₁ B : ℝ} (hL : 4 ≤ L) (hcollar : L + 5 ≤ collar) (hε : 0 < ε)
    (hε' : ε ≤ 1/100) (hbox : 0 < box) (hbox' : box < 1) (hδ : 0 < δ₁) (hB : 0 < B) :
    ∃ C : Charts, C.valid ∧ C.L = L ∧ C.collar = collar ∧ C.ε = ε ∧ C.box = box ∧ C.δ ≤ δ₁ ∧
      ∃ d > 0, ∀ X Y Z : Periodic, Defect.Pruned X Y Z C.η 10 → ∃ K : Cut, K.Y = Y ∧ K.Z = Z ∧
        K.valid C X ∧
        K.regularVolume + vCell*K.bad + d*K.bad + B*K.boundary C ≤ K.Y.cellVolume :=
  Defect.volume_cut score contact hL hcollar hε hε' hbox hbox' hδ hB

/-- Formula (5.2), definition of the weights and the relation to the score `σ` of the source. -/
theorem formula_5_2_weights (Λ : Set Point) (i : Point) :
    weight Λ i = cellVolume Λ i + ∑ᶠ S ∈ simplices Λ i, share Λ S i - 1/√2 ∧
      weight Λ i = (8*pt - packingScore (double Λ) ((2:ℝ) • i))/(32*δoct) :=
  ⟨rfl, weight_eq Λ i⟩

/-- Formula (5.2), first assertion: the weights are nonnegative. -/
theorem formula_5_2_nonneg (bound : ScoreBound) {Λ : Set Point} (sat : Saturated (double Λ)) :
    ∀ i ∈ Λ, 0 ≤ weight Λ i :=
  fun _ hi => weight_nonneg bound scoreLocal sat hi

/-- Formula (5.2), second assertion: the transfers of a simplex add up to zero. The paper cites
this. Here it is proved. -/
theorem formula_5_2_balance {Λ : Set Point} (sat : Saturated (double Λ)) :
    ∀ S, QSystem (double Λ) S → ∑ x ∈ S, share Λ S ((2:ℝ)⁻¹ • x) = 0 :=
  fun _ hS => share_balance transferBalance sat hS

/-- The gap after formula (5.2). The weights of all sites with fewer than twelve other sites within
`1 + δ` have a common positive lower bound. -/
theorem section_5_1_gap (bound : ScoreBound) (equality : ScoreEquality)
    (continuity : ScoreContinuous) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ Λ : Set Point, Saturated (double Λ) → ∀ i ∈ Λ,
      {j | j ∈ Λ ∧ j ≠ i ∧ dist j i ≤ 1 + δ}.ncard < 12 → c ≤ weight Λ i :=
  weight_gap bound equality continuity scoreLocal hδ

/-- Formula (5.3). On an accurate patch the weight of a site is at least a constant times the total
excess length of its contacts. -/
theorem formula_5_3_radial (regions : RegionSum) (quad : QuadBound) (inside : SimplexCells) :
    ∃ r ε c : ℝ, 0 < r ∧ 0 < ε ∧ 0 < c ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      c * ∑ᶠ j ∈ spokes Λ i, (dist j i - 1) ≤ weight Λ i :=
  radial_bound solidAngle transferBalance regions quad inside

/-- Item 1 before Lemma 5.2. On an accurate patch every transfer is at most a constant times the
total excess length of the contacts of the patch. -/
theorem section_5_1_transfers (quarter : QuarterBound) :
    ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ S ∈ simplices Λ i, |share Λ S i| ≤ C * excess Λ i r :=
  share_bound solidAngle transferBalance quarter

/-- Item 2 before Lemma 5.2. On an accurate patch the volume of the ordinary cell of `i` that is
assigned to another site is at most a constant times the total excess length. The paper bounds the
sum over all other sites. -/
theorem section_5_1_reassigned :
    ∃ r ε C : ℝ, 0 < r ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i r ε →
      ∀ h ∈ Λ, h ≠ i → reassigned Λ i h ≤ C * excess Λ i r :=
  reassigned_bound

/-- Lemma 5.2, the balance. The numbers `flux Λ i h` are antisymmetric and vanish beyond distance
three, and the ordinary cell of `i` has volume `v + w_i` minus their sum. The weights are the
original ones, without averaging. -/
theorem lemma_5_2_balance {Λ : Set Point} (sat : Saturated (double Λ)) :
    (∀ i ∈ Λ, volume.real (ordinary Λ i) = 1/√2 + weight Λ i - ∑ᶠ h ∈ Λ, flux Λ i h) ∧
      (∀ i h, flux Λ i h = -flux Λ h i) ∧ ∀ i h, 3 < dist i h → flux Λ i h = 0 :=
  ⟨fun _ hi => flux_balance sat transferBalance hi, flux_antisymm Λ,
    fun _ _ far => flux_range sat far⟩

/-- Lemma 5.2. The weights are bounded above and the numbers `flux Λ i h` are bounded, uniformly in
the packing. -/
theorem lemma_5_2_bounded : ∃ W : ℝ, ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ,
    weight Λ i ≤ W ∧ ∀ h ∈ Λ, |flux Λ i h| ≤ W :=
  Volume.bounded

/-- Lemma 5.2, periodicity. The weights and the numbers `flux Λ i h` do not change under a
translation that preserves the packing. -/
theorem lemma_5_2_periodic {Λ : Set Point} {a : Point} (period : (· + a) '' Λ = Λ) (i h : Point) :
    weight Λ (i + a) = weight Λ i ∧ flux Λ (i + a) (h + a) = flux Λ i h := by
  have moved := translate Λ a i h
  rw [period] at moved
  exact ⟨moved.1, moved.2.1⟩

/-- Lemma 5.2 with formula (5.4). If the ball of radius `ρ` about `i` is an accurate patch, the
absolute sum of the numbers `flux Λ i h` is at most a constant times the sum of the weights in this
ball. The packing is saturated, so added sites are sites of the packing. -/
theorem lemma_5_2_flux (bound : ScoreBound) (regions : RegionSum) (quad : QuadBound)
    (inside : SimplexCells) (quarter : QuarterBound) :
    ∃ ρ ε C : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ Λ, Saturated (double Λ) → ∀ i ∈ Λ, accurate Λ i ρ ε →
      ∑ᶠ h ∈ Λ, |flux Λ i h| ≤ C * ∑ᶠ z ∈ {z | z ∈ Λ ∧ dist z i ≤ ρ}, weight Λ z :=
  flux_bound bound scoreLocal solidAngle transferBalance regions quad inside quarter

end VolumeCost

/-! ## Section 6: steps of the proof of Theorem 6.1

In this section `s` is large, depending on the other constants. -/

/-- Section 6, pruning. Every periodic set has a maximal periodic subset with separation at least
`1/(1+η)`, after enlarging the period. Removing the other sites lowers the energy by at least
`H₀ + 3c(1+P)` for each removed site, for every `0 ≤ c ≤ 1`. -/
theorem section_6_pruning {b η R : ℝ} (hb : 1 < b) (hη : 0 < η) (hη' : η < 1/100) :
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed → ∀ X : Periodic,
      ∃ Y Z : Periodic, Defect.Pruned X Y Z η R ∧ ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        ((Y.n : ℝ) - Z.n)*(A.ref + 3*c*(1+A.P)) ≤ Y.total A.W - Z.total A.W :=
  Defect.prune hb hη hη'

/-- Section 6, regular sites. The residuals plus `H₀` for each regular site are at most the energy
plus the pressure times the volume of the ordinary Voronoi cells of these sites, up to a boundary
term and a small amount for each exceptional site. The linear terms cancel by (3.2). -/
theorem section_6_regular_sites {b : ℝ} (hb : 1 < b) :
    ∃ r ≥ (6:ℝ), ∃ ε > 0, ∃ C > 0, ∀ η > 0, ∃ s₀ > 0, ∀ s ≥ s₀, ∀ W A P,
      Branch.Adm b s W A P → ∀ Λ Z G D, Tail.Cfg Λ Z G D r ε →
        ∑ x ∈ D with x ∈ G, (Regular.Res W P Z x + Patch.H0 W P) - C*P*Regular.Bdry Z G 4 D
            - η*(D.filter (· ∉ G)).card
          ≤ ∑ x ∈ D with x ∈ G, (1/2*∑' y : {y // y ∈ Z ∧ y ≠ x}, W (dist x y)
              + P*volume.real (Cells.Vor Z x)) :=
  Patch.energy_identity hb

/-- Formula (6.2). Take the energy of the exceptional sites, the pressure times the volume `v` for
each of them, and the volume surplus `c₂` for each of the `n` deficient sites, and subtract `H₀` at
each exceptional site. Up to a small amount for each exceptional site this is at least `c₂ P n` plus
half the balance of present and missing contacts. The bound holds for every `c₂`. -/
theorem formula_6_2_exceptional {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (C : Charts) (valid : C.valid) :
    ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s → A.allowed → ∀ (X : Periodic) (K : Cut),
      K.valid C X → ∀ c₂ : ℝ,
        c₂*A.P*K.deficient.card + 1/2*∑ x ∈ K.exceptional,
              (∑ y ∈ K.nbr x, (A.W (dist x y) - A.W 1) - (12 - (K.nbr x).card)*A.W 1) - c*K.bad ≤
          K.exceptionalEnergy A + A.P*(vCell*K.bad + c₂*K.deficient.card) - K.bad*A.ref := by
  obtain ⟨_, -, -, scal⟩ := Defect.scalars hb one_pos
  filter_upwards [scal (min (c/2) 1) (by positivity) (min_le_right _ _),
    Defect.remainder_small hb (half_pos hc) C valid] with s hs htail A eb es ha X K hv c₂
  have second := (hs A eb es ha).1.trans (min_le_left _ _)
  have site : ∀ x ∈ K.exceptional, 1/2*(∑ y ∈ K.nbr x, (A.W (dist x y) - A.W 1)
      - (12 - (K.nbr x).card)*A.W 1) + (A.ref - A.P*vCell - c) ≤ pointedEnergy A.W K.Z.sites x := by
    intro x hx
    have tail := htail A eb es ha X K hv x hx
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold Model.ref
    linarith
  have total := Finset.sum_le_sum site
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at total
  unfold Cut.bad Cut.exceptionalEnergy
  linarith

/-- Section 6, exceptional sites, after formula (6.2). Up to a pressure `p₀` the missing
contacts pay for all exceptional sites. Above `p₀` the energy may lose half of the volume surplus
`d` times the pressure. The threshold `p₀` depends on `b` and `d` only. -/
theorem section_6_exceptional_sites {b d : ℝ} (hb : 1 < b) (hd : 0 < d) : ∃ p₀ ≥ (1:ℝ),
    ∀ C : Charts, C.valid → ∃ c > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ A : Model, A.b = b → A.s = s →
      A.allowed → ∀ (X : Periodic) (K : Cut), K.valid C X →
        (A.P ≤ p₀ → K.bad*(A.ref + 4*c*(1+A.P)) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad) ∧
        (p₀ < A.P → K.bad*(A.ref - d*A.P/2) ≤ K.exceptionalEnergy A + A.P*vCell*K.bad) := by
  obtain ⟨p₀, hp, thr, scal⟩ := Defect.scalars hb hd
  refine ⟨p₀, hp, fun C valid => ?_⟩
  have count : 0 < C.count := valid.2.2.2.2.2.2.2.2.2.2
  obtain ⟨g, gpos, hg⟩ : ∃ g > 0, g = 16*(1+p₀)*C.count := ⟨_, by positivity, rfl⟩
  have hb0 : 0 < b - 1 := sub_pos.mpr hb
  obtain ⟨c, cpos, c₁, c₂, c₃⟩ : ∃ c > 0, c ≤ 1/12 ∧ c ≤ d/12 ∧ c*(g+1) ≤ b - 1 :=
    ⟨min (min (1/12) (d/12)) ((b-1)/(g+1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩
  refine ⟨c, cpos, ?_⟩
  have sc : Scales c d 1 p₀ := ⟨cpos, c₁, hp, by linarith only [c₂], one_pos⟩
  filter_upwards [scal c cpos (by linarith only [c₁]), Defect.remainder_small hb cpos C valid]
    with s hs htail A eb es ha X K hv
  obtain ⟨second, -, low⟩ := hs A eb es ha
  have well : Exceptional.gain C c p₀ + c/6 ≤ A.b - 1 := by
    have e : Exceptional.gain C c p₀ = c*g := by rw [hg, Exceptional.gain]; ring
    rw [eb, e]
    linarith only [c₃, cpos]
  have tail := htail A eb es ha X K hv
  exact ⟨fun h => Exceptional.lowPressure hv sc ha (low h).1 (low h).2 well second tail h,
    Exceptional.largePressure ha sc second (by rw [eb]; linarith only [thr, c₁]) hv tail⟩

/-- Section 6, the case of equality. For small chart tolerance and large `s`, a cut without deleted
and exceptional sites, without contacts between the types and without strain belongs to a rigid
copy of one of the two relaxed crystals. -/
theorem section_6_equality : ∃ ε₀ > 0, ∃ s₀ : ℝ, ∀ C : Charts, C.valid → C.ε ≤ ε₀ →
    ∀ A : Model, A.allowed → s₀ ≤ A.s → A.relaxed C.box → ∀ (U : Periodic) (K : Cut),
      K.valid C U → K.m = 0 → K.bad = 0 → K.M = 0 → K.Q C A = 0 →
        congruent U.sites (hcp A.z₁ (Model.layer A.z₁ A.z₂)) ∨ congruent U.sites (fcc A.zF) := by
  obtain ⟨ε₀, pos, s₀, fit⟩ := Main.exists_finiteFit
  exact ⟨ε₀, pos, s₀, fun C hc hε A ha hs hr =>
    (Patches.both hc ha hr (fit C hc hε A ha hs hr)).1⟩

/-! ## Section 7: free boundaries, prescribed densities and phase fractions -/

/-- Section 7.1, the free minimum. For every `N` the minimum energy of `N` distinct points in space
is attained. -/
theorem section_7_1_minimum {b s : ℝ} (hb : 1 < b) (hs : 0 < s) (n : ℕ) :
    IsLeast (freeValues (lj b s) n) (freeMin (lj b s) n) :=
  ⟨FreeBounds.freeMinimum hb hs n, fun _ he => csInf_le (FreeBounds.feasible hb n).2 he⟩

/-- Section 7.1, number of deficient sites. Let `S` be a finite part of a set `U`, separated by at
least `1/2` and at distance at least two from the rest of `U`. If all sites of `S` outside `I` have
charts, then `#S^(2/3) ≤ 121 #I`. -/
theorem section_7_1_deficient_sites {C : Charts} {U : Set Point} {S I : Finset Point}
    (hc : C.valid) (separated : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ dist x y)
    (isolated : ∀ x ∈ S, ∀ y ∈ U, dist x y < 2 → y ∈ S)
    (regular : ∀ x ∈ S, x ∉ I → ∃ q, chartAt C U x q) :
    (S.card : ℝ)^(2/3 : ℝ) ≤ 121 * I.card :=
  Projection.countCopy hc separated isolated regular

/-- Section 7.2, minima in cubes. For the two-power interaction and for every inverse power the
minimum energy of `N` distinct points in a closed cube is attained. -/
theorem section_7_2_minimum (n : ℕ) {L : ℝ} (hL : 0 < L) :
    (∀ b s : ℝ, 1 < b → 0 < s → ∃ e, IsLeast (boxValues (lj b s) n L) e) ∧
      ∀ k : ℝ, 0 < k → ∃ e, IsLeast (boxValues (power k) n L) e :=
  ⟨fun _ _ hb hs => FreeBounds.boxLeast hb hs n hL, fun _ hk => FreeBounds.powerBoxLeast hk n hL⟩

/-- Section 7.2, minima of the Gaussian. At every sufficiently low density the minimum over distinct
points of the cubes is attained for all large `N`. -/
theorem section_7_2_gaussian_minimum {α : ℝ} (hα : 0 < α) : ∀ᶠ w : ℝ in atTop, ∀ L, sizes w L →
    ∀ᶠ n in atTop, ∃ e, IsLeast (boxValues (gauss α) n (L n)) e := by
  filter_upwards [eventually_gt_atTop (8*Gaussian.bound α), eventually_gt_atTop (0:ℝ)]
    with w room hw
  exact Gaussian.attained hα hw room

/-- Section 7.3, phase fractions. If almost all particles of a sequence see one of the two crystals
at coexistence, one classification of the particles serves all observation radii and all tolerances.
The value of the fractions is the clause `leverRule` of `Main.Clusters`. -/
theorem section_7_3_classification {S : ℕ → Finset Point} {D : Branches}
    (h : localOrder S (winning D D.pStar)) : ∃ F, classified D S F :=
  Classification.chooseLabels h

/-- Section 7.4, ordered-pair constant of the unit cube. For all large `k` it is the zeta value of
the FCC lattice of covolume one. The theorem on rectifiable sets is not used. -/
theorem section_7_4_cube_constant (score : Defect.ScoreFacts) (contact : Defect.ContactFacts) :
    ∀ᶠ k : ℝ in atTop, Tendsto (rieszScaled (cube 1) k) atTop (𝓝 (unitZeta k)) := by
  have data : powerData := powerFromFamily (Main.exists_family score contact false)
  filter_upwards [data] with k hk
  exact Riesz.identify k (hk 1 zero_lt_one)

/-- Section 7.4, attained minima. On an infinite compact set of a metric space the minimum of the
ordered pair sum of an inverse power over `N` distinct points is attained. -/
theorem section_7_4_minimum {E : Type} [MetricSpace E] {A : Set E} (hc : IsCompact A)
    (hi : A.Infinite) {k : ℝ} (hk : 0 < k) (n : ℕ) :
    ∃ S : Finset E, S.card = n ∧ (S : Set E) ⊆ A ∧ ∀ U : Finset E, U.card = n → (U : Set E) ⊆ A →
      pairSum (power k) S ≤ pairSum (power k) U :=
  CompactPairs.powerMinimum hc hi hk n

end Crystal
