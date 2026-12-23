# What to read

This guide explains what the Lean files prove about *3D Crystallization Proved for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic* and where to look.

## The short version

1. The main theorems are in `Crystal/Paper/Statements.lean`: Theorems 1.1, 1.2, 1.3 and 6.1. They speak about actual periodic sets of points in space with infinite pair sums, about finite clusters, and about clusters in cubes.
2. They have published theorems of other authors as hypotheses, ten in all, and nothing else. No argument of the paper itself is assumed.
3. To trust the result you need to read `RegistryChallenge.lean`. This one file has every definition, every hypothesis and the six statements, and it imports only Mathlib. Lean checks the rest. The definitions in the library are the same text, in `Crystal/Defs/All.lean`.

## The hypotheses

| Lean name | Source | Content |
| --- | --- | --- |
| `ScoreBound` | Hales 2005, Theorem 1.7 | The score of a decomposition star is at most 8 pt. |
| `ScoreEquality` | Hales 2005, Theorem 1.9 | At a star with score 8 pt the near vertices form the FCC or the HCP arrangement. |
| `ScoreContinuous` | Hales 2005, Lemma 5.9 with Definition 5.12 | The score is continuous on the space of stars. |
| `RegionSum` | Hales 2005, Lemma 5.17 | The score is the sum of the scores of the standard regions. |
| `QuadBound` | Hales 2005, Theorem 6.4, first sentence | A quad cluster scores at most zero. We state it only for quadrilaterals in an open half-sphere. |
| `QuarterBound` | Hales 2005, Lemma 6.12 | A quarter in the Q-system scores at most zero. |
| `SimplexCells` | Hales 2005, Lemma 3.28 | A point inside a simplex of the Q-system, with different distances to the four vertices, lies in the V-cell of the closest vertex. |
| `Geo.Hales12` | Hales, arXiv:1209.6043, Theorem 1 | If every ball touches twelve others, every contact star is the one of FCC or of HCP. |
| `Geo.Kiss12` | Schütte and van der Waerden 1953 | At most twelve unit balls that do not overlap can touch a unit ball. |
| `RieszTransfer` | Borodachov, Hardin and Saff 2008, Theorem 1, (11) | For exponents $k > 3$ the scaled minimal Riesz energies of a compact rectifiable set with positive finite three-dimensional measure have a limit, with one constant for all these sets. |

Hales 2005 is *A proof of the Kepler conjecture*, Ann. of Math. 162, 1065-1185. The first seven facts are the fields of `ScoreFacts`, the next two those of `ContactFacts`. Only the Riesz part of Theorem 1.3 uses the last one.

**How the score is defined.** The part on the packing score in `Defs/All.lean` follows Sections 2 to 5 of the source clause by clause: the Q-system, barriers and V-cells, the indexing sets, the analytic and the truncated Voronoi volumes, and the score of a star. In three places the printed text has a misprint, and the Lean definition has the corrected form.

1. Definition 2.8, clause 5(b): the two angles belong to the quarters with the index pairs (2,4) and (4,5). The print has (2,4) and (2,5). The proof of Lemma 2.37 uses the pair that we use, and with the printed one two overlapping simplices could both belong to the Q-system, against Theorem 2.9.
2. Formula (5.3): the first term needs the factor $t^3$. The equivalent formula (7.12) of the unabridged edition has it.
3. Definition 5.5: the solid angle at $v$ is measured from $v$, not from the origin.

**Scope of the source.** Section 1.2 of the source announces that in much of what follows a star is tacitly assumed to have a score of at least 8 pt. The local statements above are printed without this condition, and we use them as printed, for all stars of saturated packings.

**What is proved about the score here.** The score of a vertex depends only on its star, a fact that the source uses without stating it (`Hales/Local.lean`). The transfers of a simplex of the Q-system add up to zero, which is Lemma 5.10 of the source, printed there for the S-system (`Volume/TransferBalance.lean`). The solid angle of a nondegenerate simplex has the formula of Hales, Sphere packings I, Lemma 8.4.2 (`Volume/SolidAngleProof.lean`). From `ScoreBound`, `ScoreEquality` and `ScoreContinuous` we derive a uniform gap below 8 pt for vertices with fewer than twelve near neighbors (`Hales/Gap.lean`).

## The definitions

All definitions that the main theorems use are in `Defs/All.lean`, in the order of this table and with the same text as in the challenge. The other files in `Defs/` contain estimates that connect the parts of the proof. No hypothesis of a main theorem uses them.

| Part of `Defs/All.lean` | Content | Paper |
| --- | --- | --- |
| Periodic sets, energies and the two crystals | Potentials, periodic sets, energy, enthalpy and its infimum, the crystals as functions of the pressure | 1 |
| Normalized models, charts and cuts | The interaction in units of the contact length, charts to close packings, cuts of a periodic set, the volume bound and the quantitative inequality | 3, 5, 6 |
| Physical pressure | The change of units, the leading terms, minimizers | 1, 3 |
| Finite clusters, cubes, local order and the Riesz energy | Clusters in space and in cubes, local order, the lever rule, minimal Riesz energies | 1, 7 |
| The packing score | Hales's score of a packing and the cited facts about it | 5 |
| Packings with twelve contacts | The contact stars of the two crystals and the cited facts about them | 2 |
| The hypotheses, the main theorems | `ScoreFacts`, `ContactFacts` and `RieszTransfer`, and the structures `PhaseDiagram` and `Clusters` with the conclusions of Theorems 1.1 and 1.2 | 1 |

Some conventions. The energy of a periodic set is half the sum over ordered pairs, per particle. The enthalpy adds the pressure times the volume per particle. HCP has two free spacings: the basal spacing $a$ and the layer separation $d$. Congruence allows reflections. "For all large $s$" is an eventual statement, so the threshold may depend on the parameters that are fixed before it ($b$, for the Gaussian $\alpha$, in Theorem 6.1 also $K_0$) and on nothing else.

## The main theorems

| Paper | Lean, in `Paper/Statements.lean` |
| --- | --- |
| Theorem 1.1 | `theorem_1_1`, with the structure `PhaseDiagram` |
| Theorem 1.2 | `theorem_1_2`, with the structure `Clusters` |
| Theorem 1.3 | `theorem_1_3_gaussian`, `theorem_1_3_power`, `theorem_1_3_riesz` |
| Theorem 6.1 | `theorem_6_1`, with the definition `periodicBound`. The same cut satisfies the volume bound (5.1), `Cut.localized`, and the inequality (6.1), `Cut.bound` |

`theorem_1_2` repeats the conclusions of Theorem 1.1, so both theorems hold for the same family of crystals. `PhaseDiagram.interface` is the quantitative bound at the transition pressure: the constant $c J$ is the price of one contact between the two structures.

The numbered lemmas and propositions are restated in `Paper/Lemmas.lean`. `Paper/WellDefined.lean` shows that the infinite sums in the statements converge, since Lean gives the value zero to a divergent sum. `CLAIM_MAP.tsv` lists every claim with its Lean name.

## How the proofs are organized

| Paper | Folders |
| --- | --- |
| Section 2, geometry of close-packed patches | `Geo`, `Cells`, `Paths` |
| Section 3, the pure crystals and the pressure | `Branch`, `Pure`, `Main/Branches*.lean` |
| Section 4, selection among stackings | `Regular`, `Tail`, `Patch` |
| Section 5, the volume cost of defects | `Hales`, `Volume`, `Cut/Volume*.lean` |
| Section 6, the enthalpy inequality | `Cut`, `Main/Assembly.lean` |
| Section 7, free boundaries, cubes, fractions | `Proofs`, `Limits`, `Main/ExactFit*.lean`, `Main/NearFit*.lean` |
| Theorem 1.3 | `Main/Repulsive*.lean`, `Proofs/Riesz*.lean`, `Proofs/Gaussian*.lean` |

## The proofs in outline

1. **The cut (Section 6).** From any periodic set one removes points that are too close together, fills holes to get a saturated packing, and calls a site regular if a large neighborhood looks like a close packing (`Cut`). By compactness and the theorem on twelve contacts this holds at every site if all sites within a large fixed distance have twelve contacts (`Geo/FixedCharts.lean`).
2. **Defects cost volume (Section 5).** Where the packing is not regular, the score bound and its gap give more volume per site than in a crystal. The score moves volume between neighboring sites. On regular sites these transfers are bounded by the local excess of volume, so the bound can be localized (`Volume/FluxBound.lean`, `Cut/VolumeCut.lean`).
3. **Regular sites (Section 4).** The energy and the volume of the regular sites are written as sums over contacts and cells. The linear terms in the contact lengths cancel for every stacking, and the quadratic part is positive (`Patch/Energy.lean`). What remains is the interaction at the distances $\sqrt{8/3}$ and $\sqrt 6$, counted by the types of the layers, and a tail (`Regular/StackingIdentity.lean`).
4. **The tail (Section 4).** The tail is cut into dyadic pieces. In a graph ball around a site every long distance is expressed, to first order, by the contact lengths along paths. For the relaxed crystals the coefficients of the near part and of the tail add up to zero on each contact, so only an error remains that is small compared with the interaction at $\sqrt 6$ (`Tail/TailSum.lean`, `Tail/Cancel.lean`, `Patch/Residual.lean`).
5. **The two crystals (Section 3).** Near the unit crystal each normalized enthalpy has one minimizer, which is differentiable in the weight $u$ of the attraction. The difference of the two minimal normalized enthalpies is monotone in $u$ and vanishes once (`Pure/Crossing.lean`). The pressure is a decreasing function of $u$.
6. **Clusters (Section 7).** Boxes and padding compare a finite cluster with a periodic set. The quantitative inequality gives the surface term, the local order and the lever rule (`Proofs`, `Main/NearFit.lean`).

## Where the Lean proof differs from the paper

1. Section 2, Lemma 2.1: the limit configuration is a limit along an ultrafilter, not along a diagonal subsequence (`Geo/UltraLimits.lean`, `Geo/FixedCharts.lean`). Stars and cells are checked in integer coordinates (`Geo/CellList.lean`). Extra sites are excluded because every point has distance less than one from a layer site (`Geo/AllLayers.lean`).
2. Section 2, Lemma 2.2: the inverse function theorem is used for the length coordinates of one cell only (`Tail/CellCoordinates.lean`). Patches are treated as one framework, with a uniform linear estimate and the Cayley transform (`Cells/LinearRigidity.lean`, `Cells/Rigidity.lean`).
3. Section 2, Lemma 2.3: the actual cells cover a ball because every inner facet has a cell on its other side (`Cells/NoHoles.lean`, `Cells/ChartCover.lean`). No Lipschitz extension of the displacement is used.
4. Section 2, Lemma 2.3: the shares are compared by a homothety, not by the volumes swept by moving planes (`Cells/ShareLipschitz.lean`). The differentials come from determinant formulas for the volumes (`Tail/CellModels.lean`).
5. Section 2.1, Lemma 2.4: the invariant coefficients are those with the least sum of squares, not an average over the stabilizer (`Paths/Coefficients.lean`).
6. Section 3.2, repulsive interactions: a pure power is treated with exponent ratio two and weight zero (`Main/RepulsiveBranch.lean`, `Proofs/Families.lean`). The Gaussian spacing is continuous by quadratic growth and a change of the unit of length (`Main/RepulsiveContinuity.lean`).
7. Section 4.1, formula (4.3): the difference of the site sums is a sum over ordered contacts, and the two directions of a contact add up to the wall term (`Regular/StackingIdentity.lean`).
8. Sections 4 to 6: the volume bound is first proved with ordinary Voronoi volumes at the regular sites (`Cut/VolumeCut.lean`). For Theorem 6.1 they are compared with the equal shares `V_i` of the printed bound (5.1) (`Patch/EnergyShares.lean`, `Patch/BridgeShares.lean`).
9. Section 5.1: four facts are proved, not cited: the partition into V-cells (`Volume/Partition.lean`), the zero sum of the transfers of a simplex (`Volume/TransferBalance.lean`), the formula for the solid angle of a simplex (`Volume/SolidAngleProof.lean`), and that a score depends only on the star (`Hales/Local.lean`).
10. Section 5.1, formula (5.3): on an accurate patch each region at the center is a triangle or a quadrilateral (`Volume/Quad.lean`). Only the bound for quad clusters is cited, in place of Lemmas 6.10 and 6.28 of Hales. The regions are not counted: a contact triangle that is not a region only helps (`Volume/Radial.lean`).
11. Section 5.1, formula (5.3): the derivative of the compression is computed directly, without the argument by symmetry and dilation (`Volume/CompressionCalculus.lean`).
12. Section 5.1, item 1: transfers are bounded below by a homothety for tetrahedra and by the sign of the score for quarters. The zero sum gives the upper bound (`Volume/SharesTransfer.lean`, `Volume/QuarterTransfer.lean`).
13. Section 5.1, item 2: a barrier has at most one edge longer than 2.51 (for balls of radius one), by its definition. The ideal shapes of barriers are not needed (`Volume/ReassignedCrossing.lean`).
14. Section 5.2, Lemma 5.2: there is no averaging over periods, because the whole construction commutes with translations (`Volume/Translation.lean`).
15. Section 5.3: the cut runs through the middle of a layer with small growth (`Cut/VolumeCut.lean`).
16. Section 6, pruning: the energy of the deleted sites is bounded by removing one site at a time, always one with the most deleted sites within distance 1/2. There is no limit over unions of period cells (`Cut/PrunePairs.lean`).
17. Section 6, equality: exact patches of a fixed size determine the configuration, since two periodic models that agree on a large ball coincide (`Proofs/Propagation.lean`, `Proofs/PurePatches.lean`). Lemma 2.4 on arbitrarily large balls is not needed.
18. Section 7.1, lower bound: the number of deficient sites is bounded below by the three coordinate projections, not by the isoperimetric inequality (`Proofs/Exposed.lean`, `Proofs/Projection.lean`).
19. Section 7.1, minimum: coordinate gaps are removed, which bounds the diameter of a cluster of low energy. Subadditivity is not used (`Proofs/Compression.lean`, `Proofs/FreeBounds.lean`).
20. Section 7.1, upper bound: the trial cluster is a block of period cells, not a cube. Excess points are removed one at a time by an averaging argument (`Proofs/Blocks.lean`, `Proofs/Trimming.lean`).
21. Section 7.2, two-power interaction: the slabs are filled with slightly contracted finite patterns, and the slabs have a gap of constant width. No average over translations is needed (`Proofs/Pattern.lean`, `Proofs/Fractions.lean`, `Proofs/Slabs.lean`).
22. Section 7.2, two-power interaction: the winning specific volumes are continuous by stationarity under dilation and continuity of the axial ratio (`Proofs/DilationRoot.lean`, `Proofs/VolumePath.lean`).
23. Section 7.2, repulsive interactions: the padding is the square root of the side for all exponents (`Proofs/PositiveLimit.lean`). The trial state is one contracted FCC crystal (`Proofs/PositiveUpper.lean`).
24. Section 7.2, Gaussian: a coinciding particle is moved to a point of a finite grid, not to a uniform random point (`Proofs/GaussianMove.lean`).
25. Section 7.3: one classification serves all radii and tolerances, and the phase fractions converge without passing to subsequences (`Proofs/Classification.lean`, `Proofs/Local.lean`).
26. Section 7.3: the energy at coexistence is bounded below without pruning. Unmatched sites are controlled by the periodic bound at pressure zero (`Limits/Shares.lean`).

None of these changes a statement of the main theorems.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
