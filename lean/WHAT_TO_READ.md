# Guide to the crystallization proofs

The library proves **conditional deductions** for four theorems. The main open step is to establish the geometric and analytic estimates for the physical potentials. In particular, the Lean proofs do not by themselves establish three-dimensional crystallization. The normalized comparison, the branch calculations and the local matching estimates have separate inputs.

The main Lennard-Jones crystallization statements concern zero temperature, each fixed exponent ratio b greater than one, and sufficiently large finite real s. The threshold may depend on b. There is no conclusion for the usual 12–6 potential. Free clusters and samples in cubes need no common orientation. Defects of vanishing density are compatible with the local conclusions.

## Where to start

Read [the 22 statements](Crystal/Paper/Statements.lean) alongside the [claim map](CLAIM_MAP.tsv). The letters split the paper's prose into separate claims. Each row gives a declaration, its hypotheses and the relevant TeX line numbers. A second group of rows lists supporting results outside the comparison targets.

The statements use intermediate hypotheses that have shorter names than the full lists of estimates. The following results show how much of each list Lean can supply. All names are in the `Crystal` namespace.

| Printed claim | Entry point | What remains to supply |
| --- | --- | --- |
| 6.1 | [Reduction.uniform](Crystal/Proofs/Reduction.lean) and [Relaxation.all_parameters](Crystal/Proofs/Relaxation.lean) | Uniform cut, pruning, shell and residual estimates |
| 1.1 | [Deductions.pressure](Crystal/Proofs/Deductions.lean), [Deductions.diagram](Crystal/Proofs/Consequences.lean) and [coexistence_cut](Crystal/Proofs/Diagram.lean) | A path of normalized relaxed models with the estimates below |
| 1.2, free minimum and surface order | [freeSurfaceFromPhase](Crystal/Proofs/SurfaceBridge.lean) | The periodic pressure data |
| 1.2, energy at all densities | [allDensitiesFromPhase](Crystal/Proofs/VolumePath.lean) | The same periodic pressure data |
| 1.2, local order and fractions | [Deductions.clusters](Crystal/Proofs/Consequences.lean) | The path, a finite-neighborhood test and two local lower comparisons |
| 1.3, periodic and unrestricted minima | [Deductions.repulsion](Crystal/Proofs/Consequences.lean) | The two normalized repulsive families |
| 1.3, compact sets | [riesz_limit_proof](Crystal/Proofs/Riesz.lean) and [riesz_attained](Crystal/Proofs/RieszAttain.lean) | The inverse-power family and the cited transfer theorem for the limit |

## Physical model and comparison

[Basic](Crystal/Defs/Basic.lean) represents a periodic set by an invertible real frame, a translated half-open cell and a nonempty finite set of representatives. The half-sum includes all nonzero translates of the same representative. [Tiling](Crystal/Proofs/Tiling.lean) sums overlaps of two fundamental domains in two ways. The energy and volume per particle agree for all presentations of the same set. [Motion](Crystal/Proofs/Motion.lean) treats every Euclidean isometry. [Cubic](Crystal/Proofs/Cubic.lean) constructs the even-sum lattice. [Hexagonal](Crystal/Proofs/Hexagonal.lean) constructs the two-layer cell and uses inversion about a midpoint to exchange its representatives.

[Contacts](Crystal/Defs/Contacts.lean) defines the potential, pressure and wall scale in normalized units, the relaxation box, layer charts and the counts in the enlarged cell. The contact graph is computed on the infinite extension. A regular site has twelve neighbors. The half-directed sums count unordered edges, including those crossing cell faces. The reference length is one near defects and changes of type. Elsewhere the hexagonal basal spokes are distinguished by their nearly opposite partners. [Series](Crystal/Proofs/Series.lean) proves continuity on the box by summable domination. Both minima exist on that box for each allowed model. Uniqueness, location in the interior and the detailed expansions require further analysis.

Theorem 6.1 is the deduction from `uniformEstimates` in [Estimates](Crystal/Defs/Estimates.lean). [Assembly](Crystal/Proofs/Assembly.lean) combines all costs on one cut. In the transition band the wall term is favorable. Away from the band half the energy gap at losing sites pays for the disagreeing edges. [Edge.charge](Crystal/Proofs/Contacts.lean) reverses contacts across the period boundary. [Layers.identity](Crystal/Proofs/Layers.lean) derives the coefficient of the wall interaction from the graph Laplacian with an explicit error in the exceptional count.

The more detailed sufficient conditions are `Reduction.Inputs` and `Reduction.Local`. They still require a valid geometric cut, the energy saving for deleted sites, excess volume, a lower tail estimate at exceptional sites, and the comparison for the regular energy after subtraction of the ideal layer terms. The last comparison includes the cost of converting mixed cell shares to ordinary Voronoi volumes. The bounded profile on the collar, the identification of the shell contributions, smallness of the errors, the well bound and the separation of the two regimes are inputs. [Exceptional](Crystal/Proofs/Exceptional.lean) handles the two pressure ranges using contact counts. [CutSelection](Crystal/Proofs/CutSelection.lean) proves the choice of a collar from growth and transfer estimates. It does not construct the packing score, the transfers or the charts of Sections 2 and 5.

## Transition, shape and leading terms

The proof uses one path for every pressure at a given exponent. [Deductions.path](Crystal/Proofs/Deductions.lean) requires the normalization equations, relaxed models, the comparison estimates, and local exact identification in [Patches.finiteFit](Crystal/Proofs/PurePatches.lean). The latter is a bounded geometric statement about regular stars with exact relaxed contact lengths. [Propagation](Crystal/Proofs/Propagation.lean) extends the match to the entire set using the translation periods of both models. [Physical](Crystal/Proofs/Physical.lean) evaluates the two enthalpies in physical units and transports arbitrary configurations. The [same-cut result](Crystal/Proofs/Diagram.lean) keeps deletion, exception, strain and bulk-gap costs alongside the positive contact cost. An isolated projection onto the contact term would lose that information.

The analytic inputs include continuity of the gap and axial ratio, differentiability of scale and optimized branch values, the normalized gap profile, opposite signs for the two spacing derivatives and nearby comparisons with a fixed competitor. The two pressures are defined by infima. [Inverse](Crystal/Proofs/Inverse.lean) differentiates the scale law and proves the envelope identity. [Crossing](Crystal/Proofs/Crossing.lean) proves uniqueness and identifies the volume jump. [Signs](Crystal/Proofs/Signs.lean) supplies the endpoint and crossing signs from the shell errors.

[ShellLimit](Crystal/Proofs/ShellLimit.lean) assumes three uniform estimates, for the gap, the spacing difference and the derivative of the gap in the normalized weight. It recovers the weight ratios at both crossings. [ScaleTerms](Crystal/Proofs/ScaleTerms.lean) supplies all seven intermediate limits in `ScaleLimits`. [Asymptotic](Crystal/Proofs/Asymptotic.lean) gives both equivalents in (3.6) and the limit in (3.8), with the relative jump measured against the cubic volume.

## Free and confined samples

[Minima](Crystal/Proofs/Minima.lean) proves free attainment at every positive exponent and every population without the periodic comparison. [Compression](Crystal/Proofs/Compression.lean) removes uncovered intervals along each coordinate. Short distances are unchanged and a shortened distance stays at least one, so the energy cannot increase. Compactness then applies to separated tuples.

The lower surface estimate uses [three projections](Crystal/Proofs/Projection.lean) and a [covering argument](Crystal/Proofs/Covering.lean) in place of the isoperimetric inequality. In an isolated retained copy the population to the power two thirds is at most 121 times the exceptional count. [SurfaceLower](Crystal/Proofs/SurfaceLower.lean) accounts for all copies in the enlarged cell. For the upper bound [LostPairs](Crystal/Proofs/LostPairs.lean) sums the first moment of the omitted interactions. [Trimming](Crystal/Proofs/Trimming.lean) removes excess particles by averaging.

[Slabs](Crystal/Proofs/Slabs.lean) realizes exact populations using slightly contracted patterns, separated by gaps. [BoxPadding](Crystal/Proofs/BoxPadding.lean) controls the reverse comparison by periodic repetition. [VolumePath](Crystal/Proofs/VolumePath.lean) obtains continuity of the winning volumes from stationarity under dilation, continuity of the axial ratio and convergence of the stretched crystal sums. [BoxSupport](Crystal/Proofs/BoxSupport.lean) assembles the supporting lines, including the mixture interval and the range with vacuum.

For local order, [Neighborhood](Crystal/Proofs/Neighborhood.lean) assumes a finite matching test when every nearby site has low defect cost. [Affected](Crystal/Proofs/Affected.lean) bounds the number of retained roots affected by one bad site. [ProjectionLink](Crystal/Proofs/ProjectionLink.lean) passes to the original finite samples. [Classification](Crystal/Proofs/Classification.lean) chooses a single classification valid for all fixed radii and tolerances. At coexistence it requires separate local comparisons for energy and occupied volume with uniformly bounded losses. Constructing those shares and proving the matching test are open steps. [Local](Crystal/Proofs/Local.lean) uses positive pressure to force the mixture volume and both particle fractions.

## Repulsion and the compact-set constant

The direct comparison statements take `RepulsiveInputs` through `powerData` and `gaussianData`. This includes the stronger supporting-pressure inequality and its equality case. [Normalized](Crystal/Proofs/Normalized.lean) and [Families](Crystal/Proofs/Families.lean) derive that comparison from the normalized cut, the strict branch gap and geometric identification. The sufficient hypotheses `Deductions.pure` still require the relaxed branches, ideal shell and relaxation-saving bounds, finite patch identification, the estimates for the cut and continuity of the Gaussian spacing. The Gaussian parameter runs through a full ray. The power result uses a fixed exponent ratio of two and the zero-weight endpoint.

[PositiveLimit](Crystal/Proofs/PositiveLimit.lean) controls interactions between padded copies. The Gaussian proof in [GaussianMinimum](Crystal/Proofs/GaussianMinimum.lean) excludes collisions by averaging over a finite grid at sufficiently low density. The compact Riesz problem uses ordered pairs. Dilating the unit cube by the cube root of the population identifies the unit-cube constant with twice the FCC energy per particle at unit specific volume.

The separate premise `bhsTransfer` in [Limits](Crystal/Defs/Limits.lean) is the unweighted three-dimensional case of Borodachov, Hardin and Saff, *Asymptotics for discrete weighted minimal Riesz energy problems on rectifiable sets*, Theorem 1, equation (11). It transfers an unspecified unit-cube constant to a compact Lipschitz image of a bounded set, with positive finite three-dimensional Hausdorff measure. The factor π/6 converts the raw cubed-diameter convention to ordinary volume on three-planes. The cited premise contains no FCC value. The infimum is attained independently of this premise.

## Checks

[The verification command](README.md) builds the library, checks the frozen inputs and reproduces [the axiom audit](AUDIT.md). [PrintAxioms](PrintAxioms.lean) prints the types and kernel axioms of ten representative main statements. The full audit probes all 60 mapped declarations. The [comparison](../comparator/README.md) covers the 22 main statements. The other 38 declarations in the audit are supporting results. The permitted kernel axioms do not discharge any mathematical hypotheses.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
