# Kernel axiom audit

Lean reported dependencies for 60 distinct declarations in 60 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Crystal.Adaptive.horizon` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Adaptive.localCut` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Classification.chooseLabels` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Cubic.volume` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Deductions.clusters` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Deductions.diagram` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Deductions.pressure` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Deductions.repulsion` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Defects.finiteEstimate` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Differentiation.inverse` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Edge.charge` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Exceptional.largePressure` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Exceptional.lowPressure` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.FreeBounds.freeMinimum` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Hexagonal.energy` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Hexagonal.volume` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Layers.identity` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Motion.invariant` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Patches.both` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Physical.Units.atPressure` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Projection.countCopy` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Propagation.global` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Reduction.uniform` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Relaxation.all_parameters` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Relaxation.exists_relaxed` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Repulsive.support` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Riesz.scaleMinimum` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.ScaleTerms.fromShells` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Signs.bracket` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.Tiling.invariant` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.allDensitiesFromPhase` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.axial_crossing` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.axial_limit` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.boundaryFromPhase` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.coexistence` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.coexistence_cut` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.cube_dual` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.cube_lever` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.cube_local` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.cube_plateau` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.cube_segment` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.freeSurfaceFromPhase` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.free_local` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.free_surface` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.gaussianFromFamily` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.gaussian_cubes` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.gaussian_periodic` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.high_pressure` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.interface_cost` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.inverse_cubes` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.inverse_periodic` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.jump_equivalent` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.low_pressure` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.powerFromFamily` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.pressure_equivalent` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.quantitative_periodic` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.riesz_attained` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.riesz_limit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.volume_drop` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Crystal.volumesFromPhase` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
