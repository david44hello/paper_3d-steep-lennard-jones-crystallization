# Notes on scope

## Outside inputs

The main theorems have named hypotheses. Each one is a published theorem of other authors, written for the objects of the source. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their numbers in the source and the three misprints of the source that the definitions correct. No theorem of the paper, and no step of its proofs, is a hypothesis. The project declares no axioms.

`Paper/Lemmas.lean` restates the numbered lemmas and propositions of the paper. Each one has only the hypotheses that its proof uses. Most of them have none.

## Conventions

- A periodic set is given by an origin, a linear frame and a nonempty finite set of representatives in the half-open cell. The frame and the number of representatives are arbitrary. Its energy per particle is half the sum of the infinite pair sums of the representatives, divided by their number. The sums converge for the potentials of the theorems (`Paper/WellDefined.lean`).
- `bulk W p` is the infimum of the enthalpy per particle over all periodic sets. `PhaseDiagram.bounded` proves that the enthalpies are bounded below, so this is a real infimum.
- `congruent` allows all isometries of space, reflections included.
- "For all large `s`" is written with `∀ᶠ s in atTop`. In Theorem 1.1 each clause has its own threshold, and finitely many thresholds have a common one. The threshold depends on `b`, in Theorem 6.1 also on `K₀`. The density threshold for the Gaussian depends on `α`.
- Asymptotic equivalence is written as a quotient that tends to one.
- `freeMin` and `boxMin` are infima. The theorems prove that they are attained, for every `n ≥ 1` in space and for all large `n` in cubes.
- `sizes w L` says that the cubes with side lengths `L n` have volume `w n + o(n)`.
- Local order is matching in both directions on every fixed ball, with displacement tending to zero, for all but a vanishing fraction of the particles.
- `μHE[3]` is Mathlib's Euclidean Hausdorff measure. It agrees with the volume on three-dimensional planes.

## Reading Theorem 1.1

The family `D` gives for each `s` the transition pressure, the axial pressure and the spacings of both crystals at every pressure. `T` gives the same crystals in units in which contacts have length close to one. In the last clause `AtPressure` says that these are the relaxed crystals of the normalized model at that pressure, and that energies and pressures are converted correctly. `K.valid C X` says that `K` is a cut of the given periodic set `X`: it deletes some points, keeps the others at distance almost one or more, and marks regular points, each with twelve contacts and an accurate chart to a close packing. `K.bound` is the inequality (6.1) of Theorem 6.1. That theorem also states the volume bound (5.1) for the same cut, for every constant `K₀ > 0` at the boundary. Lean uses one radius `C.L` for the two radii `L_0` and `r_∂` of the paper. It is at least four, so it covers all cells with regular and exceptional vertices. All points within `C.L + 2` of a regular point have twelve contacts (`Cut.collared`). The contact tolerance, the radii and the accuracy of the charts and the box depend on `b` only. The separation loss, the multiplicity bound and `c` may depend on `K₀` too. At the transition pressure the bulk cost of both crystals is zero, so the term `c J M` is a cost for the contacts between regular points of different type.

## What the theorems do not say

There is no value for the threshold in `s`, and the usual 12-6 potential is not covered. The theorems on clusters are about the fraction of particles that see a crystal. They do not say that all particles have one common orientation, and they allow defects of density zero.

## Differences between the proofs

The main statements are those of the paper. Some proofs are different; see the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
