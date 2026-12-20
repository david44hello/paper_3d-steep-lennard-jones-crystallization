# Scope of the proof audit

The [claim map](CLAIM_MAP.tsv) uses the TeX of the first public edition of *3D Crystallization Proved for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic*. Parenthetical letters distinguish parts of a theorem that share one printed number.

| Source | MD5 |
| --- | --- |
| TeX | `d95fb7356afc7b369686d4eb5ea82bfd` |
| PDF | `f072ac5c3b1232ce63261850c6fc25c8` |

## Reading a result

The 22 comparison statements are conditional. The [guide](WHAT_TO_READ.md) lists the estimates needed to apply the proofs. In particular, the packaging of hypotheses in the shorter statements does not assert existence of a path satisfying those hypotheses. The helper rows show which parts can be supplied by other theorems in the library. A row marked PROVED uses its ordinary mathematical premises, such as positivity, compactness or a specified class of sets. A row marked PROVED GIVEN requires the named additional input.

The last part of Theorem 1.1 should be read with `Crystal.coexistence_cut`. Projecting the interface inequality alone loses the information that deleted and exceptional sites cost energy on the very same cut. In Theorem 6.1 the configuration may have arbitrarily close pairs before pruning. `Crystal.Relaxation.all_parameters` supplies the minimizing parameters in the relaxation box. The existence proof does not establish strict convexity of the branch energies.

## Differences in the arguments

- The lattice basis and finite site representatives use a half-open cell. A weighted overlap identity handles changes of period, without an assumption on the ratio of the cell sizes.
- The finite-cluster proof uses coordinate compression and a discrete projection count. The cube construction uses blocks of contracted periodic patterns and then exact trimming. The assumptions needed for these steps are derived from the pressure comparison.
- The Gaussian argument rules out coincident particles by a finite grid average. For the power and Gaussian laws a common summable envelope of order eight suffices at the exponents used for the limit.
- The Riesz limit is stated with an infimum. A separate compactness theorem proves attainment. The transfer is used as an explicit hypothesis with an unknown constant. The ordered-pair sum over two distinct indices counts a pair twice.
- The particle fractions are for one classification valid at every fixed observation scale. The result allows grain rotations and exceptional sets of vanishing relative size.

The [audit](AUDIT.md) records kernel dependencies for all 60 mapped declarations. A check of kernel dependencies is separate from proving the hypotheses. The comparator targets are exactly the rows marked yes in the last column. The auxiliary file in the comparator directory intentionally contains open proof bodies. There are none in the proof library.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
