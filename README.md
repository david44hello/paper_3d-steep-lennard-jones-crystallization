# 3D Crystallization Proved for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; This version: December 20, 2026 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25435667](https://doi.org/10.5281/zenodo.25435667) · [Zenodo (`v1`): 10.5281/zenodo.25432982](https://doi.org/10.5281/zenodo.25432982) · [Zenodo (latest version): 10.5281/zenodo.25432981](https://doi.org/10.5281/zenodo.25432981)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v2/lean

[Read the v2 paper](paper/3d_steep_lennard_jones_crystallization_v2.pdf) · [v2 LaTeX source](paper/3d_steep_lennard_jones_crystallization_v2.tex)

## Summary

We determine the zero-temperature phase diagram of identical particles in three dimensions interacting by the untruncated pair potential r^(-bs) − b r^(-s), for each fixed b > 1 and all sufficiently large finite s. Among periodic configurations with arbitrary cell and basis, the unique enthalpy minimizer up to isometry changes from axially relaxed hexagonal close packing to the face-centered cubic lattice at a single positive pressure. Exactly these two crystals minimize at the transition. We compute the leading transition pressure and volume jump, prove a positive cost for interfaces between the two local structures, and show that the hexagonal axial ratio passes through its ideal value strictly before the transition. For arbitrary configurations we obtain the thermodynamic energy at every density, the local phase fractions at coexistence and a positive correction of order N^(2/3) to the bulk energy of free N-particle clusters. For the Gaussian core model at sufficiently low density and for inverse powers with sufficiently large exponent we prove face-centered cubic optimality, giving the sharp hypersingular Riesz energy constant on compact three-dimensional rectifiable sets. The proof localizes the sphere-packing score across irregular regions and compares two successive exponentially small energy differences among close packings without assuming a global stacking direction. To the extent permitted by Mathlib, the main results are verified in Lean.

*Scope note:* The exponent threshold depends on the ratio b > 1; the proof is at zero temperature and does not establish a threshold covering the standard 12–6 potential. Unrestricted conclusions concern typical local order and energy and permit zero-density defects.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in Lean 4 in [`lean/`](lean/) with zero custom axioms, checked with `lake comparator` against [`comparator/`](comparator/) and with a separate standalone `nanoda 0.4.32` comparator run:

- All 22 compared statements for Theorems 1.1, 1.2, 1.3, and 6.1 are conditional deductions. The 38 supporting results include proofs of existence of minimizers for free clusters, the relaxation box, and the compact Riesz problem. At coexistence, the interface and defect costs hold on the same partition given the comparison estimates.
- The geometric cut, packing score estimates, local matching and volume and energy estimates, branch regularity, and shell estimates remain unproved in Lean. Theorem 1.3 also uses Borodachov–Hardin–Saff [Theorem 1, (11)] to transfer the unit-cube constant. The claim map uses line numbers in the v1 LaTeX source. Add two to each line number for v2. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`comparator/`](comparator/) for the exact scope and required inputs.

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v1).

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 02:15:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980866** (`2026-12-20 02:51:51 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
