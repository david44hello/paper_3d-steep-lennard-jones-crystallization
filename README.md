# 3D Crystallization Proved for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/KCQDP.UZVMJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550593  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25432981

## Abstract

We determine the zero-temperature phase diagram of identical particles in three dimensions interacting by the untruncated pair potential r^(-bs) - b r^(-s), for each fixed b > 1 and all sufficiently large finite s. Among periodic configurations with arbitrary cell and basis, the unique enthalpy minimizer up to isometry changes from axially relaxed hexagonal close packing to the face-centered cubic lattice at a single positive pressure. Exactly these two crystals minimize at the transition. We compute the leading transition pressure and volume jump, prove a positive cost for interfaces between the two local structures, and show that the hexagonal axial ratio passes through its ideal value strictly before the transition. For arbitrary configurations we obtain the thermodynamic energy at every density, the local phase fractions at coexistence and a positive correction of order N^(2/3) to the bulk energy of free N-particle clusters. For the Gaussian core model at sufficiently low density and for inverse powers with sufficiently large exponent we prove face-centered cubic optimality, giving the sharp hypersingular Riesz energy constant on compact three-dimensional rectifiable sets. The proof localizes the sphere-packing score across irregular regions and compares two successive exponentially small energy differences among close packings without assuming a global stacking direction.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v3/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000203&version=1). All 6 checked statements (Theorems 1.1, 1.2 and 6.1, and Theorem 1.3 in three parts, for the Gaussian, for inverse powers and for rectifiable sets) are proved from cited theorems of other authors (seven facts about the packing score in the proof of the Kepler conjecture (doi:10.4007/annals.2005.162.1065), the theorem on packings in which every ball touches twelve others (arXiv:1209.6043), the kissing number in dimension three, and for the rectifiable sets also Theorem 1 of doi:10.1090/S0002-9947-07-04416-9) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Three misprints in the definitions of doi:10.4007/annals.2005.162.1065 are corrected in Lean and listed in the guide.

## Contents

- `paper/3d_steep_lennard_jones_crystallization_v3.pdf`: the paper (v3, 23 pages).
- `paper/3d_steep_lennard_jones_crystallization_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 02:15:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980866** (`2026-12-20 02:51:51 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:35:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
