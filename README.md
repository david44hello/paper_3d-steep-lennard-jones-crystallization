# The Crystallization Conjecture Holds in 3D for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/KCQDP.UZVMJ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25702450  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25432981  
**Hexagon Math:** https://hexagonmath.org/2612.06405

## Abstract

Before this work, proving unrestricted periodic crystallization in three dimensions for pure pair potentials without three-body terms had remained open. We determine the zero-temperature periodic enthalpy phase diagram at nonnegative pressure for the untruncated Lennard-Jones potential r^(-bs) - b r^(-s), for each fixed b > 1 and all sufficiently large finite s. Among arbitrary periodic configurations, the unique minimizer up to isometry flips from axially relaxed hexagonal close packing (HCP) to the face-centered cubic (FCC) lattice at a single positive pressure, with exact coexistence there. We compute leading asymptotics for the transition pressure and relative volume jump, prove a positive cost per contact joining regular HCP-type and FCC-type stars at coexistence, and show that the HCP axial ratio crosses its ideal value strictly below the transition. For free N-particle clusters we prove an N^(2/3) surface correction, and in cubic boxes with free boundaries we obtain the thermodynamic energy at every positive density and the local-phase lever rule across the coexistence interval. The same method establishes FCC optimality for the low-density Gaussian core model and large-exponent inverse powers, giving the sharp hypersingular Riesz constant on compact 3-rectifiable sets of positive measure.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/main/lean

## Contents

- `paper/3d_steep_lennard_jones_crystallization_v4.pdf`: the paper (v4, 30 pages).
- `paper/3d_steep_lennard_jones_crystallization_v4.tex`: its LaTeX source.
- `paper/fig1_lj_phase_diagram.pdf, paper/fig2_repulsive_riesz.pdf, paper/fig3_barlow_shells.pdf, paper/fig4_axial_enthalpy_curves.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 02:15:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980866** (`2026-12-20 02:51:51 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:35:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 02:13:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981927** (`2026-12-28 02:48:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
