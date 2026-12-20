# 3D Crystallization Proved for Steep Lennard-Jones Potentials; Pressure Flips Hexagonal Crystals to Cubic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization).

The library treats zero temperature. For each fixed ratio greater than one the Lennard-Jones conclusions concern sufficiently large finite exponents. The proofs are conditional. They use estimates on local packings, crystal branches, finite boundaries and the cost of defects. The transfer to rectifiable sets also uses a theorem of Borodachov, Hardin and Saff.

The [proof guide](WHAT_TO_READ.md) separates the deductions from their inputs for each result.

## How to verify

1. Install the [Lean toolchain manager](https://lean-lang.org/install/).
2. Run the following command from this folder.

       bash scripts/check.sh

   This checks the definitions and statement hashes, builds the proof library and compares Lean's axiom reports with [AUDIT.md](AUDIT.md). The last two lines should read

       PASS AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
