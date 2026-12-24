<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-22-000203](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000203&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 22, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-steep-lennard-jones-crystallization/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: 3D Crystallization Proved for Steep Lennard-Jones Potentials

This folder proves the four main theorems of the paper from published theorems of other authors. The statements are about actual periodic sets, infinite pair sums, finite clusters and cubes in three-dimensional space.

- **Theorem 1.1** (pressure phase diagram): proved, given `ScoreFacts` and `ContactFacts`.
- **Theorem 1.2** (unrestricted clusters): proved, given the same facts.
- **Theorem 1.3** (Gaussian, inverse powers, Riesz energy): proved, given the same facts. The Riesz part also uses `RieszTransfer`.
- **Theorem 6.1** (quantitative inequality): proved, given `ScoreFacts` and `ContactFacts`.

`ScoreFacts` has seven published facts about the packing score of T. C. Hales, `ContactFacts` has two about packings with twelve contacts, and `RieszTransfer` is a theorem of S. V. Borodachov, D. P. Hardin and E. B. Saff. They are hypotheses of the theorems, and [WHAT_TO_READ.md](WHAT_TO_READ.md) gives the source of each one. No argument of the paper itself is assumed. All proofs use only Lean's three standard axioms.

The one file with open proofs is `RegistryChallenge.lean`. It states the six compared theorems for an independent check with `lake comparator`. The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The build needs about 12 GB of memory with four processors. The two largest files, `Crystal/Volume/QuadPlanes.lean` (9.9 GB) and `Crystal/Volume/QuadPlanesTri.lean` (7.0 GB), are built one after the other.

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
