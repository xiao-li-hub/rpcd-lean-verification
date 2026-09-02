# RPCD Lean verification

This repository contains the Lean 4 verification accompanying the manuscript
*Tight Dimension-Free Complexity of Randomly Permuted Coordinate Descent*.

The current tagged snapshot, `paper-v3`, corresponds to manuscript version 3.
The `main` branch will track the newest maintained verification.

## Verify

Install [elan](https://github.com/leanprover/elan), clone this repository, and
run from its root:

```sh
lake update
lake exe cache get
lake build
```

A successful check ends with:

```text
Build completed successfully (8730 jobs).
```

The Lean toolchain and Mathlib revision are pinned by `lean-toolchain`,
`lakefile.toml`, and `lake-manifest.json`. Generated `.lake/` files are not
stored in the repository.

## Scope

The default target imports all manuscript-facing modules through
`MergedRpcdAudit.lean`. The development verifies the principal RPCD upper
bound, matching worst-case lower constructions, RCD comparison, random-
reshuffling transfer algebra, Euclidean obstruction, and supporting finite
matrix identities. `MergedRpcdAudit/AxiomAudit.lean` reports the assumptions
of representative headline theorems.

Liu's external random-reshuffling theorem is supplied as an explicit
hypothesis; the algebra transferring it to exact RPCD is checked here.
Literature and novelty claims are outside the formalization.

## Citation

Until the manuscript receives an arXiv identifier, cite the tagged repository
snapshot given in `CITATION.cff`. Add the manuscript citation and arXiv link
here when they become public.
