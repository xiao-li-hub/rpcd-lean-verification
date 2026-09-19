# RPCD Lean verification

Lean 4 verification accompanying **Tight Complexity of Randomly Permuted
Coordinate Descent**, by Xiao Li and Ruoyu Sun.

`paper-v5-r1` is the current snapshot for the revised manuscript v5
(general smooth strongly convex objectives). `main` tracks this maintained
development. The initial `paper-v5` and historical `paper-v3` tags remain
unchanged. This repository is currently private.

## Run the verification

Install [elan](https://github.com/leanprover/elan), clone this repository,
and run in its root:

```sh
lake exe cache get
lake build
lake env lean RpcdV5/AxiomAudit.lean
```

Use the committed `lean-toolchain` and `lake-manifest.json`; there is no
need to run `lake update`. Lean is pinned to **4.33.1**, and Mathlib to
commit **0df444a360eaa60ab8c11dca51a86af692955474**. A successful build ends
with `Build completed successfully`. The job count depends on the cache.

The default target is `RpcdV5`. All proofs are checked by Lean's kernel.
The axiom audit should report only the standard foundations
`propext`, `Classical.choice`, and `Quot.sound` (or a subset), never
`sorryAx` or a project-specific axiom.

## What is verified

The new development proves the analytic Moreau-envelope argument from
genuine gradients and coordinate smoothness/strong-convexity assumptions.
It constructs the restricted minimizer and proves attainment, uniqueness,
optimality, and the envelope's infimum interpretation. It then proves:

- diagonal normalization and update conjugacy;
- the actual uniform-permutation RPCD expectation bound;
- exact finite-dimensional RPCD and RCD lower examples;
- literal dimension-free worst-case suprema and least integer stopping
  times, including the exact ceiling bounds and uniform complexity constants;
- the simplified complexity comparison in the revised manuscript's stated
  nontrivial-accuracy, fixed-conditioning-margin regime;
- the quadratic specialization and averaged inverse Gauss–Seidel inequalities;
- the abstract random-sweep comparison and its weakly convex application;
- exact one-epoch convergence at the normalized endpoint `mu = 1`.

See **[CLAIM_MAP.md](CLAIM_MAP.md)** for manuscript labels, theorem names,
and the precise formalization boundary. Lean does not check prose,
novelty, citations, or automatically compare the TeX with the encoded math.

`MergedRpcdAudit/` contains reusable checked helpers and historical v3
results. Their presence does not claim that v3's Euclidean-obstruction or
fixed-instance comparison sections are part of v5.
The default build verifies v5; the historical suite can also be checked
with `lake build MergedRpcdAudit`.

## Size and maintenance

Only source and small configuration files belong in the package. `.lake/`,
Mathlib downloads, generated objects, and the Lean toolchain are excluded.
Those reproducible dependencies can occupy several GB locally; they are
not the size of these verification sources.

For later manuscript revisions, update the proofs and claim map, rerun
the three commands above, and create a new manuscript tag. Do not move
an already cited tag. Cite a tag for a stable snapshot and `main` only
for the latest development. A spelling-only manuscript change need not
change a theorem, but the claim map should identify the checked version.

## Citation

Xiao Li and Ruoyu Sun. *Lean verification for Tight Complexity of Randomly
Permuted Coordinate Descent*. Revised manuscript-v5 snapshot (`paper-v5-r1`), 2026.

Stable citation link:
<https://github.com/xiao-li-hub/rpcd-lean-verification/tree/paper-v5-r1>

Machine-readable metadata is in `CITATION.cff`. The link becomes publicly
readable only when the authors make the repository public. No arXiv
submission is performed by this development.
