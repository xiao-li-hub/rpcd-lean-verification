# RPCD Lean verification

Companion proofs for *Tight Complexity of Randomly Permuted Coordinate
Descent*, by Xiao Li and Ruoyu Sun. The paper cites this repository at
<https://github.com/xiao-li-hub/rpcd-lean-verification>.

The default branch `main` contains the maintained verification. The
[claim map](CLAIM_MAP.md) identifies the manuscript that was checked and
matches its statements to Lean declarations. For each revision, update
this same development and claim map, run the checks below, and push the
verified changes to `main`. The citation URL stays the same.

## Run the checks

With [elan](https://github.com/leanprover/elan) installed, run these
commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Rpcd/AxiomAudit.lean
```

`Rpcd.lean` imports the manuscript proofs. The toolchain and dependency
manifest pin Lean 4.33.1 and Mathlib. The axiom audit prints the logical
dependencies of the principal theorems. Its expected output uses only
`propext`, `Classical.choice` and `Quot.sound`, or a subset of them.

## Coverage

The proofs cover diagonal scaling from the original coordinate steps,
the weighted one-step RCD decrease, and the normalized strong-convexity
parameter. For RPCD they construct the restricted Moreau minimizer and
derive the expected decrease of a uniform permutation sweep. The upper
bounds and a concrete three-dimensional lower example give two-sided
bounds on the least worst-case stopping times of both algorithms.
The development also covers the quadratic specialization, averaged
Gauss–Seidel matrix inequalities and the weakly convex sweep comparison.

`Rpcd/` contains the maintained proofs. `MergedRpcdAudit/` supplies
reused finite-matrix and averaging lemmas and retains earlier analyses.
Only sources and configuration files are distributed. Lake recreates
the build products locally.
