# RPCD Lean verification

This repository contains the Lean 4 verification accompanying the manuscript
*Tight Complexity of Randomly Permuted Coordinate Descent*.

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

## Manuscript claim map

The namespace prefix `MergedRpcdAudit.` is omitted below.

| Manuscript claim | Principal Lean declarations |
|---|---|
| Averaged inverse--Gauss--Seidel inequality and finite-epoch RPCD upper bound | `averagedInverseGram_lower_fixedL`, `rpcdExpectedEnergy_exact`, `rpcdKEpochExpectedEnergy_sharp` |
| Dimension-free RPCD factor and logarithmic accuracy threshold | `rpcdKEpochExpectedEnergy_barRho`, `rpcdKEpochExpectedEnergy_barRho_le_epsilon` |
| Matching worst-case RPCD lower factor | `simplexAverageExpectedRatio_tendsto`, `equiParallelExpectedRatio_tendsto`, `rpcd_uniform_factor_ge_two_constructions` |
| Equal-work RCD upper bound and limiting lower factor | `rcd_expected_energy_nK_upper`, `rcdFunctionValueRatioMoment_nK_tendsto`, `rcd_limit_le_of_deterministic_dimensionwise_upper` |
| Factor-four worst-case accuracy-threshold comparison | `ceil_rpcdKappaThreshold_le_four_ceil_rcdKappaLowerThreshold`, `factor_four_stopping_time_of_bounds` |
| Fixed-horizon RPCD advantage on the common equicorrelation family | `rpcd_relative_expected_energy_eq_simplexAverage`, `eventually_every_zero_sum_unit_rpcd_strictly_better_than_rcd` |
| No dimension-free finite-time Euclidean-distance bound | `eventually_equiExpectedEuclideanRatio_sqrt_lower`, `no_dimension_free_equiExpectedEuclideanRatio` |
| Transfer from the cited relaxed reshuffling estimate to exact RPCD | `epoch_budget_of_component_bounds`, `exact_drop_ge_relaxed_drop_fraction_of_expansion`, `exact_contraction_one_sixth_from_epoch_budget` |
| Exact rational counterexample to the proposed sharp one-epoch inequality | `sharp_ratio_exceeds_rho`, `sharp_all_permutation_energy_ratio` |

## Formalization boundary

The table identifies the principal declarations corresponding to manuscript
claims; supporting definitions and lemmas are omitted. The development
represents finite uniform permutation/update averages and recursively nested
expectations directly in Lean. It is not a line-by-line formalization of the
paper.

The following remain outside the formalization:

- literature, novelty, exposition, and typesetting claims;
- the Jacobi change of variables for a general non-unit-diagonal Hessian;
- the routine Jensen first-moment corollary and the factor `1/2` converting
  quadratic energy to function value;
- literal `sup`/`sSup` definitions for every manuscript worst-case quantity
  (the uniform-bound implications used in the proofs are checked instead);
- Liu's random-reshuffling theorem itself, whose epoch inequality is supplied
  as an explicit hypothesis; the subsequent relaxed-to-exact transfer is
  checked; and
- high-probability reshuffling results, which are not claimed in the
  manuscript.

`MergedRpcdAudit/AxiomAudit.lean` prints the assumptions of representative
headline declarations. The checked declarations use only Lean/Mathlib's
standard logical foundations and no project-specific axioms or unproved
placeholders. As with any formalization, this map makes the correspondence
auditable but does not eliminate the possibility of a mismatch between an
encoded statement and its intended manuscript counterpart.

## Citation

Until the manuscript receives an arXiv identifier, cite the tagged repository
snapshot given in `CITATION.cff`. The arXiv identifier will be added after the
manuscript is announced.
