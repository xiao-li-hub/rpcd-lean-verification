# Manuscript-v5 claim map

Checked manuscript: revised `RPCD-Paper-v5/RPCD-Paper-v5.tex`,
received 2026-09-19 (the authors' 22:46 local revision).
Verification snapshot: `paper-v5-r1`; this is still manuscript version 5.
Title: *Tight Complexity of Randomly Permuted Coordinate Descent*.
Authors: Xiao Li and Ruoyu Sun.

SHA-256 of the reviewed TeX (not edited by this verification update):
`95bac645463c96dd65ed24092b75ec4f84bc6b2c16918b1da5a6ff5d6daa9b7d`.
SHA-256 of `RPCD-Paper.bib`:
`5ebeaed4181c40f643606dd2ab021818ebb2d716b05471fec38b5d8355fb2b31`.

The namespace `RpcdV5.` is omitted below. Labels identify claims despite
changes in typeset numbering. All expectations are actual finite sums
for the stated sampling process, not unspecified quantities assumed to
satisfy the desired rate.

| Manuscript location | Kernel-checked declarations / module |
|---|---|
| Diagonal normalization; weighted strong convexity; coordinate steps | `WeightedModel.normalized`, `strong_parameter_iff`, `normalized_function_gap`, `update_conjugacy` — `Normalization.lean` |
| Restricted envelope, attained unique proximal point, optimality | `exists_restricted_min`, `restricted_min_unique`, `restricted_min_optimality`, `envelope_eq_sInf` — `Moreau.lean` |
| Envelope transfer and averaged remainder in `lem:moreau-epoch-paper` | `envelope_transfer`, `gap_transfer`, `remainder_sum_nonneg`, `moreau_random_sweep` — `Moreau.lean`, `Upper.lean` |
| Actual uniform permutation and first-coordinate recursion | `orderProbability_uniform`, `sweepAverage_permutations`, `sweepAverage_univ_permutations` — `Sampling.lean`, `Permutation.lean` |
| Strong-convexity gap and optimized parameter | `full_gap_strong_convexity`, `optimized_envelope_parameter` |
| `thm:upper-main-paper` | `rpcd_one_epoch_general`, `rpcd_expected_upper`, `rpcd_expected_small_mu`, `rpcd_expected_exponential` — `Upper.lean` |
| `cor:upper-complexity-paper` | `rpcd_complexity_upper`, `rpcd_complexity_upper_max`, with actual least threshold `rpcdComplexity` |
| Fixed 3D lower example in `thm:rpcd-minimax-paper` | `sparseEuclidean_model`, `sparseExpectedEnergy_exact`, `sparse_rpcdExpected_eq`, `sparse_rpcd_expected_ratio` — `Lower.lean`, `LowerModel.lean`, `LowerSampling.lean` |
| Literal worst-case RPCD ratios | `rpcdWorstCase_lower`, `rpcdWorstCase_upper` — `WorstCase.lean` |
| `cor:rpcd-minimax-complexity-paper` | `rpcd_benchmark_complexity`, `rpcd_complexity_uniform_constants` — `WorstCase.lean` |
| General RCD upper bound and actual same-example lower bound | `Model.rcd_epoch_upper`, `sparseRcdExpectedEnergy_exact`, `sparse_rcd_markov_eq`, `sparseProblem_rcdRatio_exact` |
| `thm:rcd-benchmark-paper` | `rcdWorstCase_lower`, `rcdWorstCase_upper`, `rcd_benchmark_complexity`, `rcd_complexity_uniform_constants` |
| Simplified comparison following `thm:rcd-benchmark-paper`, with fixed `delta > 0`, `kappa >= 1+delta` and `kappa log(1/eps) >= 1` | `rpcd_complexity_standard_regime`, `rcd_complexity_standard_regime` — `StandardRegime.lean` |
| Quadratic analytic model and both moments in `cor:quadratic-specialization-paper` | `quadratic_model`, `quadratic_expected_squared_norm`, `quadratic_expected_norm` — `Quadratic.lean`, `QuadraticMoments.lean` |
| Worst-case bounds restricted to quadratics | `quadraticRpcdWorstCase_bounds`, `quadraticRpcd_complexity_bounds` — `QuadraticWorstCase.lean` |
| Exact quadratic Moreau resolvent | `quadratic_gap_resolvent`, `quadratic_sweep_resolvent_decrease` — `Quadratic.lean` |
| Actual sequential quadratic sweep equals triangular inverse | `quadratic_actual_sweep_eq_rpcdEpoch`, `quadratic_sweepAverage_exact` — `QuadraticSweep.lean` |
| `prop:framework-gauss-seidel-paper`, both matrix inequalities | `averagedInverseGram_lower_regularized`, `averagedEpochEnergyMatrix_upper_regularized`, and corresponding `*_psd_regularized` theorems — `QuadraticBound.lean` |
| `prop:framework-comparison-paper` | `random_sweep_comparison` — `Sampling.lean` |
| `rem:framework-weak-convexity-paper` | `weakly_convex_first_order`, `model_of_weakly_convex`, `weakly_convex_random_sweep` — `MoreauAnalysis.lean`, `Moments.lean` |
| Normalized parameter cap and exact one epoch at `mu = 1` | `Model.parameter_le_one`, `endpoint_orderedSweep_eq_zero`, `endpoint_one_epoch_expected` — `Endpoint.lean` |

## Explicit meanings and parameter ranges

`Space n` is Euclidean `R^n`. `Model f g mu` includes the actual
`HasGradientAt f (g x) x`, the first-order strong-convexity inequality,
and the coordinate quadratic upper model with constant one. The step is
exactly `x - (g x)_i e_i`; exact coordinate minimization is used only for
quadratic objectives. The same model deliberately also accepts negative
`mu` for the weakly convex extension.

`NormalizedProblem mu` includes dimension at least two, continuous
gradient, normalized minimum zero, and positive initial function value.
`NormalizedProblem.contDiff` proves the C1 property.
`Model.positive_iff_ne_zero` identifies the initialization condition with
the manuscript's nonzero initialization. `rpcdWorstCase` and
`rcdWorstCase` are literal `sSup` values over these problems, including
dimension. Their boundedness and nonemptiness are proved. The least
integer accuracy thresholds are actual `Nat.find` definitions, with
existence derived from the proved upper bounds.

The exact RPCD sandwich uses
`beta = ((1-mu)^2 + (1-mu)^4)/2` and
`rho = 1 - min(mu,1/2)` for `0 < mu < 1` and `0 < eps < 1`.
The uniform complexity theorem retains `1 + log(1/eps)/mu` and
`0 < mu <= mu0 < 1`; explicit constants are `(1-mu0)/6` and `2`.
The RCD theorem has ceiling constants `1/3` and `1` and uniform
two-sided order constants `1/6` and `1` for the same expression.
Thus the formalization does not assert a uniform unrounded
`Theta(log(1/eps)/mu)` statement for all accuracies or all `mu < 1`.

The revised comparison paragraph also states the simplified order when
`t = log(1/eps)/mu >= 1` and `1/mu >= 1+delta` for a fixed `delta > 0`.
`StandardRegime.lean` checks this consequence directly. This retains
the manuscript's compact headline notation while recording its precise
mathematical meaning in the formal theorems; no additional parameter
notation is required in the abstract by this claim map.

The quadratic matrix hypotheses are stated directly as positive
definiteness, unit diagonal and `mu I <= Q` in quadratic-form order,
rather than choosing an eigenvalue-enumeration convention. Admissible
strong-convexity parameters are encoded by their defining inequalities;
the scalar supremum defining the *largest* parameter is not separately
named. `strong_parameter_iff` proves every admissible parameter is
preserved by diagonal normalization, and `Model.parameter_le_one`
proves the normalized cap.

The norm corollary uses `sqrt(rho^K)`, equivalent to the printed
`rho^(K/2)`. The factor relating squared energy to objective is **2**:
`quadraticNorm_square` proves `norm_Q(x)^2 = 2 f(x)`.

## Formalization boundary

This is an end-to-end formalization of the central v5 mathematical
bounds, from analytic assumptions and actual sampling to actual
worst-case stopping thresholds. It is not merely an algebraic certificate
with those bounds supplied as assumptions. Supporting finite matrix
identities are reused from `MergedRpcdAudit/`.

Humans must still check the correspondence between the Lean definitions
and the intended mathematical statements. Lean does not parse or certify
the TeX, bibliography, literature comparisons, novelty, priority, or prose.
The concise complexity headlines are read with the regimes stated in the
body and formal theorems. Editorial revisions, such as the correction
`norm_Q(x)^2 = 2 f(x)` and calling the quadratic stopping estimate an
upper bound, do not alter the already checked core proofs.

No exact best leading constant, strict universal RPCD advantage over
RCD, or uniform near-`mu=1` RPCD Theta conclusion is asserted. Those
claims are not established by v5. Historical v3-only claims remain
available under `paper-v3`; they are not a substitute for this map.

The manuscript's formal-verification paragraph still mentions a
fixed-horizon comparison and a Euclidean obstruction. Those are retained
historical results in `MergedRpcdAudit/`, not new v5 manuscript claims.
The current v5 coverage is the table above. The first `paper-v5` snapshot
remains valid for its original manuscript hash; use `paper-v5-r1` to
identify this revised manuscript exactly.

`AxiomAudit.lean` prints logical dependencies of the principal endpoints.
No project-specific axioms, `sorry`, `admit`, or `native_decide` are used
in the v5 proof files.
