# Manuscript claim map

Checked manuscript: `RPCD-Paper-v6/RPCD-Paper-v6.tex`, reviewed 2026-12-06.
Repository: <https://github.com/xiao-li-hub/rpcd-lean-verification>.
Title: *Tight Complexity of Randomly Permuted Coordinate Descent*.
Authors: Xiao Li and Ruoyu Sun.

SHA-256 of the reviewed TeX:
`8ad51f6bfc8156a94b3708171e34cb90eb297da60bff017e4dd935ad750894ad`.
SHA-256 of `RPCD-Paper.bib`:
`cafdc66b144bb80589bf6fa319d8d237ac1729d182bfc85d4f1d09156a0488fb`.

The namespace `Rpcd.` is omitted below. Labels identify claims despite
changes in typeset numbering. All expectations are actual finite sums
for the stated sampling process, not unspecified quantities assumed to
satisfy the desired rate.

| Manuscript location | Kernel-checked declarations / module |
|---|---|
| Diagonal normalization; weighted strong convexity; coordinate steps | `WeightedModel.normalized`, `strong_parameter_iff`, `normalized_function_gap`, `update_conjugacy` — `Normalization.lean` |
| Uniform one-coordinate expected decrease with the original stepsizes `1/L_i` and the coarse Euclidean estimate | `weighted_rcd_one_step`, `norm_sq_div_le_weighted_sum` — `WeightedDescent.lean` |
| Maximum normalized Euclidean modulus, original weighted modulus, and condition-number comparison | `maximalParameter_isGreatest`, `le_maximalParameter_iff`, `normalized_maximalParameter_weighted`, `normalized_condition_comparison` — `ParameterNormalization.lean` |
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

The comparison paragraph also states the simplified order when
`t = log(1/eps)/mu >= 1` and `1/mu >= 1+delta` for a fixed `delta > 0`.
`StandardRegime.lean` checks this consequence directly.

The quadratic matrix hypotheses are stated directly as positive
definiteness, unit diagonal and `mu I <= Q` in quadratic-form order,
rather than choosing an eigenvalue-enumeration convention. `maximalParameter`
is the supremum of the admissible first-order lower parameters of a fixed
objective. In positive dimension it is attained under the normalized model.
`normalized_condition_comparison` proves that an original Euclidean parameter
`p > 0` implies `p / max_i L_i <= maximalParameter <= 1` after normalization
and `1 / maximalParameter <= (max_i L_i) / p`.

For the dimension-free supremum, the threshold `mu` is fixed across all
admitted functions. Membership requires the fixed function's maximal modulus
to be at least `mu`. In the manuscript this condition is `mu(f) >= mu`.
`le_maximalParameter_iff` proves its equivalence to the first-order lower
bound at the class threshold used in `NormalizedProblem`. The fixed-instance
contraction theorem takes `mu = mu(f)`. Since `1 - min(mu, 1/2)` is
nonincreasing in `mu`, an instance with `mu(f) >= mu` satisfies the common
contraction bound. The endpoint `mu(f) = 1` is covered separately by
`endpoint_orderedSweep_eq_zero` for every full permutation.

The norm corollary uses `sqrt(rho^K)`, equivalent to the printed
`rho^(K/2)`. The factor relating squared energy to objective is **2**:
`quadraticNorm_square` proves `norm_Q(x)^2 = 2 f(x)`.

## Formalization boundary

The theorems derive the expected function bounds and worst-case stopping
times from analytic hypotheses and finite sampling. Supporting matrix
identities are imported from `MergedRpcdAudit/`. The scope of the
complexity comparison is the two-sided order in the stated regimes.

The correspondence with the TeX and with the notation of the cited papers
is a mathematical reading of those sources. Bibliographic, historical and
novelty claims are outside the kernel check. `Rpcd/AxiomAudit.lean` prints
the logical dependencies of the principal formal statements.
