import Rpcd.Normalization
import Rpcd.ParameterNormalization
import Rpcd.WeightedDescent
import Rpcd.WorstCase
import Rpcd.StandardRegime
import Rpcd.QuadraticMoments
import Rpcd.QuadraticWorstCase
import Rpcd.QuadraticBound
import Rpcd.Endpoint

/-! Expected foundations only: propext, Classical.choice, Quot.sound.
There must be no sorryAx or project-specific axioms. -/

#print axioms Rpcd.WeightedModel.normalized
#print axioms Rpcd.weighted_rcd_one_step
#print axioms Rpcd.norm_sq_div_le_weighted_sum
#print axioms Rpcd.maximalParameter_isGreatest
#print axioms Rpcd.le_maximalParameter_iff
#print axioms Rpcd.normalized_maximalParameter_weighted
#print axioms Rpcd.normalized_condition_comparison
#print axioms Rpcd.strong_parameter_iff
#print axioms Rpcd.update_conjugacy
#print axioms Rpcd.exists_restricted_min
#print axioms Rpcd.restricted_min_unique
#print axioms Rpcd.restricted_min_optimality
#print axioms Rpcd.envelope_eq_sInf
#print axioms Rpcd.envelope_transfer
#print axioms Rpcd.gap_transfer
#print axioms Rpcd.remainder_sum_nonneg
#print axioms Rpcd.full_gap_strong_convexity
#print axioms Rpcd.sweepAverage_univ_permutations
#print axioms Rpcd.moreau_random_sweep
#print axioms Rpcd.rpcd_expected_upper
#print axioms Rpcd.sparse_rpcd_expected_ratio
#print axioms Rpcd.Model.rcd_epoch_upper
#print axioms Rpcd.rpcd_benchmark_complexity
#print axioms Rpcd.rcd_benchmark_complexity
#print axioms Rpcd.rpcd_complexity_uniform_constants
#print axioms Rpcd.rcd_complexity_uniform_constants
#print axioms Rpcd.rpcd_complexity_standard_regime
#print axioms Rpcd.rcd_complexity_standard_regime
#print axioms Rpcd.quadratic_expected_squared_norm
#print axioms Rpcd.quadratic_expected_norm
#print axioms Rpcd.quadraticRpcdWorstCase_bounds
#print axioms Rpcd.quadraticRpcd_complexity_bounds
#print axioms Rpcd.quadratic_gap_resolvent
#print axioms Rpcd.quadratic_actual_sweep_eq_rpcdEpoch
#print axioms Rpcd.averagedInverseGram_psd_regularized
#print axioms Rpcd.averagedEpochEnergyMatrix_psd_regularized
#print axioms Rpcd.random_sweep_comparison
#print axioms Rpcd.weakly_convex_random_sweep
#print axioms Rpcd.Model.parameter_le_one
#print axioms Rpcd.endpoint_orderedSweep_eq_zero
#print axioms Rpcd.endpoint_one_epoch_expected
