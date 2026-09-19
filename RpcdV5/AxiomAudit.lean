import RpcdV5.Normalization
import RpcdV5.WorstCase
import RpcdV5.StandardRegime
import RpcdV5.QuadraticMoments
import RpcdV5.QuadraticWorstCase
import RpcdV5.QuadraticBound
import RpcdV5.Endpoint

/-! Expected foundations only: propext, Classical.choice, Quot.sound.
There must be no sorryAx or project-specific axioms. -/

#print axioms RpcdV5.WeightedModel.normalized
#print axioms RpcdV5.strong_parameter_iff
#print axioms RpcdV5.update_conjugacy
#print axioms RpcdV5.exists_restricted_min
#print axioms RpcdV5.restricted_min_unique
#print axioms RpcdV5.restricted_min_optimality
#print axioms RpcdV5.envelope_eq_sInf
#print axioms RpcdV5.envelope_transfer
#print axioms RpcdV5.gap_transfer
#print axioms RpcdV5.remainder_sum_nonneg
#print axioms RpcdV5.full_gap_strong_convexity
#print axioms RpcdV5.sweepAverage_univ_permutations
#print axioms RpcdV5.moreau_random_sweep
#print axioms RpcdV5.rpcd_expected_upper
#print axioms RpcdV5.sparse_rpcd_expected_ratio
#print axioms RpcdV5.Model.rcd_epoch_upper
#print axioms RpcdV5.rpcd_benchmark_complexity
#print axioms RpcdV5.rcd_benchmark_complexity
#print axioms RpcdV5.rpcd_complexity_uniform_constants
#print axioms RpcdV5.rcd_complexity_uniform_constants
#print axioms RpcdV5.rpcd_complexity_standard_regime
#print axioms RpcdV5.rcd_complexity_standard_regime
#print axioms RpcdV5.quadratic_expected_squared_norm
#print axioms RpcdV5.quadratic_expected_norm
#print axioms RpcdV5.quadraticRpcdWorstCase_bounds
#print axioms RpcdV5.quadraticRpcd_complexity_bounds
#print axioms RpcdV5.quadratic_gap_resolvent
#print axioms RpcdV5.quadratic_actual_sweep_eq_rpcdEpoch
#print axioms RpcdV5.averagedInverseGram_psd_regularized
#print axioms RpcdV5.averagedEpochEnergyMatrix_psd_regularized
#print axioms RpcdV5.random_sweep_comparison
#print axioms RpcdV5.weakly_convex_random_sweep
#print axioms RpcdV5.Model.parameter_le_one
#print axioms RpcdV5.endpoint_orderedSweep_eq_zero
#print axioms RpcdV5.endpoint_one_epoch_expected
