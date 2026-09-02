import MergedRpcdAudit.UpperBoundAlgebra
import MergedRpcdAudit.InverseGS
import MergedRpcdAudit.RateConstants
import MergedRpcdAudit.CovarianceAlgebra
import MergedRpcdAudit.EquicorrelationFull
import MergedRpcdAudit.RcdAlgebra
import MergedRpcdAudit.RcdPerturbation
import MergedRpcdAudit.RcdFull
import MergedRpcdAudit.EuclideanObstruction
import MergedRpcdAudit.Counterexamples
import MergedRpcdAudit.MinimaxBridges
import MergedRpcdAudit.FiniteIsotropicInitialization
import MergedRpcdAudit.EquicorrelationAsymptotics
import MergedRpcdAudit.RpcdLowerEndToEnd
import MergedRpcdAudit.RpcdParallelLower
import MergedRpcdAudit.RcdEuclideanEndToEnd
import MergedRpcdAudit.RpcdUpperEndToEnd
import MergedRpcdAudit.RpcdUpperMinimaxCorollary
import MergedRpcdAudit.RpcdRcdStrictComparison
import MergedRpcdAudit.FactorFour
import MergedRpcdAudit.RelaxedRrBridge

/-!
# Axiom audit for the headline certificates

Every declaration below is proved in Lean from Mathlib.  Building this file
prints the assumptions of the selected theorems; the expected output is
`[propext, Classical.choice, Quot.sound]` (or a subset), i.e. Mathlib's
standard logical foundations and no project-specific axioms.
-/

#print axioms MergedRpcdAudit.epoch_energy_identity
#print axioms MergedRpcdAudit.scaled_congruence_le_one
#print axioms MergedRpcdAudit.one_epoch_contraction_from_matrix_bounds
#print axioms MergedRpcdAudit.geometric_iteration

#print axioms MergedRpcdAudit.orderedLower_add_transpose
#print axioms MergedRpcdAudit.sum_permutations_by_first
#print axioms MergedRpcdAudit.conditionedAverage_exact
#print axioms MergedRpcdAudit.inverseGram_sum_by_first
#print axioms MergedRpcdAudit.conditionedAverage_lower_of_tail

#print axioms MergedRpcdAudit.rho_lt_chi
#print axioms MergedRpcdAudit.rpcd_neg_log_lower
#print axioms MergedRpcdAudit.rcd_exponential_upper_scalar

#print axioms MergedRpcdAudit.rpcd_covariance_coefficients
#print axioms MergedRpcdAudit.limitingIter_slow
#print axioms MergedRpcdAudit.limitingIter_parallel
#print axioms MergedRpcdAudit.geometric_lower_induction

#print axioms MergedRpcdAudit.equiSweepMatrix_conjugacy
#print axioms MergedRpcdAudit.sharp_all_permutation_energy_ratio
#print axioms MergedRpcdAudit.equiA_finite_formula
#print axioms MergedRpcdAudit.equiCovarianceMap_exact
#print axioms MergedRpcdAudit.equiSweep_normSq_bound

#print axioms MergedRpcdAudit.rcd_energy_drop
#print axioms MergedRpcdAudit.rcd_uniform_average_energy
#print axioms MergedRpcdAudit.slow_eigenvalue_first_order_coefficient
#print axioms MergedRpcdAudit.matrix_sq_ge_mu_matrix
#print axioms MergedRpcdAudit.rcd_expected_energy_nK_upper
#print axioms MergedRpcdAudit.rcdEqui_one_step_moments
#print axioms MergedRpcdAudit.rcdFiniteMoments_eq_matrix_pow
#print axioms MergedRpcdAudit.rcdDiscriminant_nonneg
#print axioms MergedRpcdAudit.rcd_eigenvalue_product
#print axioms MergedRpcdAudit.rcd_slow_characteristic
#print axioms MergedRpcdAudit.rcd_fast_characteristic
#print axioms MergedRpcdAudit.rcdSlowEigenvalue_zero
#print axioms MergedRpcdAudit.rcdFastEigenvalue_zero

#print axioms MergedRpcdAudit.bounded_second_average_to_first
#print axioms MergedRpcdAudit.no_fixed_epoch_from_sqrt_lower

#print axioms MergedRpcdAudit.slyQ_posDef
#print axioms MergedRpcdAudit.sly_mean_matrix_verified
#print axioms MergedRpcdAudit.sly_mean_strictly_expands

#print axioms MergedRpcdAudit.sharpQ_posDef
#print axioms MergedRpcdAudit.sharp_energy_ratio_exact
#print axioms MergedRpcdAudit.sharp_ratio_exceeds_rho

/-! End-to-end RPCD upper chain. -/
#print axioms MergedRpcdAudit.sweepPosition_energy_identity
#print axioms MergedRpcdAudit.resolventRemainder_scaled_le_one
#print axioms MergedRpcdAudit.averagedInverseGram_lower_fixedL
#print axioms MergedRpcdAudit.rpcdExpectedEnergy_exact
#print axioms MergedRpcdAudit.rpcdKEpochExpectedEnergy_sharp
#print axioms MergedRpcdAudit.rpcdKEpochExpectedEnergy_barRho
#print axioms MergedRpcdAudit.rpcdKEpochExpectedEnergy_barRho_le_epsilon

/-! End-to-end RPCD slow/simplex worst-case lower chain. -/
#print axioms MergedRpcdAudit.equiSweepMatrix_finRange_eq_equiT
#print axioms MergedRpcdAudit.equiPermutationTwirl_eq_exchangeable
#print axioms MergedRpcdAudit.equiPermutationCovarianceIter_covarianceUV
#print axioms MergedRpcdAudit.equiPermutationExpectedOuter_eq_covarianceIter
#print axioms MergedRpcdAudit.equiA_normalized_tendsto
#print axioms MergedRpcdAudit.equiCoefficients_tendsto
#print axioms MergedRpcdAudit.simplexAverageExpectedRatio_tendsto
#print axioms MergedRpcdAudit.rpcd_uniform_factor_ge_slow

/-! End-to-end RPCD parallel lower chain and combined worst-case factor. -/
#print axioms MergedRpcdAudit.equiParallelExpectedRatio_tendsto
#print axioms MergedRpcdAudit.rpcd_uniform_factor_ge_parallel
#print axioms MergedRpcdAudit.rpcd_uniform_factor_ge_two_constructions
#print axioms MergedRpcdAudit.universal_one_epoch_decrease_coefficient_le

/-! End-to-end RCD comparison and Euclidean obstruction. -/
#print axioms MergedRpcdAudit.rcdFunctionValueRatioMoment_nK_tendsto
#print axioms MergedRpcdAudit.rcd_limit_le_of_deterministic_dimensionwise_upper
#print axioms MergedRpcdAudit.rpcd_relative_expected_energy_eq_simplexAverage
#print axioms MergedRpcdAudit.eventually_every_zero_sum_unit_rpcd_strictly_better_than_rcd
#print axioms MergedRpcdAudit.eventually_exists_simplex_rpcd_strictly_better_than_rcd
#print axioms MergedRpcdAudit.equiPermutationExpected_normSq_div_eq_covarianceIter_fst
#print axioms MergedRpcdAudit.eventually_equiExpectedEuclideanRatio_sqrt_lower
#print axioms MergedRpcdAudit.no_dimension_free_equiExpectedEuclideanRatio

/-! Factor-four worst-case accuracy-threshold comparison. -/
#print axioms MergedRpcdAudit.kappa_rpcd_neg_log_lower
#print axioms MergedRpcdAudit.ceil_rpcdKappaThreshold_le_four_ceil_rcdKappaLowerThreshold
#print axioms MergedRpcdAudit.factor_four_stopping_time_of_bounds

/-! Random-reshuffling-to-exact-RPCD transfer algebra. -/
#print axioms MergedRpcdAudit.aggregate_component_energy_lower_bounds
#print axioms MergedRpcdAudit.epoch_budget_of_component_bounds
#print axioms MergedRpcdAudit.exact_step_norm_ge_of_expansion
#print axioms MergedRpcdAudit.exact_drop_ge_relaxed_drop_fraction
#print axioms MergedRpcdAudit.exact_drop_ge_relaxed_drop_fraction_of_expansion
#print axioms MergedRpcdAudit.exact_contraction_one_sixth_from_epoch_budget
#print axioms MergedRpcdAudit.inverse_relaxedRrTransferGain_one_sixth
