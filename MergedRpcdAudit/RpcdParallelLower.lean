import Mathlib
import MergedRpcdAudit.RpcdLowerEndToEnd

/-!
# Complementary all-ones RPCD lower construction

This module verifies the second worst-case lower construction in the paper.
The initialization is the deterministic all-ones vector, and expectations
are the exact nested finite averages over independent uniform permutations.
-/

namespace MergedRpcdAudit

open Matrix BigOperators Filter Topology

noncomputable section

/-! ## Normalized covariance state -/

/-- The covariance coordinates appropriate for the all-ones construction:
`y = u/n` and the already normalized total moment `v`. -/
def equiParallelState (mu : ℝ) (n K : ℕ) : ℝ × ℝ :=
  let uv := equiCovarianceIter mu n K (1, 1)
  (uv.1 / (n : ℝ), uv.2)

/-- One exact covariance update in `(u/n,v)` coordinates is the rescaled
covariance map already used for the slow-space construction. -/
theorem equiCovarianceMap_parallel_rescaled
    {n : ℕ} (hn : 2 ≤ n) (mu u v : ℝ) :
    ((equiCovarianceMap mu n (u, v)).1 / (n : ℝ),
        (equiCovarianceMap mu n (u, v)).2) =
      equiRescaledCovarianceMap mu n (u / (n : ℝ), v) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  unfold equiCovarianceMap equiRescaledCovarianceMap equiCoeffA
    equiCoeffBHat equiCoeffCHat equiCoeffD
  dsimp only
  apply Prod.ext <;> dsimp only <;> field_simp [hn0, hn1]

/-- Exact finite-dimensional identification of the normalized all-ones
state with the rescaled covariance iterator from `(1/n,1)`. -/
theorem equiParallelState_eq_rescaledIter
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) : ∀ K,
    equiParallelState mu n K =
      equiRescaledCovarianceIter mu n K (1 / (n : ℝ), 1) := by
  intro K
  induction K with
  | zero =>
      simp [equiParallelState, equiCovarianceIter,
        equiRescaledCovarianceIter]
  | succ K ih =>
      unfold equiParallelState at ih ⊢
      dsimp only
      rw [equiCovarianceIter_succ_forward,
        equiRescaledCovarianceIter_succ]
      rw [equiCovarianceMap_parallel_rescaled hn]
      exact congrArg (equiRescaledCovarianceMap mu n) ih

/-! ## Fixed-horizon convergence with a varying initial state -/

/-- The fixed-horizon rescaled covariance convergence remains valid when
the initial state varies with dimension and converges. -/
theorem equiRescaledCovarianceIter_tendsto_varying
    (mu r : ℝ)
    (ha : Tendsto (equiCoeffA mu) atTop (𝓝 r))
    (hb : Tendsto (equiCoeffBHat mu) atTop (𝓝 r))
    (hc : Tendsto (equiCoeffCHat mu) atTop (𝓝 0))
    (hd : Tendsto (equiCoeffD mu) atTop (𝓝 0))
    {z : ℕ → ℝ × ℝ} {z0 : ℝ × ℝ}
    (hz : Tendsto z atTop (𝓝 z0)) : ∀ K,
    Tendsto (fun n => equiRescaledCovarianceIter mu n K (z n)) atTop
      (𝓝 (limitingIter r K z0)) := by
  intro K
  induction K with
  | zero => simpa [equiRescaledCovarianceIter, limitingIter] using hz
  | succ K ih =>
      have ihfst : Tendsto
          (fun n => (equiRescaledCovarianceIter mu n K (z n)).1) atTop
          (𝓝 (limitingIter r K z0).1) := by
        rw [nhds_prod_eq] at ih
        exact ih.fst
      have ihsnd : Tendsto
          (fun n => (equiRescaledCovarianceIter mu n K (z n)).2) atTop
          (𝓝 (limitingIter r K z0).2) := by
        rw [nhds_prod_eq] at ih
        exact ih.snd
      rw [show 𝓝 (limitingIter r (K + 1) z0) =
          𝓝 (limitingStep r (limitingIter r K z0)) by rfl,
        nhds_prod_eq]
      simpa [equiRescaledCovarianceIter, equiRescaledCovarianceMap,
        limitingStep] using
        ((ha.mul ihfst).add (hb.mul ihsnd)).prodMk
          ((hc.mul ihfst).add (hd.mul ihsnd))

theorem limitingIter_parallel_of_pos (r : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    limitingIter r K (0, 1) = (r ^ K, 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  simpa [Nat.add_comm] using limitingIter_parallel r j

/-- For every fixed positive number of epochs, the normalized all-ones
covariance state converges to `(rho^K,0)`. -/
theorem equiParallelState_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun n => equiParallelState mu n K) atTop
      (𝓝 ((rho mu) ^ K, 0)) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiCoefficients_tendsto hmu hmu1
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hz : Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ), (1 : ℝ))) atTop
      (𝓝 ((0 : ℝ), (1 : ℝ))) := by
    rw [nhds_prod_eq]
    exact hinv.prodMk tendsto_const_nhds
  have hiter := equiRescaledCovarianceIter_tendsto_varying
    mu (rho mu) ha hb hc hd
      (z := fun n : ℕ => ((1 : ℝ) / (n : ℝ), (1 : ℝ)))
      (z0 := ((0 : ℝ), (1 : ℝ))) hz K
  rw [limitingIter_parallel_of_pos (rho mu) hK] at hiter
  apply Tendsto.congr'
    (show (fun n => equiRescaledCovarianceIter mu n K
        (1 / (n : ℝ), 1)) =ᶠ[atTop]
      (fun n => equiParallelState mu n K) by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (equiParallelState_eq_rescaledIter hn mu K).symm)
  exact hiter

/-! ## The exact finite expected-energy ratio -/

/-- The all-ones outer product is the exchangeable covariance state
`(u,v)=(1,1)`. -/
theorem vecMulVec_equiOnes_eq_covarianceUV_parallel
    {n : ℕ} (hn : 2 ≤ n) :
    Matrix.vecMulVec (equiOnes : Fin n → ℝ) equiOnes =
      equiCovarianceUV n 1 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  unfold equiCovarianceUV equiExchangeableCovariance
  ext i j
  simp only [Matrix.vecMulVec, equiOnes, mul_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.one_apply]
  field_simp [hn1]
  ring

/-- Exact starting energy of the all-ones vector. -/
theorem equiEnergy_equiOnes {n : ℕ} (mu : ℝ) :
    equiEnergy mu (equiOnes : Fin n → ℝ) =
      mu * (n : ℝ) + (1 - mu) * (n : ℝ) ^ 2 := by
  simp [equiEnergy, equiNormSq, equiVecSum, equiOnes]

/-- Exact expected energy after `K` independent random-permutation epochs,
expressed in the normalized all-ones covariance state. -/
theorem equiParallelExpectedEnergy_exact {n : ℕ} (hn : 2 ≤ n)
    (mu : ℝ) (K : ℕ) :
    equiPermutationExpectedEnergy mu K (equiOnes : Fin n → ℝ) =
      let yz := equiParallelState mu n K
      mu * (n : ℝ) ^ 2 * yz.1 +
        (1 - mu) * (n : ℝ) ^ 2 * yz.2 := by
  let uv := equiCovarianceIter mu n K (1, 1)
  have houter := equiPermutationExpectedOuter_eq_covarianceIter
    (n := n) mu K (equiOnes : Fin n → ℝ)
  rw [vecMulVec_equiOnes_eq_covarianceUV_parallel hn,
    equiPermutationCovarianceIter_covarianceUV hn] at houter
  rw [equiPermutationExpectedEnergy_eq_outer_moments, houter,
    trace_equiCovarianceUV hn, matrixTotal_equiCovarianceUV hn]
  dsimp only [equiParallelState]
  change mu * ((n : ℝ) * uv.1) +
      (1 - mu) * ((n : ℝ) ^ 2 * uv.2) =
    mu * (n : ℝ) ^ 2 * (uv.1 / (n : ℝ)) +
      (1 - mu) * (n : ℝ) ^ 2 * uv.2
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

/-- Actual relative expected function-value/energy ratio for the all-ones
RPCD construction. -/
def equiParallelExpectedRatio (mu : ℝ) (K n : ℕ) : ℝ :=
  equiPermutationExpectedEnergy mu K (equiOnes : Fin n → ℝ) /
    equiEnergy mu (equiOnes : Fin n → ℝ)

/-- Exact finite-dimensional formula for the all-ones relative expected
energy.  The denominator is the normalized starting energy. -/
theorem equiParallelExpectedRatio_exact {n : ℕ} (hn : 2 ≤ n)
    (mu : ℝ) (K : ℕ) :
    equiParallelExpectedRatio mu K n =
      let yz := equiParallelState mu n K
      (mu * yz.1 + (1 - mu) * yz.2) /
        ((1 - mu) + mu / (n : ℝ)) := by
  rw [equiParallelExpectedRatio, equiParallelExpectedEnergy_exact hn,
    equiEnergy_equiOnes]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only
  field_simp [hn0]
  ring

/-! ## Limit and worst-case consequence -/

/-- Scalar identity converting the raw limit of the normalized energy
formula into the paper's `tau * rho^(K-1)` factor. -/
theorem parallel_raw_limit_eq_tau_rho
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    mu * (rho mu) ^ K / (1 - mu) =
      tau mu * (rho mu) ^ (K - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  simp only [Nat.add_sub_cancel_left]
  rw [add_comm 1 j, pow_succ]
  unfold rho tau
  have hminus : 1 - mu ≠ 0 := by linarith
  have hplus : 1 + mu ≠ 0 := by positivity
  field_simp [hminus, hplus]

/-- For every fixed positive epoch count, the actual nested finite-
permutation relative expected energy from the all-ones initialization
converges to the complementary factor `tau * rho^(K-1)`. -/
theorem equiParallelExpectedRatio_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun n => equiParallelExpectedRatio mu K n) atTop
      (𝓝 (tau mu * (rho mu) ^ (K - 1))) := by
  have hyz := equiParallelState_tendsto hmu hmu1 hK
  rw [nhds_prod_eq] at hyz
  have hy : Tendsto (fun n => (equiParallelState mu n K).1) atTop
      (𝓝 ((rho mu) ^ K)) := hyz.fst
  have hz : Tendsto (fun n => (equiParallelState mu n K).2) atTop
      (𝓝 0) := hyz.snd
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop
      (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto
      (fun n => mu * (equiParallelState mu n K).1 +
        (1 - mu) * (equiParallelState mu n K).2) atTop
      (𝓝 (mu * (rho mu) ^ K + (1 - mu) * 0)) :=
    (tendsto_const_nhds.mul hy).add (tendsto_const_nhds.mul hz)
  have hden : Tendsto
      (fun n : ℕ => (1 - mu) + mu * ((1 : ℝ) / (n : ℝ))) atTop
      (𝓝 ((1 - mu) + mu * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hquot := hnum.div hden (by linarith : (1 - mu) + mu * 0 ≠ 0)
  have hformula : Tendsto
      (fun n =>
        (mu * (equiParallelState mu n K).1 +
          (1 - mu) * (equiParallelState mu n K).2) /
            ((1 - mu) + mu / (n : ℝ))) atTop
      (𝓝 (mu * (rho mu) ^ K / (1 - mu))) := by
    convert hquot using 1 <;>
      try simp only [one_div, mul_zero, add_zero]
    ext n
    rfl
  rw [parallel_raw_limit_eq_tau_rho hmu hmu1 hK] at hformula
  apply Tendsto.congr'
    (show (fun n =>
        (mu * (equiParallelState mu n K).1 +
          (1 - mu) * (equiParallelState mu n K).2) /
            ((1 - mu) + mu / (n : ℝ))) =ᶠ[atTop]
      (fun n => equiParallelExpectedRatio mu K n) by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (equiParallelExpectedRatio_exact hn mu K).symm)
  exact hformula

/-- Every number strictly below the complementary limit is exceeded by an
actual finite-dimensional deterministic all-ones RPCD instance. -/
theorem exists_parallel_rpcd_ratio_gt
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hR : R < tau mu * (rho mu) ^ (K - 1)) :
    ∃ n : ℕ, 2 ≤ n ∧ R < equiParallelExpectedRatio mu K n := by
  have hlim := equiParallelExpectedRatio_tendsto hmu hmu1 hK
  have hevent : ∀ᶠ n : ℕ in atTop,
      R < equiParallelExpectedRatio mu K n :=
    hlim.eventually_const_lt hR
  obtain ⟨n, hratio, hn⟩ := (hevent.and (eventually_ge_atTop 2)).exists
  exact ⟨n, hn, hratio⟩

/-- A dimensionwise upper bound on the deterministic all-ones ratios must
dominate the complementary limiting factor. -/
theorem rpcd_parallel_limit_le_of_dimensionwise_upper
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hupper : ∀ n : ℕ, 2 ≤ n → equiParallelExpectedRatio mu K n ≤ R) :
    tau mu * (rho mu) ^ (K - 1) ≤ R := by
  apply le_of_tendsto (equiParallelExpectedRatio_tendsto hmu hmu1 hK)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact hupper n hn

/-- In particular, any factor uniform over every deterministic start and
every dimension is at least the complementary all-ones limit. -/
theorem rpcd_uniform_factor_ge_parallel
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hupper : ∀ {n : ℕ} (_hn : 2 ≤ n) (x : Fin n → ℝ),
      equiPermutationExpectedEnergy mu K x / equiEnergy mu x ≤ R) :
    tau mu * (rho mu) ^ (K - 1) ≤ R := by
  apply rpcd_parallel_limit_le_of_dimensionwise_upper hmu hmu1 hK
  intro n hn
  exact hupper hn (equiOnes : Fin n → ℝ)

/-- Combining the simplex and all-ones deterministic constructions gives
the paper's full sharp worst-case lower factor. -/
theorem rpcd_uniform_factor_ge_two_constructions
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hupper : ∀ {n : ℕ} (_hn : 2 ≤ n) (x : Fin n → ℝ),
      equiPermutationExpectedEnergy mu K x / equiEnergy mu x ≤ R) :
    (rho mu) ^ (K - 1) * max (rho mu) (tau mu) ≤ R := by
  have hslow : (rho mu) ^ K ≤ R :=
    rpcd_uniform_factor_ge_slow hmu hmu1 K R
      (fun hn x _ _ => hupper hn x)
  have hparallel : tau mu * (rho mu) ^ (K - 1) ≤ R :=
    rpcd_uniform_factor_ge_parallel hmu hmu1 hK hupper
  calc
    (rho mu) ^ (K - 1) * max (rho mu) (tau mu) =
        max ((rho mu) ^ K) (tau mu * (rho mu) ^ (K - 1)) :=
      (two_lower_constructions_max K hK (rho_pos hmu hmu1).le).symm
    _ ≤ R := max_le hslow hparallel

/-- Any dimension-uniform one-epoch energy decrease coefficient is bounded
by the two equicorrelation constructions.  This is the scalar core of the
manuscript's necessary-coefficient proposition. -/
theorem universal_one_epoch_decrease_coefficient_le
    {mu c : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (hupper : ∀ {n : ℕ} (_hn : 2 ≤ n) (x : Fin n → ℝ),
      equiPermutationExpectedEnergy mu 1 x / equiEnergy mu x ≤ 1 - c) :
    c ≤ min (2 * mu) 1 / (1 + mu) := by
  have hmax : max (rho mu) (tau mu) ≤ 1 - c := by
    simpa using
      (rpcd_uniform_factor_ge_two_constructions
        hmu hmu1 (K := 1) (by norm_num) hupper)
  have hrho : rho mu ≤ 1 - c := (le_max_left _ _).trans hmax
  have htau : tau mu ≤ 1 - c := (le_max_right _ _).trans hmax
  have hcrho : c ≤ 1 - rho mu := by linarith
  have hctau : c ≤ 1 - tau mu := by linarith
  rw [one_sub_rho hmu] at hcrho
  rw [one_sub_tau hmu] at hctau
  have hc : c ≤ min (2 * mu / (1 + mu)) (1 / (1 + mu)) :=
    le_min hcrho hctau
  rwa [min_candidate_coeff hmu] at hc

end

end MergedRpcdAudit
