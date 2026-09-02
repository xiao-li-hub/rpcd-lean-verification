import Mathlib
import MergedRpcdAudit.RcdEuclideanEndToEnd

/-!
# Strict fixed-horizon RPCD--RCD comparison on the common equicorrelation family

For fixed `0 < mu < 1` and a positive epoch count `K`, this module compares
the actual finite RPCD expectation after `K` random-permutation epochs with
the actual finite RCD expectation after `nK` independent coordinate updates.
Both algorithms use the same equicorrelation quadratic and the same relative
expected-energy metric.  (The factor `1/2` in the usual quadratic objective
cancels from both ratios.)

The proof first compares the two finite averages over the regular-simplex
family.  Their fixed-horizon limits are respectively `rho(mu)^K` and
`chi(mu)^K`, with `rho(mu) < chi(mu)`.  Permutation symmetry then shows that
each finite-dimensional relative expectation is constant over all unit
zero-sum initializations.  Thus the eventual strict comparison holds for
every such deterministic initialization, not merely for a vector selected
by averaging.
-/

namespace MergedRpcdAudit

open Matrix BigOperators Filter Topology

noncomputable section

/-- The RCD quadratic energy is definitionally the same equicorrelation
energy used in the RPCD development. -/
theorem energy_rcdEquiQ_eq_equiEnergy
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (x : ι → ℝ) :
    energy (rcdEquiQ mu) x = equiEnergy mu x := by
  rw [rcdEquiQ_energy]
  rfl

/-- On every unit zero-sum vector, the actual finite RCD relative expected
energy equals the exact two-moment scalar expression.  The denominator is
written as `equiEnergy` so the later comparison has literally the same
convergence metric on both sides. -/
theorem rcd_relative_expected_energy_eq_scalarMoment
    {n : ℕ} (hn : 2 ≤ n) {mu : ℝ} (hmu : mu ≠ 0)
    (t : ℕ) (x : Fin n → ℝ)
    (hnorm : equiNormSq x = 1) (hsum : equiVecSum x = 0) :
    rcdExpectedEnergy (rcdEquiQ mu) t x / equiEnergy mu x =
      rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) t := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnorm' : normSq x = 1 := by
    simpa [normSq, equiNormSq] using hnorm
  have hsum' : vecSum x = 0 := by
    simpa [vecSum, equiVecSum] using hsum
  rw [← energy_rcdEquiQ_eq_equiEnergy]
  simpa using rcd_function_ratio_eq_scalarMoment hmu t x hnorm' hsum'

/-- Relabelling the starting vector simply left-translates the uniformly
sampled epoch permutation and relabels the output. -/
theorem equiPermutationEpochStep_relabel {n : ℕ}
    (mu : ℝ) (tau sigma : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    equiPermutationEpochStep mu sigma (permuteVec tau x) =
      permuteVec tau
        (equiPermutationEpochStep mu (tau.symm * sigma) x) := by
  have horder :
      (((List.finRange n).map (tau.symm * sigma)).map tau) =
        (List.finRange n).map sigma := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    simp
  unfold equiPermutationEpochStep
  rw [← horder]
  exact (equiSweep_equivariant mu tau
    ((List.finRange n).map (tau.symm * sigma)) x).symm

/-- Uniform averaging over the permutation group is invariant under left
translation. -/
theorem finiteUniformAverage_perm_mulLeft
    {n : ℕ} (tau : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n) → ℝ) :
    finiteUniformAverage (fun sigma => f (tau * sigma)) =
      finiteUniformAverage f := by
  unfold finiteUniformAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft tau) f

/-- The nested finite RPCD expectation of equicorrelation energy is invariant
under every simultaneous relabelling of the initialization. -/
theorem equiFiniteMarkovEnergy_permute {n : ℕ} (mu : ℝ) :
    ∀ K (x : Fin n → ℝ) (tau : Equiv.Perm (Fin n)),
      finiteMarkovAverage (equiPermutationEpochStep mu) K (equiEnergy mu)
          (permuteVec tau x) =
        finiteMarkovAverage (equiPermutationEpochStep mu) K
          (equiEnergy mu) x := by
  intro K
  induction K with
  | zero =>
      intro x tau
      simp only [finiteMarkovAverage_zero]
      exact equiEnergy_permute mu tau x
  | succ K ih =>
      intro x tau
      simp only [finiteMarkovAverage_succ]
      calc
        finiteUniformAverage (fun sigma : Equiv.Perm (Fin n) =>
            finiteMarkovAverage (equiPermutationEpochStep mu) K (equiEnergy mu)
              (equiPermutationEpochStep mu sigma (permuteVec tau x))) =
          finiteUniformAverage (fun sigma : Equiv.Perm (Fin n) =>
            finiteMarkovAverage (equiPermutationEpochStep mu) K (equiEnergy mu)
              (permuteVec tau
                (equiPermutationEpochStep mu (tau.symm * sigma) x))) := by
              congr 1
              funext sigma
              rw [equiPermutationEpochStep_relabel]
        _ = finiteUniformAverage (fun sigma : Equiv.Perm (Fin n) =>
            finiteMarkovAverage (equiPermutationEpochStep mu) K (equiEnergy mu)
              (equiPermutationEpochStep mu (tau.symm * sigma) x)) := by
              congr 1
              funext sigma
              exact ih _ tau
        _ = finiteUniformAverage (fun sigma : Equiv.Perm (Fin n) =>
            finiteMarkovAverage (equiPermutationEpochStep mu) K (equiEnergy mu)
              (equiPermutationEpochStep mu sigma x)) := by
              exact finiteUniformAverage_perm_mulLeft tau.symm
                (fun gamma : Equiv.Perm (Fin n) =>
                  finiteMarkovAverage (equiPermutationEpochStep mu) K
                    (equiEnergy mu) (equiPermutationEpochStep mu gamma x))

/-- The actual finite RPCD expected energy is permutation invariant. -/
theorem equiPermutationExpectedEnergy_permute {n : ℕ}
    (mu : ℝ) (K : ℕ) (tau : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    equiPermutationExpectedEnergy mu K (permuteVec tau x) =
      equiPermutationExpectedEnergy mu K x := by
  exact equiFiniteMarkovEnergy_permute mu K x tau

/-- The finite permutation-orbit covariance of any unit vector in `1⊥` is
the regular-simplex covariance. -/
theorem permutedOuterAverage_eq_simplexCovariance
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hnorm : equiNormSq x = 1) (hsum : equiVecSum x = 0) :
    finiteUniformMatrixAverage (fun tau : Equiv.Perm (Fin n) =>
      Matrix.vecMulVec (permuteVec tau x) (permuteVec tau x)) =
      simplexCovariance n := by
  have hdot : dotProduct x x = equiNormSq x := by
    simp [dotProduct, equiNormSq, pow_two]
  calc
    finiteUniformMatrixAverage (fun tau : Equiv.Perm (Fin n) =>
        Matrix.vecMulVec (permuteVec tau x) (permuteVec tau x)) =
      equiPermutationTwirl (Matrix.vecMulVec x x) := by
        ext i j
        rw [equiPermutationTwirl_apply]
        rfl
    _ = equiCovarianceUV n (1 / (n : ℝ)) 0 := by
        rw [equiPermutationTwirl_eq_covarianceUV hn,
          Matrix.trace_vecMulVec, hdot, hnorm,
          matrixTotal_vecMulVec, hsum]
        simp
    _ = simplexCovariance n := (simplexCovariance_eq_covarianceUV hn).symm

/-- Exact RPCD expected energy is the same on every unit initialization in
`1⊥`; the simplex average is a finite certificate of that common value. -/
theorem rpcd_expected_energy_eq_simplexAverage
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ) (x : Fin n → ℝ)
    (hnorm : equiNormSq x = 1) (hsum : equiVecSum x = 0) :
    equiPermutationExpectedEnergy mu K x =
      finiteUniformAverage (fun i : Fin n =>
        equiPermutationExpectedEnergy mu K (simplexInit i)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  calc
    equiPermutationExpectedEnergy mu K x =
        finiteUniformAverage (fun tau : Equiv.Perm (Fin n) =>
          equiPermutationExpectedEnergy mu K (permuteVec tau x)) := by
      rw [show (fun tau : Equiv.Perm (Fin n) =>
          equiPermutationExpectedEnergy mu K (permuteVec tau x)) =
          fun _ => equiPermutationExpectedEnergy mu K x by
        funext tau
        exact equiPermutationExpectedEnergy_permute mu K tau x]
      exact (finiteUniformAverage_const _).symm
    _ = finiteUniformAverage (fun i : Fin n =>
        equiPermutationExpectedEnergy mu K (simplexInit i)) := by
      rw [finiteAverage_expectedEnergy_eq_outer_moments,
        finiteAverage_expectedEnergy_eq_outer_moments,
        finiteMatrixAverage_expectedOuter_eq_covarianceIter,
        finiteMatrixAverage_expectedOuter_eq_covarianceIter,
        permutedOuterAverage_eq_simplexCovariance hn x hnorm hsum,
        finiteUniformMatrixAverage_simplex_outer]

/-- Pairwise form of the RPCD symmetry statement: all unit vectors in `1⊥`
have exactly the same finite expected energy. -/
theorem rpcd_expected_energy_eq_on_unit_zero_sum
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ)
    (x y : Fin n → ℝ)
    (hxnorm : equiNormSq x = 1) (hxsum : equiVecSum x = 0)
    (hynorm : equiNormSq y = 1) (hysum : equiVecSum y = 0) :
    equiPermutationExpectedEnergy mu K x =
      equiPermutationExpectedEnergy mu K y := by
  rw [rpcd_expected_energy_eq_simplexAverage hn mu K x hxnorm hxsum,
    rpcd_expected_energy_eq_simplexAverage hn mu K y hynorm hysum]

/-- Every unit zero-sum initialization has exactly the simplex-averaged RPCD
relative expected energy. -/
theorem rpcd_relative_expected_energy_eq_simplexAverage
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ) (x : Fin n → ℝ)
    (hnorm : equiNormSq x = 1) (hsum : equiVecSum x = 0) :
    equiPermutationExpectedEnergy mu K x / equiEnergy mu x =
      simplexAverageExpectedRatio mu K n := by
  have henergy : equiEnergy mu x = mu := by
    unfold equiEnergy
    rw [hnorm, hsum]
    ring
  rw [henergy, rpcd_expected_energy_eq_simplexAverage hn mu K x hnorm hsum]
  unfold simplexAverageExpectedRatio finiteUniformAverage
  rw [show (∑ i : Fin n,
      equiPermutationExpectedEnergy mu K (simplexInit i) / mu) =
      (∑ i : Fin n, equiPermutationExpectedEnergy mu K (simplexInit i)) / mu by
    simpa using (Finset.sum_div (s := Finset.univ)
      (f := fun i : Fin n =>
        equiPermutationExpectedEnergy mu K (simplexInit i)) mu).symm]
  ring

/-- Pairwise RCD analogue: on the same equicorrelation quadratic, all unit
vectors in `1⊥` have the same finite expected energy. -/
theorem rcd_expected_energy_eq_on_unit_zero_sum
    {n : ℕ} (hn : 2 ≤ n) {mu : ℝ} (hmu : mu ≠ 0) (t : ℕ)
    (x y : Fin n → ℝ)
    (hxnorm : equiNormSq x = 1) (hxsum : equiVecSum x = 0)
    (hynorm : equiNormSq y = 1) (hysum : equiVecSum y = 0) :
    rcdExpectedEnergy (rcdEquiQ mu) t x =
      rcdExpectedEnergy (rcdEquiQ mu) t y := by
  have hxenergy : equiEnergy mu x = mu := by
    unfold equiEnergy
    rw [hxnorm, hxsum]
    ring
  have hyenergy : equiEnergy mu y = mu := by
    unfold equiEnergy
    rw [hynorm, hysum]
    ring
  have hx := rcd_relative_expected_energy_eq_scalarMoment
    hn hmu t x hxnorm hxsum
  have hy := rcd_relative_expected_energy_eq_scalarMoment
    hn hmu t y hynorm hysum
  rw [hxenergy] at hx
  rw [hyenergy] at hy
  exact mul_right_cancel₀ hmu
    ((div_eq_div_iff hmu hmu).mp (hx.trans hy.symm))

/-- Every simplex vertex has the same actual RCD relative expectation, hence
its finite average is exactly the RCD scalar moment. -/
theorem simplexAverageRcdExpectedRatio_exact
    {n : ℕ} (hn : 2 ≤ n) {mu : ℝ} (hmu : mu ≠ 0) (K : ℕ) :
    finiteUniformAverage (fun i : Fin n =>
      rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
        equiEnergy mu (simplexInit i)) =
      rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpoint : ∀ i : Fin n,
      rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
          equiEnergy mu (simplexInit i) =
        rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) := by
    intro i
    exact rcd_relative_expected_energy_eq_scalarMoment hn hmu (n * K)
      (simplexInit i) (simplexInit_normSq hn i)
      (simplexInit_vecSum (by omega) i)
  calc
    finiteUniformAverage (fun i : Fin n =>
        rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
          equiEnergy mu (simplexInit i)) =
      finiteUniformAverage (fun _i : Fin n =>
        rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K)) := by
          congr 1
          funext i
          exact hpoint i
    _ = rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) :=
      finiteUniformAverage_const _

/-- The already-defined simplex RPCD average is exactly the finite average
of the actual relative expected energies, with the common energy denominator. -/
theorem simplexAverageExpectedRatio_eq_actual
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ) :
    simplexAverageExpectedRatio mu K n =
      finiteUniformAverage (fun i : Fin n =>
        equiPermutationExpectedEnergy mu K (simplexInit i) /
          equiEnergy mu (simplexInit i)) := by
  unfold simplexAverageExpectedRatio
  congr 1
  funext i
  rw [simplexInit_energy hn mu i]

/-- Uniform finite averaging commutes with subtraction. -/
theorem finiteUniformAverage_sub_local
    {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    finiteUniformAverage (fun i => f i - g i) =
      finiteUniformAverage f - finiteUniformAverage g := by
  unfold finiteUniformAverage
  rw [Finset.sum_sub_distrib]
  ring

/-- Exact finite identity for the average (RCD ratio minus RPCD ratio) on
the common simplex family. -/
theorem simplexAverageRcdSubRpcd_exact
    {n : ℕ} (hn : 2 ≤ n) {mu : ℝ} (hmu : mu ≠ 0) (K : ℕ) :
    finiteUniformAverage (fun i : Fin n =>
      rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
          equiEnergy mu (simplexInit i) -
        equiPermutationExpectedEnergy mu K (simplexInit i) /
          equiEnergy mu (simplexInit i)) =
      rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) -
        simplexAverageExpectedRatio mu K n := by
  rw [finiteUniformAverage_sub_local,
    simplexAverageRcdExpectedRatio_exact hn hmu,
    simplexAverageExpectedRatio_eq_actual hn]

/-- The strict gap between the fixed-horizon limiting factors. -/
theorem rpcd_rho_pow_lt_rcd_limit
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    (rho mu) ^ K < Real.exp (-2 * mu * K / (1 + mu)) := by
  have hrho0 : 0 ≤ rho mu := (rho_pos hmu hmu1).le
  have hK0 : K ≠ 0 := by omega
  have hpow : (rho mu) ^ K < (chi mu) ^ K :=
    pow_lt_pow_left₀ (rho_lt_chi hmu hmu1) hrho0 hK0
  have hchi : (chi mu) ^ K =
      Real.exp (-2 * mu * K / (1 + mu)) := by
    unfold chi
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact hpow.trans_eq hchi

/-- The finite averaged RCD-minus-RPCD ratio is eventually strictly
positive. -/
theorem eventually_simplexAverageRcdSubRpcd_pos
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      0 < rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) -
        simplexAverageExpectedRatio mu K n := by
  have hK0 : K ≠ 0 := by omega
  have hrcd := rcdFunctionValueRatioMoment_nK_tendsto hmu hmu1 hK0
  have hrpcd := simplexAverageExpectedRatio_tendsto hmu hmu1 K
  have hdiff := hrcd.sub hrpcd
  have hgap : 0 <
      Real.exp (-2 * mu * K / (1 + mu)) - (rho mu) ^ K :=
    sub_pos.mpr (rpcd_rho_pow_lt_rcd_limit hmu hmu1 hK)
  exact eventually_pos_of_tendsto_pos hdiff hgap

/-- Strengthened same-family fixed-horizon comparison.  For every sufficiently
large dimension, RPCD has strictly smaller actual relative expected energy
than RCD for every deterministic unit initialization in `1⊥`.  The two
algorithms use the same equicorrelation matrix and the same starting vector;
RPCD runs `K` random-permutation epochs and RCD runs `nK` independent updates. -/
theorem eventually_every_zero_sum_unit_rpcd_strictly_better_than_rcd
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ∀ x : Fin n → ℝ,
        equiNormSq x = 1 → equiVecSum x = 0 →
        equiPermutationExpectedEnergy mu K x / equiEnergy mu x <
          rcdExpectedEnergy (rcdEquiQ mu) (n * K) x /
            equiEnergy mu x := by
  have hgap := eventually_simplexAverageRcdSubRpcd_pos hmu hmu1 hK
  filter_upwards [hgap, eventually_ge_atTop 2] with n hgapn hn
  refine ⟨hn, ?_⟩
  intro x hnorm hsum
  rw [rpcd_relative_expected_energy_eq_simplexAverage
      hn mu K x hnorm hsum,
    rcd_relative_expected_energy_eq_scalarMoment
      hn hmu.ne' (n * K) x hnorm hsum]
  exact sub_pos.mp hgapn

/-- Main same-family strict comparison.  For every sufficiently large
dimension `n ≥ 2`, one deterministic regular-simplex vertex is unit and
zero-sum and has strictly smaller actual RPCD `K`-epoch relative expected
energy than the actual RCD `nK`-update relative expected energy, on the same
equicorrelation quadratic and with the same starting vector. -/
theorem eventually_exists_simplex_rpcd_strictly_better_than_rcd
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ∃ i : Fin n,
        equiNormSq (simplexInit i) = 1 ∧
        equiVecSum (simplexInit i) = 0 ∧
        equiPermutationExpectedEnergy mu K (simplexInit i) /
            equiEnergy mu (simplexInit i) <
          rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
            equiEnergy mu (simplexInit i) := by
  have hgap := eventually_simplexAverageRcdSubRpcd_pos hmu hmu1 hK
  filter_upwards [hgap, eventually_ge_atTop 2] with n hgapn hn
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let d : Fin n → ℝ := fun i =>
    rcdExpectedEnergy (rcdEquiQ mu) (n * K) (simplexInit i) /
        equiEnergy mu (simplexInit i) -
      equiPermutationExpectedEnergy mu K (simplexInit i) /
        equiEnergy mu (simplexInit i)
  have havg : 0 < finiteUniformAverage d := by
    rw [show finiteUniformAverage d =
        rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K) -
          simplexAverageExpectedRatio mu K n by
      exact simplexAverageRcdSubRpcd_exact hn hmu.ne' K]
    exact hgapn
  obtain ⟨i, hi⟩ := exists_pos_of_finiteUniformAverage_pos d havg
  refine ⟨hn, i, simplexInit_normSq hn i,
    simplexInit_vecSum (by omega) i, ?_⟩
  dsimp only [d] at hi
  linarith

#print axioms eventually_exists_simplex_rpcd_strictly_better_than_rcd
#print axioms eventually_every_zero_sum_unit_rpcd_strictly_better_than_rcd

end

end MergedRpcdAudit
