import Mathlib
import MergedRpcdAudit.CovarianceAlgebra

/-!
# Algebra used by the Euclidean impossibility result

The equicorrelation closed forms and their eventual coefficient bounds are
not formalized here.  This module verifies the all-epoch scalar induction and
the bounded-second-moment to first-moment conversion used after those bounds.
-/

namespace MergedRpcdAudit

open BigOperators Filter

noncomputable section

/-- If `0 <= Z <= M`, then `Z^2 <= M Z`, summed over any finite sample
space.  This is the finite-expectation form of the manuscript's
`E Z >= E Z^2 / M` step. -/
theorem bounded_second_moment_to_first
    {ι : Type*} [Fintype ι]
    (Z : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (hZ0 : ∀ i, 0 ≤ Z i) (hZM : ∀ i, Z i ≤ M) :
    (∑ i, (Z i) ^ 2) / M ≤ ∑ i, Z i := by
  have hpoint : ∀ i, (Z i) ^ 2 ≤ M * Z i := by
    intro i
    nlinarith [hZ0 i, hZM i]
  have hsum : ∑ i, (Z i) ^ 2 ≤ ∑ i, M * Z i :=
    Finset.sum_le_sum fun i _ ↦ hpoint i
  calc
    (∑ i, (Z i) ^ 2) / M ≤ (∑ i, M * Z i) / M :=
      div_le_div_of_nonneg_right hsum hM.le
    _ = ∑ i, Z i := by
      rw [← Finset.mul_sum]
      field_simp [ne_of_gt hM]

/-- Normalized finite-average version of
`E Z >= E Z^2 / M`. -/
theorem bounded_second_average_to_first
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (hZ0 : ∀ i, 0 ≤ Z i) (hZM : ∀ i, Z i ≤ M) :
    ((∑ i, (Z i) ^ 2) / (Fintype.card ι : ℝ)) / M ≤
      (∑ i, Z i) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by positivity
  have h := bounded_second_moment_to_first Z M hM hZ0 hZM
  calc
    ((∑ i, (Z i) ^ 2) / (Fintype.card ι : ℝ)) / M =
        ((∑ i, (Z i) ^ 2) / M) / (Fintype.card ι : ℝ) := by ring
    _ ≤ (∑ i, Z i) / (Fintype.card ι : ℝ) :=
      div_le_div_of_nonneg_right h hcard.le

/-- Abstract final conversion from the covariance lower bound and the
trajectory upper bound to the claimed first-moment lower bound. -/
theorem euclidean_first_moment_from_bounds
    {second first M lower : ℝ}
    (hM : 0 < M) (hsecond : lower ≤ second)
    (hconvert : second / M ≤ first) :
    lower / M ≤ first := by
  exact le_trans (div_le_div_of_nonneg_right hsecond hM.le) hconvert

/-- A fixed positive exponential factor times `sqrt(n)` is unbounded in
dimension.  This is the scalar core of the "no dimension-free finite-time
bound" quantifier argument. -/
theorem sqrt_dimension_unbounded
    {a target : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, target < a * Real.sqrt (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ ↦ a * Real.sqrt (n : ℝ)) atTop atTop := by
    exact Filter.Tendsto.const_mul_atTop ha
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (tendsto_atTop.1 ht (target + 1)).exists
  exact ⟨n, by linarith⟩

/-- Once an analytic family lower bound `a_K sqrt(n) <= F(n,K)` is supplied
with `a_K > 0`, no fixed dimension-free epoch `K` can ensure target error. -/
theorem no_fixed_epoch_from_sqrt_lower
    (F : ℕ → ℕ → ℝ) {K : ℕ} {aK target : ℝ}
    (haK : 0 < aK)
    (hF : ∀ n : ℕ, aK * Real.sqrt (n : ℝ) ≤ F n K) :
    ∃ n, target < F n K := by
  obtain ⟨n, hn⟩ := sqrt_dimension_unbounded haK (target := target)
  exact ⟨n, lt_of_lt_of_le hn (hF n)⟩

end

end MergedRpcdAudit
