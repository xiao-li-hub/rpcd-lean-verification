import RpcdV5.Upper
import RpcdV5.LowerModel
import RpcdV5.Permutation

/-! The lower witness uses exactly the same random sweep as the general theorem. -/
namespace RpcdV5
open Finset BigOperators
noncomputable section

theorem sparseEuclidean_orderedSweep (r : ℝ) (σ : Equiv.Perm (Fin 3)) (x : Space 3) :
    WithLp.ofLp (orderedSweep (step (sparseEuclideanGradient r)) id σ x) =
      sparseEpoch r σ (WithLp.ofLp x) := by
  simp [orderedSweep, List.ofFn_succ, sparseEuclidean_step, sparseEpoch, sparseEpochOrder]

theorem sparse_rpcdExpected_eq (r : ℝ) (K : ℕ) (x : Space 3) :
    rpcdExpected (sparseEuclideanFunction r) (sparseEuclideanGradient r) K x =
      sparseExpectedEnergy r K (WithLp.ofLp x) := by
  induction K generalizing x with
  | zero => rfl
  | succ K ih =>
    change sweepAverage (step (sparseEuclideanGradient r))
        (rpcdExpected (sparseEuclideanFunction r) (sparseEuclideanGradient r) K)
        Finset.univ x = _
    rw [sweepAverage_univ_permutations]
    simp_rw [ih, sparseEuclidean_orderedSweep]
    simp [sparseExpectedEnergy, Fintype.card_perm, Fintype.card_fin]
    ring

theorem sparse_rpcd_expected_ratio (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (K : ℕ) :
    rpcdExpected (sparseEuclideanFunction r) (sparseEuclideanGradient r) K
        (WithLp.toLp 2 (sparseU r)) /
        sparseEuclideanFunction r (WithLp.toLp 2 (sparseU r)) = sparseBeta r ^ K := by
  simpa [sparse_rpcdExpected_eq, sparseEuclideanFunction]
    using sparseExpectedRatio_exact r hr hr1 K

end
end RpcdV5
