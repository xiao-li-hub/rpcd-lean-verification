import MergedRpcdAudit.RcdAlgebra

namespace MergedRpcdAudit

open Matrix BigOperators

theorem test_normSq_eq_dotProduct {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    normSq z = z ⬝ᵥ z := by
  simp [normSq, dotProduct, pow_two]

theorem test_expansion {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (c : ℝ) :
    normSq (d + c • (A *ᵥ d)) =
      normSq d + c * (d ⬝ᵥ ((A + A.transpose) *ᵥ d)) +
        c ^ 2 * normSq (A *ᵥ d) := by
  classical
  simp only [test_normSq_eq_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Matrix.add_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  ring

theorem test_nonneg {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    0 ≤ normSq z := by
  unfold normSq
  positivity

theorem test_monotone {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (hsym : 0 ≤ d ⬝ᵥ ((A + A.transpose) *ᵥ d)) :
    normSq d ≤ normSq (d + c • (A *ᵥ d)) := by
  rw [test_expansion]
  have hcross := mul_nonneg hc hsym
  have hlast := mul_nonneg (sq_nonneg c) (test_nonneg (A *ᵥ d))
  linarith

end MergedRpcdAudit
