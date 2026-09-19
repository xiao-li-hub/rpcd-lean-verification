import RpcdV5.Quadratic
import RpcdV5.Moments

/-! Both moments in the quadratic corollary, for the actual random iterates. -/
namespace RpcdV5
open MergedRpcdAudit Matrix
noncomputable section

def quadraticNorm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Space n) : ℝ :=
  Real.sqrt (energy Q (WithLp.ofLp x))

theorem quadraticNorm_square {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x : Space n) : (quadraticNorm Q x)^2 = 2 * quadraticFunction Q x := by
  unfold quadraticNorm
  have hp : 0 ≤ energy Q (WithLp.ofLp x) := by
    simpa [energy] using hQ.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  rw [Real.sq_sqrt hp, quadraticFunction_energy]
  ring

theorem quadratic_expected_norm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q) (hμ : 0 < μ)
    (K : ℕ) (x : Space n) :
    epochAverage (step (quadraticGradient Q)) Finset.univ (quadraticNorm Q) K x ≤
      Real.sqrt (rpcdFactor μ ^ K) * quadraticNorm Q x := by
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  exact rpcd_expected_first_moment (quadratic_model Q μ hs hdiag hμQ) hμ
    (quadraticFunction_zero Q) (quadraticNorm Q) (fun _ ↦ Real.sqrt_nonneg _)
    (quadraticNorm_square Q hQ) K x

theorem quadratic_expected_squared_norm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q) (hμ : 0 < μ)
    (K : ℕ) (x : Space n) :
    epochAverage (step (quadraticGradient Q)) Finset.univ
        (fun y ↦ (quadraticNorm Q y)^2) K x ≤ rpcdFactor μ ^ K * (quadraticNorm Q x)^2 := by
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  simp_rw [quadraticNorm_square Q hQ]
  rw [epochAverage_smul]
  have hh := rpcd_expected_upper (quadratic_model Q μ hs hdiag hμQ) hμ
    (quadraticFunction_zero Q) K x
  change 2 * rpcdExpected (quadraticFunction Q) (quadraticGradient Q) K x ≤ _
  linarith

end
end RpcdV5
