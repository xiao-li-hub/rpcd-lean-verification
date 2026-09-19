import RpcdV5.QuadraticSweep
import RpcdV5.Permutation

/-! # Averaged inverse Gauss--Seidel inequality, manuscript v5

The lower bound is derived from the analytic Moreau theorem, not assumed.
The epoch matrix below represents the actual coordinate updates.
-/

namespace RpcdV5

open Matrix MergedRpcdAudit
open scoped BigOperators

noncomputable section

theorem averagedInverseGram_lower_regularized {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ) :
    QuadraticLE ((1 / 2 : ℝ) •
      (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) (averagedInverseGram Q) := by
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  intro y
  let v := Q⁻¹ *ᵥ y
  let x : Space n := WithLp.toLp 2 v
  have hx : Q *ᵥ WithLp.ofLp x = y := by
    dsimp [x, v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit), Matrix.one_mulVec]
  have hd := quadratic_sweep_resolvent_decrease Q μ τ hQ hdiag hμQ ht ha x
  rw [quadratic_sweepAverage_eq_old Q x hdiag,
    quadraticFunction_energy, rpcdExpectedEnergy_exact Q _ hs hdiag] at hd
  have hc := quadratic_congruence_apply (averagedInverseGram Q) Q (WithLp.ofLp x)
  rw [hs, hx] at hc
  rw [hc, hx] at hd
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

def quadraticEpochMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex σ σ (1 - (orderedLower Q σ)⁻¹ * positionMatrix Q σ)

theorem quadraticEpochMatrix_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    quadraticEpochMatrix Q σ *ᵥ x = rpcdEpoch Q σ x := by
  unfold quadraticEpochMatrix
  change (1 - (orderedLower Q σ)⁻¹ * positionMatrix Q σ).submatrix σ.symm σ.symm *ᵥ x = _
  rw [Matrix.submatrix_mulVec_equiv]
  simp_rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [rpcdEpoch, sweepPosition, sweepDisplacement, positionVector,
    Matrix.mulVec_mulVec, sub_eq_add_neg, Function.comp_def]
  rfl

def averagedEpochEnergyMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), (quadraticEpochMatrix Q σ)ᵀ * Q * quadraticEpochMatrix Q σ

theorem averagedEpochEnergyMatrix_form {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (averagedEpochEnergyMatrix Q *ᵥ x) = rpcdExpectedEnergy Q x := by
  unfold averagedEpochEnergyMatrix
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
    dotProduct_sum, smul_eq_mul]
  simp_rw [quadratic_congruence_apply, quadraticEpochMatrix_mulVec]
  exact (rpcdExpectedEnergy_eq_epoch_average Q x).symm

theorem averagedEpochEnergyMatrix_upper_regularized {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ) :
    QuadraticLE (averagedEpochEnergyMatrix Q)
      (Q - (1 / 2 : ℝ) •
        (Q * (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Q)) := by
  intro x
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  have h := averagedInverseGram_lower_regularized Q μ τ hQ hdiag hμQ ht ha (Q *ᵥ x)
  rw [averagedEpochEnergyMatrix_form, rpcdExpectedEnergy_exact Q x hs hdiag]
  have h0 := quadratic_congruence_apply (averagedInverseGram Q) Q x
  have h1 := quadratic_congruence_apply
    (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ Q x
  rw [hs] at h0 h1
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, energy] at *
  rw [h0, h1]
  linarith

theorem averagedInverseGram_symmetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (averagedInverseGram Q)ᵀ = averagedInverseGram Q := by
  simp [averagedInverseGram, inverseGram, Matrix.transpose_smul,
    Matrix.transpose_sum, Matrix.transpose_mul]

theorem averagedEpochEnergyMatrix_symmetric {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (averagedEpochEnergyMatrix Q)ᵀ = averagedEpochEnergyMatrix Q := by
  simp [averagedEpochEnergyMatrix, Matrix.transpose_smul,
    Matrix.transpose_sum, Matrix.transpose_mul, Matrix.mul_assoc, hQ]

/-- Literal positive-semidefinite matrix difference for the new inverse
Gauss--Seidel inequality, equivalent to its quadratic-form presentation. -/
theorem averagedInverseGram_psd_regularized {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ) :
    (averagedInverseGram Q - (1 / 2 : ℝ) •
      (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
      averagedInverseGram_symmetric, hs]
  · intro x
    have h := averagedInverseGram_lower_regularized Q μ τ hQ hdiag hμQ ht ha x
    simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr h

theorem averagedEpochEnergyMatrix_psd_regularized {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ) :
    (Q - (1 / 2 : ℝ) •
      (Q * (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Q) -
      averagedEpochEnergyMatrix Q).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_mul, Matrix.mul_assoc, averagedEpochEnergyMatrix_symmetric Q hs, hs]
  · intro x
    have h := averagedEpochEnergyMatrix_upper_regularized Q μ τ hQ hdiag hμQ ht ha x
    simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr h

end
end RpcdV5
