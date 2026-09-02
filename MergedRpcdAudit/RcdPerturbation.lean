import Mathlib
import MergedRpcdAudit.RateConstants

/-!
# Exact two-by-two RCD perturbation data

This checks the inputs to the standard simple-eigenvalue perturbation
argument, not the perturbation theorem or the `nK` spectral limit.
-/

namespace MergedRpcdAudit

open Matrix

noncomputable section

def rcdMomentMatrix (mu eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - mu * (2 - mu) * eps, (1 - mu) ^ 2 * (1 - 2 * eps);
     mu ^ 2 * eps, mu ^ 2 * (1 - 2 * eps)]

def rcdMInf (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (1 - mu) ^ 2;
     0, mu ^ 2]

def rcdPerturbation (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-mu * (2 - mu), -2 * (1 - mu) ^ 2;
     mu ^ 2, -2 * mu ^ 2]

def slowRight : Fin 2 → ℝ := ![1, 0]
def slowLeft (mu : ℝ) : Fin 2 → ℝ := ![1, rho mu]

theorem rcd_moment_exact_decomposition (mu eps : ℝ) :
    rcdMomentMatrix mu eps =
      rcdMInf mu + eps • rcdPerturbation mu := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rcdMomentMatrix, rcdMInf, rcdPerturbation] <;> ring

theorem slowRight_normalized (mu : ℝ) :
    slowLeft mu ⬝ᵥ slowRight = 1 := by
  norm_num [slowLeft, slowRight, dotProduct, Fin.sum_univ_succ]

theorem slowRight_is_eigenvector (mu : ℝ) :
    rcdMInf mu *ᵥ slowRight = slowRight := by
  funext i
  fin_cases i <;>
    norm_num [rcdMInf, slowRight, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem slowLeft_is_eigenvector
    {mu : ℝ} (hmu : 0 < mu) :
    (rcdMInf mu)ᵀ *ᵥ slowLeft mu = slowLeft mu := by
  funext i
  fin_cases i
  · norm_num [rcdMInf, slowLeft, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [rcdMInf, slowLeft, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, rho]
    have hden : 1 + mu ≠ 0 := by positivity
    field_simp [hden]
    ring

theorem limiting_eigenvalues_distinct
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) : mu ^ 2 ≠ 1 := by
  nlinarith [sq_nonneg (1 - mu)]

theorem slow_eigenvalue_first_order_coefficient
    {mu : ℝ} (hmu : 0 < mu) :
    slowLeft mu ⬝ᵥ (rcdPerturbation mu *ᵥ slowRight) =
      -2 * mu / (1 + mu) := by
  simp [slowLeft, slowRight, rcdPerturbation, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, rho]
  have hden : 1 + mu ≠ 0 := by positivity
  field_simp [hden]
  ring

end

end MergedRpcdAudit
