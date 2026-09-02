import MergedRpcdAudit.RpcdUpperEndToEnd
import MergedRpcdAudit.RateConstants

/-!
# Manuscript-facing RPCD worst-case upper corollary

This module converts the sharp finite-permutation bound into the universal
dimension-free factor `barRho mu` and records the exact logarithmic stopping
threshold for a prescribed relative error.
-/

namespace MergedRpcdAudit

open Matrix
open scoped MatrixOrder

noncomputable section

attribute [-instance] Matrix.instPreOrder
local instance rpcdMinimaxMatrixPartialOrder {n : Type*} :
    PartialOrder (Matrix n n ℝ) := Matrix.instPartialOrder

/-- The sharp fixed-`L` factor is no larger than the universal normalized
class factor `barRho mu`. -/
theorem rpcd_sharp_factor_le_barRho {L mu : ℝ}
    (hL : 1 ≤ L) (hmu : 0 < mu) :
    1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)) ≤
      barRho mu := by
  have hgamma :
      (1 / 2 : ℝ) ≤ (1 + L) ^ 2 / (2 * L ^ 2) :=
    gamma_ge_half hL
  have hratio0 : 0 ≤ mu / (1 + mu) := by positivity
  calc
    1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)) ≤
        1 - (1 / 2 : ℝ) * (mu / (1 + mu)) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hgamma hratio0) 1
    _ = barRho mu := by
      unfold barRho
      have hden : 1 + mu ≠ 0 := by positivity
      field_simp [hden]

/-- Dimension-free manuscript corollary for the actual nested uniform RPCD
expectation.  No abstract stochastic or matrix inequality remains in the
statement. -/
theorem rpcdKEpochExpectedEnergy_barRho {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L mu : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L)
    (hQL : Q ≤ L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hmu : 0 < mu)
    (hmuQ : mu • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≤ Q) :
    ∀ K x,
      rpcdKEpochExpectedEnergy Q K x ≤
        (barRho mu) ^ K * energy Q x := by
  intro K x
  let sharpFactor : ℝ :=
    1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu))
  have hsharp := rpcdKEpochExpectedEnergy_sharp Q L mu hQ hdiag hL
    hQL hmu hmuQ K x
  have hmu1 : mu ≤ 1 :=
    spectral_lower_le_unit_diag_succ Q mu hdiag hmuQ
  have hsharp0 : 0 ≤ sharpFactor := by
    dsimp [sharpFactor]
    exact rpcd_contraction_factor_nonnegative hL hmu hmu1
  have hfactor : sharpFactor ≤ barRho mu := by
    dsimp [sharpFactor]
    exact rpcd_sharp_factor_le_barRho hL hmu
  have hpow : sharpFactor ^ K ≤ (barRho mu) ^ K :=
    pow_le_pow_left₀ hsharp0 hfactor K
  have henergy0 : 0 ≤ energy Q x :=
    hQ.posSemidef.dotProduct_mulVec_nonneg x
  exact hsharp.trans (mul_le_mul_of_nonneg_right hpow henergy0)

/-- Exact scalar logarithmic stopping implication for the universal RPCD
factor. -/
theorem barRho_pow_le_epsilon_of_log_threshold
    {mu epsilon : ℝ} {K : ℕ}
    (hmu : 0 < mu) (hepsilon : 0 < epsilon)
    (hK : Real.log (1 / epsilon) / (-Real.log (barRho mu)) ≤ (K : ℝ)) :
    (barRho mu) ^ K ≤ epsilon := by
  have hrho0 : 0 < barRho mu := barRho_pos hmu
  have hrho1 : barRho mu < 1 := barRho_lt_one hmu
  have hlogneg : Real.log (barRho mu) < 0 :=
    Real.log_neg hrho0 hrho1
  have hden : 0 < -Real.log (barRho mu) := by linarith
  have hmul :
      Real.log (1 / epsilon) ≤
        (K : ℝ) * (-Real.log (barRho mu)) :=
    (div_le_iff₀ hden).mp hK
  have hlogrecip : Real.log (1 / epsilon) = -Real.log epsilon := by
    rw [one_div, Real.log_inv]
  apply (Real.pow_le_iff_le_log hrho0 hepsilon).2
  rw [hlogrecip] at hmul
  linarith

/-- Expected energy is at most an `epsilon` fraction of its initial value
once the exact logarithmic threshold is met. -/
theorem rpcdKEpochExpectedEnergy_barRho_le_epsilon {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L mu epsilon : ℝ)
    (K : ℕ) (x : Fin (n + 1) → ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L)
    (hQL : Q ≤ L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hmu : 0 < mu)
    (hmuQ : mu • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≤ Q)
    (hepsilon : 0 < epsilon)
    (hK : Real.log (1 / epsilon) / (-Real.log (barRho mu)) ≤ (K : ℝ)) :
    rpcdKEpochExpectedEnergy Q K x ≤ epsilon * energy Q x := by
  have hgeo := rpcdKEpochExpectedEnergy_barRho Q L mu hQ hdiag hL
    hQL hmu hmuQ K x
  have hpow := barRho_pow_le_epsilon_of_log_threshold hmu hepsilon hK
  have henergy0 : 0 ≤ energy Q x :=
    hQ.posSemidef.dotProduct_mulVec_nonneg x
  exact hgeo.trans (mul_le_mul_of_nonneg_right hpow henergy0)

end

end MergedRpcdAudit
