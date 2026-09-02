import Mathlib

/-!
# Upper-bound algebra for the merged RPCD paper

This module kernel-checks the exact epoch identity, the quadratic-form order
steps, the scalar spectral inequalities, and the final implication from the
averaged inverse-Gauss--Seidel and resolvent bounds to one-epoch contraction.
It does not prove the permutation-indexed inverse-Gauss--Seidel induction.
-/

namespace MergedRpcdAudit

open Matrix

noncomputable section

def QuadraticLE {n : Type*} [Fintype n]
    (M N : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (N *ᵥ x)

def energy {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x)

theorem quadraticLE_refl
    {n : Type*} [Fintype n] (M : Matrix n n ℝ) : QuadraticLE M M := by
  intro x
  rfl

theorem quadraticLE_trans
    {n : Type*} [Fintype n] {A B C : Matrix n n ℝ}
    (hAB : QuadraticLE A B) (hBC : QuadraticLE B C) :
    QuadraticLE A C := by
  intro x
  exact le_trans (hAB x) (hBC x)

theorem quadratic_congruence_apply
    {n m : Type*} [Fintype n] [Fintype m]
    (D : Matrix n n ℝ) (A : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((Aᵀ * D * A) *ᵥ x) =
      (A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem quadraticLE_congruence
    {n m : Type*} [Fintype n] [Fintype m]
    {D E : Matrix n n ℝ} (hDE : QuadraticLE D E)
    (A : Matrix n m ℝ) :
    QuadraticLE (Aᵀ * D * A) (Aᵀ * E * A) := by
  intro x
  simpa only [quadratic_congruence_apply] using hDE (A *ᵥ x)

/-- Exact energy identity for one RPCD epoch displacement. -/
theorem epoch_energy_identity
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q L : Matrix n n ℝ) (x d : n → ℝ)
    (hQ : Qᵀ = Q)
    (hL : L + Lᵀ = Q + 1)
    (hd : L *ᵥ d = -(Q *ᵥ x)) :
    energy Q x - energy Q (x + d) = d ⬝ᵥ d := by
  have hQcross : d ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ d) := by
    simpa [hQ] using Matrix.dotProduct_transpose_mulVec Q d x
  have hstep : d ⬝ᵥ (L *ᵥ d) = -(d ⬝ᵥ (Q *ᵥ x)) := by
    rw [hd, dotProduct_neg]
  have hsplit :
      d ⬝ᵥ (L *ᵥ d) + d ⬝ᵥ (L *ᵥ d) =
        d ⬝ᵥ (Q *ᵥ d) + d ⬝ᵥ d := by
    have h := congrArg (fun A : Matrix n n ℝ ↦ d ⬝ᵥ (A *ᵥ d)) hL
    simpa only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      Matrix.dotProduct_transpose_mulVec] using h
  unfold energy
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  linear_combination hsplit - 2 * hstep + hQcross

theorem gamma_ge_half {Lambda : ℝ} (hLambda : 1 ≤ Lambda) :
    (1 / 2 : ℝ) ≤ (1 + Lambda) ^ 2 / (2 * Lambda ^ 2) := by
  have hden : 0 < 2 * Lambda ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

theorem scalar_resolvent_lower {mu lambda : ℝ}
    (hmu : 0 < mu) (hmulambda : mu ≤ lambda) :
    lambda * mu / (1 + mu) ≤ lambda ^ 2 / (1 + lambda) := by
  have hlambda : 0 < lambda := lt_of_lt_of_le hmu hmulambda
  have hmuDen : 0 < 1 + mu := by positivity
  have hlambdaDen : 0 < 1 + lambda := by positivity
  have hf : mu / (1 + mu) ≤ lambda / (1 + lambda) := by
    rw [div_le_div_iff₀ hmuDen hlambdaDen]
    nlinarith
  calc
    lambda * mu / (1 + mu) = lambda * (mu / (1 + mu)) := by ring
    _ ≤ lambda * (lambda / (1 + lambda)) :=
      mul_le_mul_of_nonneg_left hf hlambda.le
    _ = lambda ^ 2 / (1 + lambda) := by ring

theorem gamma_cancellation {Lambda : ℝ} (hLambda : 1 ≤ Lambda) :
    ((1 + Lambda) ^ 2 / (2 * Lambda ^ 2)) *
        (2 * (Lambda / (1 + Lambda)) ^ 2) = 1 := by
  have hLambda0 : Lambda ≠ 0 := by positivity
  have hden : 1 + Lambda ≠ 0 := by positivity
  field_simp [hLambda0, hden]

theorem inverse_two_sub_ge_half {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s < 2) :
    (1 / 2 : ℝ) ≤ 1 / (2 - s) := by
  have hden : 0 < 2 - s := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  linarith

theorem inv_le_two_of_half_le {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c) :
    c⁻¹ ≤ 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  rw [inv_eq_one_div, div_le_iff₀ hc0]
  nlinarith

theorem scaled_congruence_le_one
    {n : Type*} [Fintype n] [DecidableEq n]
    (D A : Matrix n n ℝ) (gamma alpha : ℝ)
    (hgamma : 0 ≤ gamma)
    (hD : QuadraticLE D ((2 : ℝ) • (1 : Matrix n n ℝ)))
    (hA : ∀ x : n → ℝ,
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ alpha ^ 2 * (x ⬝ᵥ x))
    (hscale : 2 * gamma * alpha ^ 2 ≤ 1) :
    QuadraticLE (gamma • (Aᵀ * D * A)) 1 := by
  intro x
  have hD' := hD (A *ᵥ x)
  have hD'' :
      (A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ x)) ≤
        2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] using hD'
  have hx0 : 0 ≤ x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  have h1 := mul_le_mul_of_nonneg_left hD'' hgamma
  have h2 := mul_le_mul_of_nonneg_left (hA x) (by positivity : 0 ≤ 2 * gamma)
  have h3 := mul_le_mul_of_nonneg_right hscale hx0
  simp only [QuadraticLE, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, quadratic_congruence_apply] at *
  calc
    gamma * ((A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ x)))
        ≤ gamma * (2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) := h1
    _ = (2 * gamma) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by ring
    _ ≤ (2 * gamma) * (alpha ^ 2 * (x ⬝ᵥ x)) := h2
    _ = (2 * gamma * alpha ^ 2) * (x ⬝ᵥ x) := by ring
    _ ≤ 1 * (x ⬝ᵥ x) := h3
    _ = x ⬝ᵥ x := one_mul _

/-- Kernel-checked final algebraic implication of the two matrix lower bounds.
`nextEnergy` represents the finite permutation average after one epoch. -/
theorem one_epoch_contraction_from_matrix_bounds
    {n : Type*} [Fintype n]
    (Q B C : Matrix n n ℝ) (x : n → ℝ)
    (nextEnergy gamma c : ℝ)
    (hQ : Qᵀ = Q) (hgamma : 0 ≤ gamma) (hc : 0 ≤ c)
    (hEnergy : nextEnergy = energy Q x -
      x ⬝ᵥ ((Q * B * Q) *ᵥ x))
    (hB : QuadraticLE (gamma • C) B)
    (hResolvent : QuadraticLE (c • Q) (Q * C * Q)) :
    nextEnergy ≤ (1 - gamma * c) * energy Q x := by
  have hCong := quadraticLE_congruence hB Q
  have hLoss1 :
      gamma * (x ⬝ᵥ ((Q * C * Q) *ᵥ x)) ≤
        x ⬝ᵥ ((Q * B * Q) *ᵥ x) := by
    have h := hCong x
    simpa [hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.mul_assoc] using h
  have hLoss2 :
      gamma * c * energy Q x ≤
        gamma * (x ⬝ᵥ ((Q * C * Q) *ᵥ x)) := by
    have h := hResolvent x
    have hg := mul_le_mul_of_nonneg_left h hgamma
    simpa [energy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_assoc] using hg
  rw [hEnergy]
  linarith

theorem geometric_iteration
    (V : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ k, V (k + 1) ≤ q * V k) :
    ∀ K, V K ≤ q ^ K * V 0 := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
      calc
        V (K + 1) ≤ q * V K := hstep K
        _ ≤ q * (q ^ K * V 0) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (K + 1) * V 0 := by rw [pow_succ]; ring

end

end MergedRpcdAudit
