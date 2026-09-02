import Mathlib
import MergedRpcdAudit.UpperBoundAlgebra
import MergedRpcdAudit.InverseGS
import MergedRpcdAudit.MatrixOrderBridges

/-!
# RPCD upper-bound chain: concrete bridges

This module connects the concrete permutation-indexed inverse
Gauss--Seidel construction to the algebraic upper-bound certificate.  It
formalizes the ordered sweep equation, its exact energy loss, the normalized
law of total expectation, and the order-preserving averaging interfaces used
by the leave-one-coordinate induction.
-/

namespace MergedRpcdAudit

open Matrix BigOperators
open scoped MatrixOrder

noncomputable section

attribute [-instance] Matrix.instPreOrder
local instance rpcdUpperMatrixPartialOrder {n : Type*} :
    PartialOrder (Matrix n n ℝ) := Matrix.instPartialOrder

/-- `Q` written in the positions of the coordinate order `sigma`. -/
def positionMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex sigma.symm sigma.symm Q

/-- A vector written in the positions of the coordinate order `sigma`. -/
def positionVector {n : ℕ} (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x (sigma i)

/-- The displacement produced by forward substitution in the ordered lower
factor. -/
def sweepDisplacement {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  -((orderedLower Q sigma)⁻¹ *ᵥ
    (positionMatrix Q sigma *ᵥ positionVector sigma x))

/-- The end-of-epoch vector, still expressed in order positions. -/
def sweepPosition {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  positionVector sigma x + sweepDisplacement Q sigma x

/-- The strictly-lower part of the ordered triangular factor. -/
def orderedStrictLower {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  orderedLower Q sigma - 1

theorem orderedStrictLower_above_or_diag_zero {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) {i j : Fin n} (hij : i ≤ j) :
    orderedStrictLower Q sigma i j = 0 := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · simp [orderedStrictLower, orderedLower_diag Q sigma hdiag]
  · simp [orderedStrictLower, orderedLower, not_le_of_gt hij, ne_of_lt hij]

/-- The forward-substitution displacement solves the concrete triangular
sweep equation `L_sigma d = -Q_sigma x`. -/
theorem sweepDisplacement_equation {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1) :
    orderedLower Q sigma *ᵥ sweepDisplacement Q sigma x =
      -(positionMatrix Q sigma *ᵥ positionVector sigma x) := by
  have hdet : IsUnit (orderedLower Q sigma).det := by
    rw [orderedLower_det Q sigma hdiag]
    exact isUnit_one
  unfold sweepDisplacement
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (orderedLower Q sigma) hdet,
    Matrix.one_mulVec]

/-- Equivalent sequential recurrence: the displacement at each coordinate is
the negative residual after applying only the strictly-lower, hence already
visited, part of the sweep. -/
theorem sweepDisplacement_sequential {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1) :
    sweepDisplacement Q sigma x =
      -(positionMatrix Q sigma *ᵥ positionVector sigma x) -
        orderedStrictLower Q sigma *ᵥ sweepDisplacement Q sigma x := by
  have heq := sweepDisplacement_equation Q sigma x hdiag
  funext i
  have hsplit : orderedLower Q sigma =
      1 + orderedStrictLower Q sigma := by
    simp [orderedStrictLower]
  rw [hsplit, Matrix.add_mulVec, Matrix.one_mulVec] at heq
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
  linarith

theorem positionMatrix_symmetric {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hQ : Qᵀ = Q) : (positionMatrix Q sigma)ᵀ = positionMatrix Q sigma := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
    M (sigma j) (sigma i)) hQ
  simpa [positionMatrix, Matrix.reindex_apply] using h.symm

/-- Exact energy loss of the concrete permutation-indexed sweep. -/
theorem sweepPosition_energy_identity {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    energy (positionMatrix Q sigma) (positionVector sigma x) -
        energy (positionMatrix Q sigma) (sweepPosition Q sigma x) =
      sweepDisplacement Q sigma x ⬝ᵥ sweepDisplacement Q sigma x := by
  apply epoch_energy_identity
      (positionMatrix Q sigma) (orderedLower Q sigma)
      (positionVector sigma x) (sweepDisplacement Q sigma x)
  · exact positionMatrix_symmetric Q sigma hQ
  · simpa [positionMatrix] using
      orderedLower_add_transpose Q sigma hQ hdiag
  · exact sweepDisplacement_equation Q sigma x hdiag

/-- A conditional inverse-Gram average returned to the original coordinate
labels. -/
def conditionedAverageOriginal {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
    (conditionedAverage Q p)

theorem conditionedAverageOriginal_expand {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) :
    conditionedAverageOriginal Q p =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
        ∑ e : Equiv.Perm (Fin n),
          Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
            (conditionedInverseGram Q p e) := by
  ext i j
  simp [conditionedAverageOriginal, conditionedAverage,
    Matrix.reindex_apply, Matrix.sum_apply]

/-- Normalized law of total expectation: the global uniform permutation
average is the uniform average of the first-coordinate conditional averages. -/
theorem averagedInverseGram_eq_average_conditioned {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    averagedInverseGram Q =
      ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
        ∑ p : Fin (n + 1), conditionedAverageOriginal Q p := by
  have hcardNat :
      Fintype.card (Equiv.Perm (Fin (n + 1))) =
        Fintype.card (Fin (n + 1)) *
          Fintype.card (Equiv.Perm (Fin n)) := by
    simp [Fintype.card_perm, Nat.factorial_succ]
  have hcard :
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) =
        (Fintype.card (Fin (n + 1)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hcardNat
  unfold averagedInverseGram
  rw [inverseGram_sum_by_first]
  simp_rw [conditionedAverageOriginal_expand]
  rw [← Finset.smul_sum, smul_smul, hcard]
  congr 1
  field_simp

/-- Uniform averaging preserves a pointwise quadratic-form lower bound. -/
theorem quadraticLE_uniform_average {ι m : Type*}
    [Fintype ι] [Nonempty ι] [Fintype m]
    (A B : ι → Matrix m m ℝ)
    (hAB : ∀ i, QuadraticLE (A i) (B i)) :
    QuadraticLE
      (((Fintype.card ι : ℝ)⁻¹) • ∑ i, A i)
      (((Fintype.card ι : ℝ)⁻¹) • ∑ i, B i) := by
  apply quadraticLE_smul (by positivity)
  exact quadraticLE_finset_sum Finset.univ A B fun i _ ↦ hAB i

/-- Reindexing both coordinates by an equivalence preserves a quadratic
form exactly. -/
theorem quadraticForm_reindex {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (e : m ≃ n) (x : n → ℝ) :
    x ⬝ᵥ (Matrix.reindex e e A *ᵥ x) =
      (x ∘ e) ⬝ᵥ (A *ᵥ (x ∘ e)) := by
  have hmul : Matrix.reindex e e A *ᵥ x =
      (A *ᵥ (x ∘ e)) ∘ e.symm := by
    change A.submatrix e.symm e.symm *ᵥ x = _
    simpa only [Equiv.symm_symm] using
      Matrix.submatrix_mulVec_equiv A x e.symm e.symm
  rw [hmul]
  exact dotProduct_comp_equiv_symm x (A *ᵥ (x ∘ e)) e

/-- Simultaneous coordinate relabeling preserves quadratic-form order. -/
theorem quadraticLE_reindex {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m m ℝ} (e : m ≃ n) (hAB : QuadraticLE A B) :
    QuadraticLE (Matrix.reindex e e A) (Matrix.reindex e e B) := by
  intro x
  simpa only [quadraticForm_reindex] using hAB (x ∘ e)

/-- The candidate lower matrix obtained from the induction hypothesis after
conditioning on first coordinate `p`, returned to original labels. -/
def conditionedInductionCandidate {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (Ctail : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
    (firstProjector +
      extensionMatrix (fun i ↦ Q (tailCoordinate p i) p) *
        (gamma • Ctail) *
      (extensionMatrix (fun i ↦ Q (tailCoordinate p i) p))ᵀ)

theorem conditionedAverageOriginal_lower_of_tail {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (Ctail : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (hdiag : ∀ i, Q i i = 1)
    (hTail : QuadraticLE (gamma • Ctail)
      (averagedInverseGram (deletePrincipal Q p))) :
    QuadraticLE (conditionedInductionCandidate Q p Ctail gamma)
      (conditionedAverageOriginal Q p) := by
  exact quadraticLE_reindex (firstDeletedEquiv p)
    (conditionedAverage_lower_of_tail Q p Ctail gamma hdiag hTail)

/-- Global averaging bridge: any family of lower bounds for the conditional
averages yields the corresponding lower bound for `averagedInverseGram`. -/
theorem averagedInverseGram_lower_of_conditioned {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ p, QuadraticLE (A p) (conditionedAverageOriginal Q p)) :
    QuadraticLE
      (((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) • ∑ p, A p)
      (averagedInverseGram Q) := by
  rw [averagedInverseGram_eq_average_conditioned Q]
  exact quadraticLE_uniform_average A (conditionedAverageOriginal Q) hA

/-- Complete finite-permutation induction bridge.  Once every deleted
principal problem has the stated lower bound, the global inverse-Gram average
dominates the uniform average of the corresponding conditioned candidates. -/
theorem averagedInverseGram_lower_from_deleted {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Ctail : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (hdiag : ∀ i, Q i i = 1)
    (hTail : ∀ p, QuadraticLE (gamma • Ctail p)
      (averagedInverseGram (deletePrincipal Q p))) :
    QuadraticLE
      (((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
        ∑ p, conditionedInductionCandidate Q p (Ctail p) gamma)
      (averagedInverseGram Q) := by
  exact averagedInverseGram_lower_of_conditioned Q _ fun p ↦
    conditionedAverageOriginal_lower_of_tail Q p (Ctail p) gamma hdiag (hTail p)

/-! ## Leave-one-coordinate block algebra -/

/-- The block matrix `e₁e₁ᵀ + G C Gᵀ` occurring after applying the induction
hypothesis. -/
def leaveOneKernel {n : ℕ} (q : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  firstProjector + extensionMatrix q * C * (extensionMatrix q)ᵀ

theorem leaveOneKernel_blocks {n : ℕ} (q : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    leaveOneKernel q C =
      Matrix.fromBlocks
        (1 + (columnMatrix q)ᵀ * C * columnMatrix q)
        (-((columnMatrix q)ᵀ * C))
        (-(C * columnMatrix q)) C := by
  unfold leaveOneKernel firstProjector extensionMatrix
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  simp only [Matrix.one_mul, zero_add]
  congr 1 <;> simp [Matrix.mul_assoc]

/-- Explicit block form of a global resolvent whose deleted-principal
resolvent is `C`.  The Schur scalar is supplied separately as `c`. -/
def leaveOneResolventBlock {n : ℕ} (q : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  let a := columnMatrix q
  Matrix.fromBlocks
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (-(c • (aᵀ * C)))
    (-(c • (C * a)))
    (C + c • ((C * a) * (aᵀ * C)))

/-- The column `C_global e₁ - e₁` in the same block coordinates. -/
def leaveOneDifferenceColumn {n : ℕ} (q : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1) ℝ :=
  Matrix.fromRows
    ((c - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (-(c • (C * columnMatrix q)))

/-- Exact leave-one-coordinate identity, reduced to the scalar Schur relation
`c⁻¹ = 2 - qᵀCq`.  This is the algebraic core of equation (Ki-identity) in
the paper and does not use an unproved matrix-order assertion. -/
theorem leaveOneKernel_identity {n : ℕ} (q : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hC : Cᵀ = C) (hc : c ≠ 0)
    (hschur : c⁻¹ = 2 - ((columnMatrix q)ᵀ * C * columnMatrix q) 0 0) :
    leaveOneKernel q C =
      leaveOneResolventBlock q C c + firstProjector -
        c⁻¹ • (leaveOneDifferenceColumn q C c *
          (leaveOneDifferenceColumn q C c)ᵀ) := by
  have hsymm (i j : Fin n) : C i j = C j i := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hC
    simpa only [Matrix.transpose_apply] using h
  simp [Matrix.mul_apply, columnMatrix] at hschur
  rw [leaveOneKernel_blocks]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    simp [leaveOneResolventBlock, firstProjector,
      leaveOneDifferenceColumn, Matrix.mul_apply, columnMatrix]
    field_simp [hc] at hschur ⊢
    nlinarith
  · fin_cases i
    have hentry : ((columnMatrix q)ᵀ * C) 0 j =
        (C * columnMatrix q) j 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, columnMatrix]
      apply Finset.sum_congr rfl
      intro k _
      rw [hsymm]
      ring
    simp [leaveOneResolventBlock, firstProjector,
      leaveOneDifferenceColumn, Matrix.mul_apply, hentry]
    field_simp [hc]
    ring
  · fin_cases j
    simp [leaveOneResolventBlock, firstProjector,
      leaveOneDifferenceColumn, Matrix.mul_apply]
    field_simp [hc]
    ring
  · have hentry : (∑ x, C j x * columnMatrix q x 0) =
        ∑ x, columnMatrix q x 0 * C x j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hsymm]
      ring
    simp [leaveOneResolventBlock, firstProjector,
      leaveOneDifferenceColumn, Matrix.mul_apply]
    field_simp [hc]
    rw [hentry]
    ring

/-- The explicit Schur block is a right inverse of
`[2,qᵀ;q,D]`.  Stating the Schur relation as a `1 x 1` matrix identity keeps
the proof entirely algebraic. -/
theorem leaveOneResolventBlock_rightInverse {n : ℕ} (q : Fin n → ℝ)
    (D C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : c ≠ 0) (hDC : D * C = 1)
    (hschur : c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (2 : ℝ) • 1 - (columnMatrix q)ᵀ * C * columnMatrix q) :
    Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (columnMatrix q)ᵀ (columnMatrix q) D *
      leaveOneResolventBlock q C c = 1 := by
  unfold leaveOneResolventBlock
  rw [Matrix.fromBlocks_multiply]
  rw [← Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_inj]
  constructor
  · calc
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          (columnMatrix q)ᵀ * (-(c • (C * columnMatrix q))) =
          c • ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            (columnMatrix q)ᵀ * C * columnMatrix q) := by
              simp [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
              module
      _ = c • (c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [← hschur]
      _ = 1 := by simp [smul_smul, hc]
  constructor
  · have hschur00 := congrArg
      (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hschur
    have hqform :
        (∑ x, q x * ∑ y, C x y * q y) =
          ∑ y, (∑ x, q x * C x y) * q y := by
      calc
        (∑ x, q x * ∑ y, C x y * q y) =
            ∑ x, ∑ y, q x * C x y * q y := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ y, ∑ x, q x * C x y * q y := Finset.sum_comm
        _ = ∑ y, (∑ x, q x * C x y) * q y := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_mul]
    ext i j
    fin_cases i
    simp [Matrix.mul_apply, columnMatrix] at hschur00 ⊢
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hterm (x : Fin n) :
        q x * (c * ((∑ y, C x y * q y) * ∑ z, q z * C z j)) =
          c * (q x * ∑ y, C x y * q y) * ∑ z, q z * C z j := by ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hqform]
    field_simp [hc] at hschur00 ⊢
    linear_combination (∑ x, q x * C x j) * hschur00
  constructor
  · have hDCa : D * (C * columnMatrix q) = columnMatrix q := by
      rw [← Matrix.mul_assoc, hDC, Matrix.one_mul]
    simp [Matrix.mul_smul, Matrix.mul_neg, hDCa]
  · have hDCa : D * (C * columnMatrix q) = columnMatrix q := by
      rw [← Matrix.mul_assoc, hDC, Matrix.one_mul]
    have hDUV : D * ((C * columnMatrix q) * ((columnMatrix q)ᵀ * C)) =
        columnMatrix q * ((columnMatrix q)ᵀ * C) := by
      calc
        D * ((C * columnMatrix q) * ((columnMatrix q)ᵀ * C)) =
            (D * (C * columnMatrix q)) * ((columnMatrix q)ᵀ * C) := by
              simp only [Matrix.mul_assoc]
        _ = columnMatrix q * ((columnMatrix q)ᵀ * C) := by rw [hDCa]
    simp [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, hDC, hDUV]

/-- Consequently, the explicit Schur block is the nonsingular matrix inverse. -/
theorem inverse_block_eq_leaveOneResolventBlock {n : ℕ} (q : Fin n → ℝ)
    (D C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : c ≠ 0) (hDC : D * C = 1)
    (hschur : c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (2 : ℝ) • 1 - (columnMatrix q)ᵀ * C * columnMatrix q) :
    (Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (columnMatrix q)ᵀ (columnMatrix q) D)⁻¹ =
      leaveOneResolventBlock q C c := by
  apply Matrix.inv_eq_right_inv
  exact leaveOneResolventBlock_rightInverse q D C c hc hDC hschur

/-! ## Actual resolvents in deleted-coordinate blocks -/

def resolvent {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 + Q)⁻¹

def deletedCoupling {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) :
    Fin n → ℝ := fun i ↦ Q (tailCoordinate p i) p

theorem firstDeletedQ_block {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p).symm (firstDeletedEquiv p).symm Q =
      Matrix.fromBlocks 1 (columnMatrix (deletedCoupling Q p))ᵀ
        (columnMatrix (deletedCoupling Q p)) (deletePrincipal Q p) := by
  have hsymm (i j : Fin (n + 1)) : Q i j = Q j i := by
    have h := congrArg
      (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M j i) hQ
    simpa only [Matrix.transpose_apply] using h
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    simp [Matrix.reindex_apply, hdiag]
  · fin_cases i
    simp [Matrix.reindex_apply, deletedCoupling, columnMatrix, hsymm]
  · fin_cases j
    simp [Matrix.reindex_apply, deletedCoupling, columnMatrix]
  · simp [Matrix.reindex_apply, deletePrincipal]

theorem firstDeleted_resolventInput_block {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p).symm (firstDeletedEquiv p).symm (1 + Q) =
      Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (columnMatrix (deletedCoupling Q p))ᵀ
        (columnMatrix (deletedCoupling Q p))
        (1 + deletePrincipal Q p) := by
  rw [reindex_add_equiv, firstDeletedQ_block Q p hQ hdiag]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    norm_num
  · fin_cases i
    simp
  · fin_cases j
    simp
  · by_cases hij : i = j
    · subst j
      simp
    · simp [hij]

theorem deletePrincipal_posDef {n : ℕ}
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (p : Fin (n + 1))
    (hQ : Q.PosDef) : (deletePrincipal Q p).PosDef := by
  exact hQ.submatrix (tailCoordinate_injective p)

theorem resolvent_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : (resolvent Q).PosDef := by
  unfold resolvent
  exact (Matrix.PosDef.one.add hQ).inv

theorem resolvent_symmetric {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : (resolvent Q)ᵀ = resolvent Q := by
  exact (resolvent_posDef hQ).isHermitian

theorem firstDeleted_resolvent_inverse_block {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p).symm (firstDeletedEquiv p).symm
        (resolvent Q) =
      (Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (columnMatrix (deletedCoupling Q p))ᵀ
        (columnMatrix (deletedCoupling Q p))
        (1 + deletePrincipal Q p))⁻¹ := by
  have hS : (1 + Q).PosDef := Matrix.PosDef.one.add hQ
  have hdet : IsUnit (1 + Q).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hS.isUnit
  unfold resolvent
  rw [reindex_nonsingInverse (1 + Q) (firstDeletedEquiv p).symm hdet]
  rw [firstDeleted_resolventInput_block Q p hQ.isHermitian hdiag]

/-- Scalar Schur denominator `2-qᵀ(I+Q_p)⁻¹q`. -/
def deletedSchurDenominator {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) : ℝ :=
  2 - ((columnMatrix (deletedCoupling Q p))ᵀ *
    resolvent (deletePrincipal Q p) *
    columnMatrix (deletedCoupling Q p)) 0 0

def deletedSchurScalar {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) : ℝ :=
  (deletedSchurDenominator Q p)⁻¹

theorem deletedSchurDenominator_ne_zero {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    deletedSchurDenominator Q p ≠ 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := 1 + deletePrincipal Q p
  have hD : D.PosDef := Matrix.PosDef.one.add (deletePrincipal_posDef p hQ)
  letI : Invertible D := hD.isUnit.invertible
  have hBlockUnit : IsUnit (Matrix.fromBlocks
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (columnMatrix (deletedCoupling Q p))ᵀ
        (columnMatrix (deletedCoupling Q p)) D) := by
    rw [← firstDeleted_resolventInput_block Q p hQ.isHermitian hdiag]
    apply Matrix.PosDef.isUnit
    change ((1 + Q).submatrix (firstDeletedEquiv p)
      (firstDeletedEquiv p)).PosDef
    exact (Matrix.PosDef.one.add hQ).submatrix (firstDeletedEquiv p).injective
  have hSchurUnit : IsUnit
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (columnMatrix (deletedCoupling Q p))ᵀ * ⅟D *
          columnMatrix (deletedCoupling Q p)) :=
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂).mp hBlockUnit
  have hInvD : ⅟D = resolvent (deletePrincipal Q p) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    rfl
  rw [hInvD] at hSchurUnit
  have hSchurEq :
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (columnMatrix (deletedCoupling Q p))ᵀ *
          resolvent (deletePrincipal Q p) *
          columnMatrix (deletedCoupling Q p)) =
        deletedSchurDenominator Q p •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [deletedSchurDenominator]
  have hDenMatrix : IsUnit (deletedSchurDenominator Q p •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [← hSchurEq]
    exact hSchurUnit
  have hdetUnit : IsUnit (deletedSchurDenominator Q p •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hDenMatrix
  have : IsUnit (deletedSchurDenominator Q p) := by
    simpa using hdetUnit
  exact this.ne_zero

theorem deletedSchurScalar_ne_zero {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    deletedSchurScalar Q p ≠ 0 := by
  exact inv_ne_zero (deletedSchurDenominator_ne_zero Q p hQ hdiag)

theorem deletedSchurScalar_inverse {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    (deletedSchurScalar Q p)⁻¹ = deletedSchurDenominator Q p := by
  exact inv_inv _

theorem firstDeleted_resolvent_block {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p).symm (firstDeletedEquiv p).symm
        (resolvent Q) =
      leaveOneResolventBlock (deletedCoupling Q p)
        (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p) := by
  rw [firstDeleted_resolvent_inverse_block Q p hQ hdiag]
  apply inverse_block_eq_leaveOneResolventBlock
  · exact deletedSchurScalar_ne_zero Q p hQ hdiag
  · have hD := Matrix.PosDef.one.add (deletePrincipal_posDef p hQ)
    apply Matrix.mul_nonsing_inv
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hD.isUnit
  · rw [deletedSchurScalar_inverse Q p hQ hdiag]
    ext i j
    fin_cases i
    fin_cases j
    simp [deletedSchurDenominator]

theorem leaveOneKernel_actual_identity {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    leaveOneKernel (deletedCoupling Q p)
        (resolvent (deletePrincipal Q p)) =
      Matrix.reindex (firstDeletedEquiv p).symm (firstDeletedEquiv p).symm
          (resolvent Q) + firstProjector -
        (deletedSchurScalar Q p)⁻¹ •
          (leaveOneDifferenceColumn (deletedCoupling Q p)
              (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p) *
            (leaveOneDifferenceColumn (deletedCoupling Q p)
              (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p))ᵀ) := by
  rw [firstDeleted_resolvent_block Q p hQ hdiag]
  apply leaveOneKernel_identity
  · exact resolvent_symmetric (deletePrincipal_posDef p hQ)
  · exact deletedSchurScalar_ne_zero Q p hQ hdiag
  · rw [deletedSchurScalar_inverse Q p hQ hdiag]
    rfl

/-- The explicit Schur scalar is the corresponding diagonal entry of the
global resolvent. -/
theorem deletedSchurScalar_eq_resolvent_diag {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    deletedSchurScalar Q p = resolvent Q p p := by
  have h := congrArg
    (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ ↦
      M (Sum.inl 0) (Sum.inl 0))
    (firstDeleted_resolvent_block Q p hQ hdiag)
  simpa [Matrix.reindex_apply, leaveOneResolventBlock] using h.symm

/-- In block labels, the explicit leave-one column is exactly the first
column of `C-I`. -/
theorem leaveOneDifferenceColumn_actual {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    leaveOneDifferenceColumn (deletedCoupling Q p)
        (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p) =
      fun i _ ↦
        (Matrix.reindex (firstDeletedEquiv p).symm
          (firstDeletedEquiv p).symm (resolvent Q) - 1) i (Sum.inl 0) := by
  have hblock := firstDeleted_resolvent_block Q p hQ hdiag
  ext i j
  fin_cases j
  rcases i with i | i
  · fin_cases i
    have h := congrArg
      (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ ↦
        M (Sum.inl 0) (Sum.inl 0)) hblock
    simpa [leaveOneDifferenceColumn, leaveOneResolventBlock] using h.symm
  · have h := congrArg
      (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ ↦
        M (Sum.inr i) (Sum.inl 0)) hblock
    simpa [leaveOneDifferenceColumn, leaveOneResolventBlock] using h.symm

/-! ## Return the leave-one identity to global coordinates -/

def coordinateProjector {n : ℕ} (p : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p) firstProjector

def resolventDifferenceColumn {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    Matrix (Fin n) (Fin 1) ℝ :=
  fun i _ ↦ (resolvent Q - 1) i p

def leaveOneKernelOriginal {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
    (leaveOneKernel (deletedCoupling Q p)
      (resolvent (deletePrincipal Q p)))

theorem leaveOneDifferenceColumn_return_original {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p) (Equiv.refl (Fin 1))
        (leaveOneDifferenceColumn (deletedCoupling Q p)
          (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p)) =
      resolventDifferenceColumn Q p := by
  have h := leaveOneDifferenceColumn_actual Q p hQ hdiag
  ext i j
  fin_cases j
  have hi := congrArg
    (fun V : Matrix (Fin 1 ⊕ Fin n) (Fin 1) ℝ ↦
      V ((firstDeletedEquiv p).symm i) 0) h
  have hone :
      (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ)
          ((firstDeletedEquiv p).symm i) (Sum.inl 0) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i p := by
    by_cases hip : i = p
    · subst i
      have hinv : (firstDeletedEquiv p).symm p = Sum.inl 0 := by
        apply (firstDeletedEquiv p).injective
        simp
      rw [hinv]
      simp
    · have hne : (firstDeletedEquiv p).symm i ≠ Sum.inl 0 := by
        intro heq
        have heq' := congrArg (firstDeletedEquiv p) heq
        simp at heq'
        exact hip heq'
      simp [Matrix.one_apply, hip, hne]
  simpa [Matrix.reindex_apply, resolventDifferenceColumn, hone] using hi

theorem leaveOneOuter_return_original {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
        (leaveOneDifferenceColumn (deletedCoupling Q p)
            (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p) *
          (leaveOneDifferenceColumn (deletedCoupling Q p)
            (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p))ᵀ) =
      resolventDifferenceColumn Q p * (resolventDifferenceColumn Q p)ᵀ := by
  rw [reindex_mul_equiv
    (leaveOneDifferenceColumn (deletedCoupling Q p)
      (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p))
    (leaveOneDifferenceColumn (deletedCoupling Q p)
      (resolvent (deletePrincipal Q p)) (deletedSchurScalar Q p))ᵀ
    (firstDeletedEquiv p) (Equiv.refl (Fin 1)) (firstDeletedEquiv p)]
  rw [← Matrix.transpose_reindex]
  rw [leaveOneDifferenceColumn_return_original Q p hQ hdiag]

theorem reindex_sub_equiv {m n m' n' : Type*}
    (A B : Matrix m n ℝ) (em : m ≃ m') (en : n ≃ n') :
    Matrix.reindex em en (A - B) =
      Matrix.reindex em en A - Matrix.reindex em en B := rfl

theorem reindex_smul_equiv {m n m' n' : Type*}
    (a : ℝ) (A : Matrix m n ℝ) (em : m ≃ m') (en : n ≃ n') :
    Matrix.reindex em en (a • A) = a • Matrix.reindex em en A := rfl

theorem leaveOneKernelOriginal_identity {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    leaveOneKernelOriginal Q p =
      resolvent Q + coordinateProjector p -
        (resolvent Q p p)⁻¹ •
          (resolventDifferenceColumn Q p *
            (resolventDifferenceColumn Q p)ᵀ) := by
  have h := congrArg
    (Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p))
    (leaveOneKernel_actual_identity Q p hQ hdiag)
  unfold leaveOneKernelOriginal coordinateProjector
  rw [reindex_sub_equiv, reindex_add_equiv, reindex_smul_equiv,
    reindex_reindex,
    leaveOneOuter_return_original Q p hQ hdiag] at h
  simpa [Matrix.reindex_apply,
    deletedSchurScalar_eq_resolvent_diag Q p hQ hdiag] using h

theorem firstDeletedEquiv_symm_inl_iff {n : ℕ} (p i : Fin (n + 1)) :
    (firstDeletedEquiv p).symm i = Sum.inl 0 ↔ i = p := by
  constructor
  · intro h
    have h' := congrArg (firstDeletedEquiv p) h
    simpa using h'
  · intro h
    subst i
    apply (firstDeletedEquiv p).injective
    simp

theorem coordinateProjector_apply {n : ℕ} (p i j : Fin (n + 1)) :
    coordinateProjector p i j = if i = p ∧ j = p then 1 else 0 := by
  unfold coordinateProjector
  change firstProjector ((firstDeletedEquiv p).symm i)
    ((firstDeletedEquiv p).symm j) = _
  by_cases hi : i = p
  · subst i
    have hip : (firstDeletedEquiv p).symm p = Sum.inl 0 :=
      (firstDeletedEquiv_symm_inl_iff p p).2 rfl
    rw [hip]
    by_cases hj : j = p
    · subst j
      rw [hip]
      simp [firstProjector]
    · have hjp : (firstDeletedEquiv p).symm j ≠ Sum.inl 0 := by
        simpa [firstDeletedEquiv_symm_inl_iff] using hj
      rcases hrest : (firstDeletedEquiv p).symm j with a | a
      · fin_cases a
        exact (hjp hrest).elim
      · simp [firstProjector, hj]
  · have hip : (firstDeletedEquiv p).symm i ≠ Sum.inl 0 := by
      simpa [firstDeletedEquiv_symm_inl_iff] using hi
    rcases hrest : (firstDeletedEquiv p).symm i with a | a
    · fin_cases a
      exact (hip hrest).elim
    · rcases hrestj : (firstDeletedEquiv p).symm j with b | b <;>
        simp [firstProjector, hi, hrestj]

theorem sum_coordinateProjector {n : ℕ} :
    ∑ p : Fin (n + 1), coordinateProjector p =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [coordinateProjector_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

def resolventDiagonalInverse {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun p ↦ (resolvent Q p p)⁻¹

def resolventDifference {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  resolvent Q - 1

def resolventRemainder {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  resolventDifference Q * resolventDiagonalInverse Q *
    (resolventDifference Q)ᵀ

theorem sum_resolventDifference_outer {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∑ p : Fin n, (resolvent Q p p)⁻¹ •
        (resolventDifferenceColumn Q p *
          (resolventDifferenceColumn Q p)ᵀ) =
      resolventRemainder Q := by
  ext i j
  simp [resolventRemainder, resolventDifferenceColumn,
    resolventDifference, resolventDiagonalInverse, Matrix.mul_apply,
    Matrix.diagonal, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = j
  · subst x
    ring
  · have hx' : j ≠ x := Ne.symm hx
    simp [Matrix.one_apply, hx, hx']
    ring

theorem sum_leaveOneKernelOriginal {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    ∑ p : Fin (n + 1), leaveOneKernelOriginal Q p =
      (Fintype.card (Fin (n + 1)) : ℝ) • resolvent Q + 1 -
        resolventRemainder Q := by
  simp_rw [leaveOneKernelOriginal_identity Q _ hQ hdiag]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_coordinateProjector, sum_resolventDifference_outer]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, Finset.card_univ]

theorem conditionedInductionCandidate_eq_affine_kernel {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (gamma : ℝ) :
    conditionedInductionCandidate Q p (resolvent (deletePrincipal Q p)) gamma =
      (1 - gamma) • coordinateProjector p +
        gamma • leaveOneKernelOriginal Q p := by
  unfold conditionedInductionCandidate coordinateProjector
    leaveOneKernelOriginal leaveOneKernel
  rw [← reindex_smul_equiv, ← reindex_smul_equiv, ← reindex_add_equiv]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  unfold deletedCoupling
  module

/-- Exact averaged candidate produced by the deleted-principal induction
hypotheses.  This is the paper's average-`K_i` identity with every
normalization made explicit. -/
theorem average_conditionedInductionCandidate_exact {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (gamma : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
        ∑ p, conditionedInductionCandidate Q p
          (resolvent (deletePrincipal Q p)) gamma =
      gamma • resolvent Q +
        ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
          (1 - gamma • resolventRemainder Q) := by
  simp_rw [conditionedInductionCandidate_eq_affine_kernel]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    sum_coordinateProjector, sum_leaveOneKernelOriginal Q hQ hdiag]
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) ≠ 0 := by positivity
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [hcard]
  ring

/-! ## Closing the fixed-global-`L` induction -/

/-- Every diagonal entry of the resolvent is at least `1/2` when `Q` is
positive definite with unit diagonal.  The proof is the exact Schur
complement argument used in the manuscript. -/
theorem resolvent_diag_ge_half_succ {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    ∀ p, (1 / 2 : ℝ) ≤ resolvent Q p p := by
  intro p
  let q : Fin n → ℝ := deletedCoupling Q p
  let C : Matrix (Fin n) (Fin n) ℝ :=
    resolvent (deletePrincipal Q p)
  have hC : C.PosDef := resolvent_posDef (deletePrincipal_posDef p hQ)
  have hquad : 0 ≤ q ⬝ᵥ (C *ᵥ q) :=
    hC.posSemidef.dotProduct_mulVec_nonneg q
  have hentry :
      ((columnMatrix q)ᵀ * C * columnMatrix q) 0 0 =
        q ⬝ᵥ (C *ᵥ q) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.mulVec, columnMatrix, dotProduct]
  have hden_le : deletedSchurDenominator Q p ≤ 2 := by
    rw [show deletedSchurDenominator Q p =
        2 - ((columnMatrix q)ᵀ * C * columnMatrix q) 0 0 by rfl,
      hentry]
    linarith
  have hcpos : 0 < deletedSchurScalar Q p := by
    rw [deletedSchurScalar_eq_resolvent_diag Q p hQ hdiag]
    exact (resolvent_posDef hQ).diag_pos (i := p)
  have hcinv : (deletedSchurScalar Q p)⁻¹ ≤ 2 := by
    rw [deletedSchurScalar_inverse Q p hQ hdiag]
    exact hden_le
  have hhalf : (1 / 2 : ℝ) ≤ deletedSchurScalar Q p := by
    rw [inv_le_iff_one_le_mul₀ hcpos] at hcinv
    nlinarith
  simpa [deletedSchurScalar_eq_resolvent_diag Q p hQ hdiag] using hhalf

/-- Dimension-uniform form of `resolvent_diag_ge_half_succ`; the zero
dimensional case is vacuous. -/
theorem resolvent_diag_ge_half {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1) :
    ∀ p, (1 / 2 : ℝ) ≤ resolvent Q p p := by
  cases n with
  | zero => exact fun p ↦ Fin.elim0 p
  | succ n => exact resolvent_diag_ge_half_succ Q hQ hdiag

theorem resolventDiagonalInverse_eq_inverseDiagonal {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    resolventDiagonalInverse Q = inverseDiagonal (resolvent Q) := rfl

theorem resolventDifference_symmetric {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (resolventDifference Q)ᵀ = resolventDifference Q := by
  simp [resolventDifference, resolvent_symmetric hQ]

/-- The rank-one remainder in the leave-one identity is small enough for
the sharp fixed-global-`L` coefficient.  This is the PSD-remainder gate in
the worst-case induction. -/
theorem resolventRemainder_scaled_le_one {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L) (hQL : Q ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    QuadraticLE
      (((1 + L) ^ 2 / (2 * L ^ 2)) • resolventRemainder Q)
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let C : Matrix (Fin n) (Fin n) ℝ := resolvent Q
  let D : Matrix (Fin n) (Fin n) ℝ := resolventDiagonalInverse Q
  let A : Matrix (Fin n) (Fin n) ℝ := resolventDifference Q
  let γ : ℝ := (1 + L) ^ 2 / (2 * L ^ 2)
  let α : ℝ := L / (1 + L)
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    positivity
  have hDord :=
    (inverseDiagonal_nonneg_le_two C
      (by simpa [C] using resolvent_diag_ge_half Q hQ hdiag)).2
  have hDsym : Dᵀ = D := by
    simp [D, resolventDiagonalInverse]
  have hDquad : QuadraticLE D
      ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    apply (quadraticLE_iff_matrix_le_of_symmetric hDsym (by simp)).2
    simpa [D, C, resolventDiagonalInverse, inverseDiagonal] using hDord
  have hcomplement :=
    one_sub_nonsingInverse_bounds Q L hQ (le_trans zero_le_one hL) hQL
  have hAsym : Aᵀ = A := by
    simpa [A] using resolventDifference_symmetric hQ
  have hAA :
      A * A = (1 - C) * (1 - C) := by
    dsimp [A, C, resolventDifference, resolvent]
    noncomm_ring
  have hAsq : A * A ≤ α ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hAA]
    simpa [C, α, resolvent] using hcomplement.2.2
  have hAvec : ∀ x : Fin n → ℝ,
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ α ^ 2 * (x ⬝ᵥ x) :=
    mulVec_normSq_le_of_sq_le A α hAsym hAsq
  have hscale : 2 * γ * α ^ 2 ≤ 1 := by
    have hcancel := gamma_cancellation hL
    have heq : 2 * γ * α ^ 2 = 1 := by
      calc
        2 * γ * α ^ 2 = γ * (2 * α ^ 2) := by ring
        _ = 1 := by simpa [γ, α] using hcancel
    exact heq.le
  have hrem := scaled_congruence_le_one D A γ α hγ hDquad hAvec hscale
  change QuadraticLE (γ • (A * D * Aᵀ)) 1
  simpa only [hAsym] using hrem

/-- Multiplying a positive-semidefinite bracket by the positive uniform
normalization preserves its quadratic nonnegativity. -/
theorem normalized_one_sub_nonnegative {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (gamma : ℝ)
    (hR : QuadraticLE (gamma • R) 1) :
    QuadraticLE 0
      (((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) • (1 - gamma • R)) := by
  intro x
  have hx := hR x
  have hbracket : 0 ≤ x ⬝ᵥ ((1 - gamma • R) *ᵥ x) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hx ⊢
    linarith
  have hnorm : 0 ≤ (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ := by positivity
  have hprod := mul_nonneg hnorm hbracket
  simpa only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] using hprod

/-- Successor-dimensional induction step with the same global spectral
upper bound `L` and hence the same sharp coefficient on every deleted
principal problem. -/
theorem averagedInverseGram_lower_fixedL_succ {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L) (hQL : Q ≤ L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hTail : ∀ p, QuadraticLE
      (((1 + L) ^ 2 / (2 * L ^ 2)) •
        resolvent (deletePrincipal Q p))
      (averagedInverseGram (deletePrincipal Q p))) :
    QuadraticLE
      (((1 + L) ^ 2 / (2 * L ^ 2)) • resolvent Q)
      (averagedInverseGram Q) := by
  let gamma : ℝ := (1 + L) ^ 2 / (2 * L ^ 2)
  let candidate : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
      ∑ p, conditionedInductionCandidate Q p
        (resolvent (deletePrincipal Q p)) gamma
  let remainder : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹) •
      (1 - gamma • resolventRemainder Q)
  have hcandidate : QuadraticLE candidate (averagedInverseGram Q) := by
    dsimp [candidate, gamma]
    exact averagedInverseGram_lower_from_deleted Q
      (fun p ↦ resolvent (deletePrincipal Q p))
      ((1 + L) ^ 2 / (2 * L ^ 2)) hdiag hTail
  have hdecomp : candidate = gamma • resolvent Q + remainder := by
    dsimp [candidate, remainder]
    exact average_conditionedInductionCandidate_exact Q gamma hQ hdiag
  have hscaled : QuadraticLE (gamma • resolventRemainder Q) 1 := by
    dsimp [gamma]
    exact resolventRemainder_scaled_le_one Q L hQ hdiag hL hQL
  have hremainder : QuadraticLE 0 remainder := by
    dsimp [remainder]
    exact normalized_one_sub_nonnegative
      (resolventRemainder Q) gamma hscaled
  have hmain : QuadraticLE (gamma • resolvent Q) candidate :=
    inverseGS_induction_finish candidate (resolvent Q) remainder gamma
      hdecomp hremainder
  exact quadraticLE_trans hmain hcandidate

/-- A fixed global scalar upper bound is inherited by every deleted
principal submatrix. -/
theorem deletePrincipal_scalar_sub_posSemidef {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L : ℝ)
    (p : Fin (n + 1))
    (hQL : (L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - Q).PosSemidef) :
    (L • (1 : Matrix (Fin n) (Fin n) ℝ) -
      deletePrincipal Q p).PosSemidef := by
  have hsub :
      ((L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - Q).submatrix
        (tailCoordinate p) (tailCoordinate p)).PosSemidef :=
    hQL.submatrix (tailCoordinate p)
  have heq :
      (L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - Q).submatrix
          (tailCoordinate p) (tailCoordinate p) =
        L • (1 : Matrix (Fin n) (Fin n) ℝ) - deletePrincipal Q p := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [deletePrincipal]
    · have htail : tailCoordinate p i ≠ tailCoordinate p j :=
        (tailCoordinate_injective p).ne hij
      simp [deletePrincipal, hij, htail]
  rw [← heq]
  exact hsub

/-- Sharp fixed-global-`L` inverse--Gauss--Seidel average bound in every
finite dimension.  This is the end-to-end matrix statement behind the
RPCD worst-case expected-function-value upper bound. -/
theorem averagedInverseGram_lower_fixedL {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (L : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L) (hQL : Q ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    QuadraticLE
      (((1 + L) ^ 2 / (2 * L ^ 2)) • resolvent Q)
      (averagedInverseGram Q) := by
  induction n with
  | zero =>
      intro x
      simp [Matrix.mulVec, dotProduct]
  | succ n ih =>
      apply averagedInverseGram_lower_fixedL_succ Q L hQ hdiag hL hQL
      intro p
      have htailPSD := deletePrincipal_scalar_sub_posSemidef Q L p
        (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hQL))
      have htail :
          deletePrincipal Q p ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) :=
        sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr htailPSD)
      exact ih (deletePrincipal Q p)
        (deletePrincipal_posDef p hQ)
        (deletePrincipal_unitDiagonal Q p hdiag)
        htail

/-! ## Actual one-epoch finite expectation -/

theorem positionMatrix_mulVec_positionVector {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    positionMatrix Q sigma *ᵥ positionVector sigma x =
      (Q *ᵥ x) ∘ sigma := by
  change Q.submatrix sigma sigma *ᵥ positionVector sigma x = _
  have h := Matrix.submatrix_mulVec_equiv Q
    (positionVector sigma x) sigma sigma
  have hx : positionVector sigma x ∘ sigma.symm = x := by
    funext i
    simp [positionVector]
  rw [hx] at h
  exact h

/-- The squared displacement in the exact sweep identity is the quadratic
loss generated by the concrete inverse Gram matrix for that permutation. -/
theorem sweepDisplacement_normSq_eq_inverseGram_loss {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (hQ : Qᵀ = Q) :
    sweepDisplacement Q sigma x ⬝ᵥ sweepDisplacement Q sigma x =
      x ⬝ᵥ ((Q * inverseGram Q sigma * Q) *ᵥ x) := by
  let G : Matrix (Fin n) (Fin n) ℝ :=
    (orderedLower Q sigma)⁻¹
  let g : Fin n → ℝ :=
    positionMatrix Q sigma *ᵥ positionVector sigma x
  have hcong :
      x ⬝ᵥ ((Q * inverseGram Q sigma * Q) *ᵥ x) =
        (Q *ᵥ x) ⬝ᵥ (inverseGram Q sigma *ᵥ (Q *ᵥ x)) := by
    simpa [hQ, Matrix.mul_assoc] using
      quadratic_congruence_apply (inverseGram Q sigma) Q x
  have hreindex :
      (Q *ᵥ x) ⬝ᵥ (inverseGram Q sigma *ᵥ (Q *ᵥ x)) =
        g ⬝ᵥ ((Gᵀ * G) *ᵥ g) := by
    unfold inverseGram
    rw [quadraticForm_reindex]
    simpa [G, g, positionMatrix_mulVec_positionVector]
  have hgram :
      g ⬝ᵥ ((Gᵀ * G) *ᵥ g) =
        (G *ᵥ g) ⬝ᵥ (G *ᵥ g) := by
    simpa using quadratic_congruence_apply
      (1 : Matrix (Fin n) (Fin n) ℝ) G g
  rw [hcong, hreindex, hgram]
  simp [sweepDisplacement, G, g]

/-- Energy after the epoch associated with one concrete permutation, in the
permutation-position coordinates. -/
def rpcdPermutationEnergy {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (sigma : Equiv.Perm (Fin n)) : ℝ :=
  energy (positionMatrix Q sigma) (sweepPosition Q sigma x)

theorem rpcdPermutationEnergy_eq_loss {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (sigma : Equiv.Perm (Fin n))
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    rpcdPermutationEnergy Q x sigma =
      energy Q x - x ⬝ᵥ ((Q * inverseGram Q sigma * Q) *ᵥ x) := by
  have henergy := sweepPosition_energy_identity Q sigma x hQ hdiag
  have hstart :
      energy (positionMatrix Q sigma) (positionVector sigma x) =
        energy Q x := by
    have h := quadraticForm_reindex Q sigma.symm (positionVector sigma x)
    have hx : positionVector sigma x ∘ sigma.symm = x := by
      funext i
      simp [positionVector]
    rw [hx] at h
    simpa [energy, positionMatrix] using h
  rw [hstart, sweepDisplacement_normSq_eq_inverseGram_loss Q sigma x hQ]
    at henergy
  unfold rpcdPermutationEnergy
  linarith

/-- The exact finite uniform expectation over all coordinate permutations. -/
def rpcdExpectedEnergy {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) *
    ∑ sigma : Equiv.Perm (Fin n), rpcdPermutationEnergy Q x sigma

theorem rpcdExpectedEnergy_exact {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    rpcdExpectedEnergy Q x =
      energy Q x -
        x ⬝ᵥ ((Q * averagedInverseGram Q * Q) *ᵥ x) := by
  unfold rpcdExpectedEnergy averagedInverseGram
  simp_rw [rpcdPermutationEnergy_eq_loss Q x _ hQ hdiag]
  simp only [Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcard :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  field_simp [hcard]
  rw [Finset.card_univ]

/-- End-of-epoch iterate returned from permutation-position labels to the
original coordinate labels. -/
def rpcdEpoch {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  sweepPosition Q sigma x ∘ sigma.symm

theorem rpcdEpoch_energy {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    energy Q (rpcdEpoch Q sigma x) = rpcdPermutationEnergy Q x sigma := by
  unfold rpcdEpoch rpcdPermutationEnergy
  symm
  simpa [energy, positionMatrix] using
    quadraticForm_reindex Q sigma.symm (sweepPosition Q sigma x)

theorem rpcdExpectedEnergy_eq_epoch_average {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    rpcdExpectedEnergy Q x =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) *
        ∑ sigma : Equiv.Perm (Fin n), energy Q (rpcdEpoch Q sigma x) := by
  unfold rpcdExpectedEnergy
  simp_rw [rpcdEpoch_energy]

/-- Concrete finite nested expectation after `K` independently and
uniformly sampled permutations. -/
def rpcdKEpochExpectedEnergy {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, x => energy Q x
  | K + 1, x =>
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) *
        ∑ sigma : Equiv.Perm (Fin n),
          rpcdKEpochExpectedEnergy Q K (rpcdEpoch Q sigma x)

/-- A pointwise one-epoch finite-average contraction iterates over the
explicit nested finite averages. -/
theorem rpcdKEpochExpectedEnergy_geometric {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (q : ℝ)
    (hq : 0 ≤ q)
    (hone : ∀ x, rpcdExpectedEnergy Q x ≤ q * energy Q x) :
    ∀ K x, rpcdKEpochExpectedEnergy Q K x ≤ q ^ K * energy Q x := by
  intro K
  induction K with
  | zero =>
      intro x
      simp [rpcdKEpochExpectedEnergy]
  | succ K ih =>
      intro x
      rw [rpcdKEpochExpectedEnergy]
      have hnorm :
          0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by positivity
      have hsum :
          ∑ sigma : Equiv.Perm (Fin n),
              rpcdKEpochExpectedEnergy Q K (rpcdEpoch Q sigma x) ≤
            ∑ sigma : Equiv.Perm (Fin n),
              q ^ K * energy Q (rpcdEpoch Q sigma x) :=
        Finset.sum_le_sum fun sigma _ ↦ ih (rpcdEpoch Q sigma x)
      calc
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
              ∑ sigma : Equiv.Perm (Fin n),
                rpcdKEpochExpectedEnergy Q K (rpcdEpoch Q sigma x)
            ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
              ∑ sigma : Equiv.Perm (Fin n),
                q ^ K * energy Q (rpcdEpoch Q sigma x) :=
          mul_le_mul_of_nonneg_left hsum hnorm
        _ = q ^ K * rpcdExpectedEnergy Q x := by
          rw [rpcdExpectedEnergy_eq_epoch_average]
          simp only [Finset.mul_sum]
          ring
        _ ≤ q ^ K * (q * energy Q x) :=
          mul_le_mul_of_nonneg_left (hone x) (pow_nonneg hq K)
        _ = q ^ (K + 1) * energy Q x := by
          rw [pow_succ]
          ring

/-! ## Spectral loss and concrete contraction -/

/-- The resolvent loss has the sharp strong-convexity lower bound
`Q(I+Q)⁻¹Q ≽ (mu/(1+mu))Q`. -/
theorem resolvent_loss_lower {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (mu : ℝ)
    (hQ : Q.PosDef) (hmu : 0 < mu)
    (hmuQ : mu • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q) :
    QuadraticLE
      ((mu / (1 + mu)) • Q)
      (Q * resolvent Q * Q) := by
  let f : ℝ → ℝ := fun lambda ↦ (mu / (1 + mu)) * lambda
  let g : ℝ → ℝ := fun lambda ↦ lambda * (1 + lambda)⁻¹ * lambda
  have hmuAlg : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) mu ≤ Q := by
    simpa [Algebra.algebraMap_eq_smul_one] using hmuQ
  have hspectrum : ∀ lambda ∈ spectrum ℝ Q, mu ≤ lambda :=
    (algebraMap_le_iff_le_spectrum hQ.isHermitian).mp hmuAlg
  have hnz : ∀ lambda ∈ spectrum ℝ Q, 1 + lambda ≠ 0 := by
    intro lambda hlambda
    nlinarith [posDef_spectrum_pos hQ lambda hlambda]
  have hrescont :
      ContinuousOn (fun lambda : ℝ ↦ (1 + lambda)⁻¹) (spectrum ℝ Q) :=
    (continuousOn_const.add continuousOn_id).inv₀ hnz
  have hfcont : ContinuousOn f (spectrum ℝ Q) := by
    dsimp [f]
    fun_prop
  have hgcont : ContinuousOn g (spectrum ℝ Q) := by
    dsimp [g]
    exact (continuousOn_id.mul hrescont).mul continuousOn_id
  have hpoint : ∀ lambda ∈ spectrum ℝ Q, f lambda ≤ g lambda := by
    intro lambda hlambda
    have hscalar := scalar_resolvent_lower hmu (hspectrum lambda hlambda)
    dsimp [f, g]
    calc
      mu / (1 + mu) * lambda = lambda * mu / (1 + mu) := by ring
      _ ≤ lambda ^ 2 / (1 + lambda) := hscalar
      _ = lambda * (1 + lambda)⁻¹ * lambda := by
        rw [div_eq_mul_inv, pow_two]
        ring
  have hcfc : cfc f Q ≤ cfc g Q :=
    (cfc_le_iff f g Q hfcont hgcont hQ.isHermitian).2 hpoint
  have hfmat : cfc f Q = (mu / (1 + mu)) • Q := by
    dsimp [f]
    exact cfc_const_mul_id (mu / (1 + mu)) Q hQ.isHermitian
  have hresmat :
      cfc (fun lambda : ℝ ↦ (1 + lambda)⁻¹) Q = resolvent Q := by
    exact (nonsingInverse_one_add_eq_cfc Q hQ).symm
  have hidmat : cfc (fun lambda : ℝ ↦ lambda) Q = Q :=
    cfc_id' ℝ (a := Q) hQ.isHermitian
  have hgmat : cfc g Q = Q * resolvent Q * Q := by
    dsimp [g]
    calc
      cfc (fun lambda : ℝ ↦ lambda * (1 + lambda)⁻¹ * lambda) Q =
          cfc (fun lambda : ℝ ↦ lambda * (1 + lambda)⁻¹) Q *
            cfc (fun lambda : ℝ ↦ lambda) Q :=
        cfc_mul (fun lambda : ℝ ↦ lambda * (1 + lambda)⁻¹)
          (fun lambda : ℝ ↦ lambda) Q
          (continuousOn_id.mul hrescont) continuousOn_id
      _ = (cfc (fun lambda : ℝ ↦ lambda) Q *
            cfc (fun lambda : ℝ ↦ (1 + lambda)⁻¹) Q) *
            cfc (fun lambda : ℝ ↦ lambda) Q := by
        rw [cfc_mul (fun lambda : ℝ ↦ lambda)
          (fun lambda : ℝ ↦ (1 + lambda)⁻¹) Q continuousOn_id hrescont]
      _ = Q * resolvent Q * Q := by rw [hidmat, hresmat]
  rw [hfmat, hgmat] at hcfc
  have hQsym : Qᵀ = Q := hQ.isHermitian
  apply (quadraticLE_iff_matrix_le_of_symmetric
    (by rw [Matrix.transpose_smul, hQsym])
    (by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hQsym,
        resolvent_symmetric hQ, Matrix.mul_assoc])).2
  exact hcfc

/-- Concrete sharp one-epoch expected-function-value contraction, obtained
by combining the exact finite average with the all-permutation matrix bound
and the resolvent spectral loss. -/
theorem rpcdExpectedEnergy_contraction {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (L mu : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L) (hQL : Q ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hmu : 0 < mu) (hmuQ : mu • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Q)
    (x : Fin n → ℝ) :
    rpcdExpectedEnergy Q x ≤
      (1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu))) *
        energy Q x := by
  apply one_epoch_contraction_from_matrix_bounds
    Q (averagedInverseGram Q) (resolvent Q) x
    (rpcdExpectedEnergy Q x)
    ((1 + L) ^ 2 / (2 * L ^ 2)) (mu / (1 + mu))
  · exact hQ.isHermitian
  · positivity
  · positivity
  · exact rpcdExpectedEnergy_exact Q x hQ.isHermitian hdiag
  · exact averagedInverseGram_lower_fixedL Q L hQ hdiag hL hQL
  · exact resolvent_loss_lower Q mu hQ hmu hmuQ

theorem rpcd_gamma_le_two {L : ℝ} (hL : 1 ≤ L) :
    (1 + L) ^ 2 / (2 * L ^ 2) ≤ 2 := by
  have hden : 0 < 2 * L ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (L - 1)]

theorem spectral_lower_le_unit_diag_succ {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (mu : ℝ)
    (hdiag : ∀ i, Q i i = 1)
    (hmuQ : mu • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≤ Q) :
    mu ≤ 1 := by
  rw [Matrix.le_iff] at hmuQ
  have hentry := hmuQ.diag_nonneg (i := (0 : Fin (n + 1)))
  simpa [hdiag] using hentry

theorem mu_ratio_le_half {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1) :
    mu / (1 + mu) ≤ (1 / 2 : ℝ) := by
  have hden : 0 < 1 + mu := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- The sharp contraction factor is nonnegative under the unit-diagonal
normalization (and is automatically strictly below one). -/
theorem rpcd_contraction_factor_nonnegative {L mu : ℝ}
    (hL : 1 ≤ L) (hmu : 0 < mu) (hmu1 : mu ≤ 1) :
    0 ≤ 1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)) := by
  have hgamma := rpcd_gamma_le_two hL
  have hratio := mu_ratio_le_half hmu hmu1
  have hratio0 : 0 ≤ mu / (1 + mu) := by positivity
  have hprod :
      ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)) ≤ 1 := by
    calc
      ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)) ≤
          2 * (mu / (1 + mu)) :=
        mul_le_mul_of_nonneg_right hgamma hratio0
      _ ≤ 2 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 1 := by norm_num
  linarith

/-- Headline finite-`K` theorem: the actual nested uniform-permutation
expectation contracts geometrically at the sharp worst-case upper-bound rate. -/
theorem rpcdKEpochExpectedEnergy_sharp {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L mu : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hL : 1 ≤ L)
    (hQL : Q ≤ L • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hmu : 0 < mu)
    (hmuQ : mu • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≤ Q) :
    ∀ K x,
      rpcdKEpochExpectedEnergy Q K x ≤
        (1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu))) ^ K *
          energy Q x := by
  apply rpcdKEpochExpectedEnergy_geometric Q
    (1 - ((1 + L) ^ 2 / (2 * L ^ 2)) * (mu / (1 + mu)))
  · exact rpcd_contraction_factor_nonnegative hL hmu
      (spectral_lower_le_unit_diag_succ Q mu hdiag hmuQ)
  · intro x
    exact rpcdExpectedEnergy_contraction Q L mu hQ hdiag hL hQL
      hmu hmuQ x

end

end MergedRpcdAudit
