import Mathlib
import MergedRpcdAudit.UpperBoundAlgebra

/-!
# Bridges between quadratic-form and C-star matrix order

The RPCD upper-bound proof is naturally written in quadratic-form order,
whereas Mathlib's inverse-antitonicity and norm-square estimates use the
scoped positive-semidefinite order on real matrices.  This file proves the
small conversion and spectral-order lemmas needed to pass between the two
presentations.
-/

namespace MergedRpcdAudit

open Matrix
open scoped MatrixOrder

noncomputable section

/- The scope exports both the construction's intermediate preorder and its
final partial order.  Pin the latter locally so all `≤` expressions use the
same instance, including those produced by the generic CFC API. -/
attribute [-instance] Matrix.instPreOrder
local instance matrixPartialOrder {n : Type*} :
    PartialOrder (Matrix n n ℝ) := Matrix.instPartialOrder

/-- For symmetric real matrices, the manuscript's `QuadraticLE` predicate is
exactly Mathlib's positive-semidefinite matrix order. -/
theorem quadraticLE_iff_matrix_le_of_symmetric
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    QuadraticLE A B ↔ A ≤ B := by
  constructor
  · intro h
    rw [Matrix.le_iff]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · simpa [Matrix.IsHermitian, hA, hB]
    · intro x
      have hx := h x
      simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr hx
  · intro h x
    have hpsd : (B - A).PosSemidef := h
    have hx := hpsd.dotProduct_mulVec_nonneg x
    simpa [Matrix.sub_mulVec, dotProduct_sub] using hx

/-- Quadratic-form nonnegativity of a symmetric matrix is equivalent to its
positive-semidefiniteness. -/
theorem quadratic_nonneg_iff_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    (∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) ↔ A.PosSemidef := by
  constructor
  · intro h
    have hq : QuadraticLE (0 : Matrix n n ℝ) A := by
      intro x
      simpa using h x
    have hle : (0 : Matrix n n ℝ) ≤ A :=
      (quadraticLE_iff_matrix_le_of_symmetric
        (A := (0 : Matrix n n ℝ)) (B := A) (by simp) hA).mp hq
    exact Matrix.nonneg_iff_posSemidef.mp hle
  · intro h
    have hq := (quadraticLE_iff_matrix_le_of_symmetric
      (A := (0 : Matrix n n ℝ)) (B := A) (by simp) hA).mpr h.nonneg
    intro x
    simpa using hq x

/-- A positive-definite real matrix has strictly positive real spectrum. -/
theorem posDef_spectrum_pos
    {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ x ∈ spectrum ℝ Q, 0 < x := by
  intro x hx
  rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hQ.eigenvalues_pos i

/-- The matrix resolvent is the continuous functional calculus of the scalar
resolvent on a positive-definite real matrix. -/
theorem nonsingInverse_one_add_eq_cfc
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    (1 + Q)⁻¹ = cfc (fun x : ℝ ↦ (1 + x)⁻¹) Q := by
  have hnz : ∀ x ∈ spectrum ℝ Q, (1 + x) ≠ 0 := by
    intro x hx
    nlinarith [posDef_spectrum_pos hQ x hx]
  have hlinear : cfc (fun x : ℝ ↦ 1 + x) Q = 1 + Q := by
    have hadd := cfc_add (a := Q) (fun _x : ℝ ↦ 1) (fun x : ℝ ↦ x)
      (by fun_prop) (by fun_prop)
    have hc1 : cfc (fun _x : ℝ ↦ 1) Q =
        algebraMap ℝ (Matrix n n ℝ) 1 := cfc_const 1 Q hQ.isHermitian
    have hcid : cfc (fun x : ℝ ↦ x) Q = Q :=
      cfc_id' ℝ (a := Q) hQ.isHermitian
    calc
      cfc (fun x : ℝ ↦ 1 + x) Q =
          cfc (fun _x : ℝ ↦ 1) Q + cfc (fun x : ℝ ↦ x) Q := hadd
      _ = algebraMap ℝ (Matrix n n ℝ) 1 + Q := by
        rw [hc1, hcid]
      _ = 1 + Q := by simp
  calc
    (1 + Q)⁻¹ = Ring.inverse (1 + Q) := Matrix.nonsing_inv_eq_ringInverse (1 + Q)
    _ = Ring.inverse (cfc (fun x : ℝ ↦ 1 + x) Q) := by rw [hlinear]
    _ = cfc (fun x : ℝ ↦ (1 + x)⁻¹) Q :=
      (cfc_inv (fun x : ℝ ↦ 1 + x) Q hnz (by fun_prop) hQ.isHermitian).symm

/-- Scalar spectral bounds for the matrix resolvent under
`0 ≺ Q ≼ L I`. -/
theorem nonsingInverse_one_add_bounds
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (L : ℝ) (hQ : Q.PosDef) (hL0 : 0 ≤ L)
    (hQL : Q ≤ L • (1 : Matrix n n ℝ)) :
    (1 / (1 + L)) • (1 : Matrix n n ℝ) ≤ (1 + Q)⁻¹ ∧
      (1 + Q)⁻¹ ≤ 1 := by
  have hspectrumL : ∀ x ∈ spectrum ℝ Q, x ≤ L := by
    have hQL' : Q ≤ algebraMap ℝ (Matrix n n ℝ) L := by
      simpa [Algebra.algebraMap_eq_smul_one] using hQL
    exact (le_algebraMap_iff_spectrum_le hQ.isHermitian).mp hQL'
  have hnz : ∀ x ∈ spectrum ℝ Q, (1 + x) ≠ 0 := by
    intro x hx
    nlinarith [posDef_spectrum_pos hQ x hx]
  have hfcont : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (spectrum ℝ Q) :=
    (continuousOn_const.add continuousOn_id).inv₀ hnz
  rw [nonsingInverse_one_add_eq_cfc Q hQ]
  constructor
  · have hpoint : ∀ x ∈ spectrum ℝ Q,
        1 / (1 + L) ≤ (1 + x)⁻¹ := by
      intro x hx
      have hx0 := (posDef_spectrum_pos hQ x hx).le
      have hxL := hspectrumL x hx
      have hdenx : 0 < 1 + x := by positivity
      have hdenL : 0 < 1 + L := by positivity
      simpa only [one_div] using
        (one_div_le_one_div_of_le hdenx (by linarith : 1 + x ≤ 1 + L))
    have h := (algebraMap_le_cfc_iff (fun x : ℝ ↦ (1 + x)⁻¹)
      (1 / (1 + L)) Q hfcont hQ.isHermitian).2 hpoint
    rw [← Algebra.algebraMap_eq_smul_one]
    exact h
  · have hpoint : ∀ x ∈ spectrum ℝ Q, (1 + x)⁻¹ ≤ 1 := by
      intro x hx
      have hx0 := (posDef_spectrum_pos hQ x hx).le
      have hdenx : 0 < 1 + x := by positivity
      rw [inv_le_one₀ hdenx]
      linarith
    have h := (cfc_le_algebraMap_iff (fun x : ℝ ↦ (1 + x)⁻¹)
      1 Q hfcont hQ.isHermitian).2 hpoint
    exact h

/-- A nonnegative Hermitian contraction bounded by `alpha I` has its square
bounded by `alpha^2 I`.  This is the precise spectral step used for
`I-(I+Q)^{-1}` in the averaged inverse Gauss--Seidel proof. -/
theorem sq_le_scalar_sq_one_of_nonneg_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (alpha : ℝ)
    (hA0 : (0 : Matrix n n ℝ) ≤ A)
    (halpha : 0 ≤ alpha)
    (hAle : A ≤ alpha • (1 : Matrix n n ℝ)) :
    A * A ≤ alpha ^ 2 • (1 : Matrix n n ℝ) := by
  have hherm : A.IsHermitian := hA0.isSelfAdjoint
  have hspectrum0 : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg A).mp hA0
  have hspectrumAlpha : ∀ x ∈ spectrum ℝ A, x ≤ alpha := by
    have hAle' : A ≤ algebraMap ℝ (Matrix n n ℝ) alpha := by
      simpa [Algebra.algebraMap_eq_smul_one] using hAle
    exact (le_algebraMap_iff_spectrum_le hherm).mp hAle'
  have hcfc :
      cfc (fun x : ℝ ↦ x ^ 2) A ≤
        cfc (fun _x : ℝ ↦ alpha ^ 2) A := by
    refine (cfc_le_iff (fun x : ℝ ↦ x ^ 2)
      (fun _x : ℝ ↦ alpha ^ 2) A (by fun_prop) (by fun_prop) hherm).2 ?_
    intro x hx
    nlinarith [hspectrum0 x hx, hspectrumAlpha x hx]
  calc
    A * A = A ^ 2 := by rw [pow_two]
    _ = cfc (fun x : ℝ ↦ x ^ 2) A := (cfc_pow_id A 2 hherm).symm
    _ ≤ cfc (fun _x : ℝ ↦ alpha ^ 2) A := hcfc
    _ = algebraMap ℝ (Matrix n n ℝ) (alpha ^ 2) :=
      cfc_const (alpha ^ 2) A hherm
    _ = alpha ^ 2 • (1 : Matrix n n ℝ) := by
      simp [Algebra.algebraMap_eq_smul_one]

/-- The resolvent complement `I-(I+Q)^{-1}` is a positive contraction with
the sharp scalar bound `L/(1+L)`, including the squared bound required by
the RPCD rank-one remainder estimate. -/
theorem one_sub_nonsingInverse_bounds
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (L : ℝ) (hQ : Q.PosDef) (hL0 : 0 ≤ L)
    (hQL : Q ≤ L • (1 : Matrix n n ℝ)) :
    let C := (1 + Q)⁻¹
    let alpha := L / (1 + L)
    (0 : Matrix n n ℝ) ≤ 1 - C ∧
      1 - C ≤ alpha • 1 ∧
      (1 - C) * (1 - C) ≤ alpha ^ 2 • 1 := by
  dsimp only
  obtain ⟨hClower, hCupper⟩ := nonsingInverse_one_add_bounds Q L hQ hL0 hQL
  have hA0 : (0 : Matrix n n ℝ) ≤ 1 - (1 + Q)⁻¹ :=
    sub_nonneg.mpr hCupper
  have hAlpha : 0 ≤ L / (1 + L) := by positivity
  have hAupper :
      1 - (1 + Q)⁻¹ ≤ (L / (1 + L)) • (1 : Matrix n n ℝ) := by
    calc
      1 - (1 + Q)⁻¹ ≤
          1 - (1 / (1 + L)) • (1 : Matrix n n ℝ) :=
        sub_le_sub_left hClower 1
      _ = (L / (1 + L)) • (1 : Matrix n n ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp
          field_simp
          ring
        · simp [hij]
  exact ⟨hA0, hAupper,
    sq_le_scalar_sq_one_of_nonneg_le
      (1 - (1 + Q)⁻¹) (L / (1 + L)) hA0 hAlpha hAupper⟩

/-- Diagonal matrix whose entries are the reciprocals of the diagonal of
`C`; this is the manuscript's `Δ_C^{-1}`. -/
def inverseDiagonal {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ (C i i)⁻¹)

/-- The diagonal estimate `C_ii ≥ 1/2` implies
`0 ≼ Δ_C^{-1} ≼ 2I`. -/
theorem inverseDiagonal_nonneg_le_two
    {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (hdiag : ∀ i, (1 / 2 : ℝ) ≤ C i i) :
    (0 : Matrix n n ℝ) ≤ inverseDiagonal C ∧
      inverseDiagonal C ≤ (2 : ℝ) • (1 : Matrix n n ℝ) := by
  have hcpos : ∀ i, 0 < C i i := fun i ↦
    lt_of_lt_of_le (by norm_num) (hdiag i)
  constructor
  · exact (Matrix.PosSemidef.diagonal (fun i ↦ inv_nonneg.mpr (hcpos i).le)).nonneg
  · rw [Matrix.le_iff]
    have hentries : ∀ i, 0 ≤ (2 : ℝ) - (C i i)⁻¹ := by
      intro i
      exact sub_nonneg.mpr (inv_le_two_of_half_le (hdiag i))
    have hpsd := Matrix.PosSemidef.diagonal
      (show (0 : n → ℝ) ≤ fun i ↦ (2 : ℝ) - (C i i)⁻¹ from hentries)
    have heq : (2 : ℝ) • (1 : Matrix n n ℝ) - inverseDiagonal C =
        Matrix.diagonal (fun i ↦ (2 : ℝ) - (C i i)⁻¹) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [inverseDiagonal]
      · simp [inverseDiagonal, hij]
    rw [heq]
    exact hpsd

/-- Convert a matrix square bound into the vector operator bound used by
`scaled_congruence_le_one`. -/
theorem mulVec_normSq_le_of_sq_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (alpha : ℝ) (hA : Aᵀ = A)
    (hsq : A * A ≤ alpha ^ 2 • (1 : Matrix n n ℝ)) :
    ∀ x : n → ℝ,
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ alpha ^ 2 * (x ⬝ᵥ x) := by
  intro x
  have hq := (quadraticLE_iff_matrix_le_of_symmetric
    (A := A * A) (B := alpha ^ 2 • (1 : Matrix n n ℝ))
    (by simp [Matrix.transpose_mul, hA]) (by simp)).mpr hsq x
  calc
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) :=
      (Matrix.dotProduct_transpose_mulVec A x (A *ᵥ x)).symm
    _ = x ⬝ᵥ ((A * A) *ᵥ x) := by rw [hA, Matrix.mulVec_mulVec]
    _ ≤ x ⬝ᵥ ((alpha ^ 2 • (1 : Matrix n n ℝ)) *ᵥ x) := hq
    _ = alpha ^ 2 * (x ⬝ᵥ x) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]

end

end MergedRpcdAudit
