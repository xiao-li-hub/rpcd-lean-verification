import Mathlib
import MergedRpcdAudit.UpperBoundAlgebra

/-!
# Permutation-indexed inverse Gauss--Seidel averaging

This module develops the concrete finite-permutation object used in the
RPCD one-epoch upper bound.  It formalizes the ordered triangular factor,
its invertibility, the exact first-coordinate decomposition of the uniform
finite average, and the block algebra used by the induction.
-/

namespace MergedRpcdAudit

open Matrix BigOperators

noncomputable section

/-- The lower triangular factor of `Q` in the coordinate order listed by
`sigma`; rows and columns here are positions in that order. -/
def orderedLower {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if j ≤ i then Q (sigma i) (sigma j) else 0

/-- The inverse Gram matrix returned to the original coordinate labels. -/
def inverseGram {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex sigma sigma
    ((orderedLower Q sigma)⁻¹ᵀ * (orderedLower Q sigma)⁻¹)

/-- Uniform finite average over all coordinate orders. -/
def averagedInverseGram {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
    ∑ sigma : Equiv.Perm (Fin n), inverseGram Q sigma

theorem orderedLower_isLowerTriangular {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n)) :
    (orderedLower Q sigma).IsLowerTriangular := by
  intro i j hij
  exact if_neg (not_le_of_gt hij)

@[simp]
theorem orderedLower_diag {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) (i : Fin n) :
    orderedLower Q sigma i i = 1 := by
  simp [orderedLower, hdiag]

/-- The manuscript identity `L_sigma + L_sigma^T = Q_sigma + I`, in
the coordinate positions of the order `sigma`. -/
theorem orderedLower_add_transpose {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    orderedLower Q sigma + (orderedLower Q sigma)ᵀ =
      Matrix.reindex sigma.symm sigma.symm Q + 1 := by
  ext i j
  have hsymm (a b : Fin n) : Q b a = Q a b := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hQ
    simpa using h
  rcases lt_trichotomy i j with hij | hij | hij
  · have hne : i ≠ j := ne_of_lt hij
    simp [orderedLower, Matrix.reindex_apply, not_le_of_gt hij,
      le_of_lt hij, hne, hsymm]
  · subst j
    simp [orderedLower, Matrix.reindex_apply, hdiag]
  · have hne : i ≠ j := ne_of_gt hij
    simp [orderedLower, Matrix.reindex_apply, not_le_of_gt hij,
      le_of_lt hij, hne]

theorem orderedLower_det {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    (orderedLower Q sigma).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (orderedLower_isLowerTriangular Q sigma)]
  simp [orderedLower_diag Q sigma hdiag]

theorem orderedLower_isUnit {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    IsUnit (orderedLower Q sigma) := by
  rw [Matrix.isUnit_iff_isUnit_det, orderedLower_det Q sigma hdiag]
  exact isUnit_one

theorem orderedLower_inv_mul {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (sigma : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    (orderedLower Q sigma)⁻¹ * orderedLower Q sigma = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [orderedLower_det Q sigma hdiag]
  exact isUnit_one

/-- Exact decomposition of a sum over all `(n+1)!` orders by the first
coordinate and the residual `n!` order.  This is the finite-space version
of conditioning on `sigma_1`. -/
theorem sum_permutations_by_first {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Equiv.Perm (Fin (n + 1)) → A) :
    ∑ sigma, f sigma =
      ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
        f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]

/-- The first entry of the order reconstructed from `(p,e)` is `p`. -/
@[simp]
theorem decomposed_order_first {n : ℕ} (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, e) 0 = p := by
  exact Equiv.Perm.decomposeFin_symm_apply_zero p e

/-- The residual coordinates in the `decomposeFin` parameterization. -/
def tailCoordinate {n : ℕ} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  Equiv.swap 0 p i.succ

@[simp]
theorem decomposed_order_tail {n : ℕ} (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    Equiv.Perm.decomposeFin.symm (p, e) i.succ = tailCoordinate p (e i) := by
  exact Equiv.Perm.decomposeFin_symm_apply_succ e p i

/-- The principal submatrix after deleting the first coordinate `p`, using
the concrete residual labeling supplied by `decomposeFin`. -/
def deletePrincipal {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Q.submatrix (tailCoordinate p) (tailCoordinate p)

theorem tailCoordinate_injective {n : ℕ} (p : Fin (n + 1)) :
    Function.Injective (tailCoordinate p) := by
  exact (Equiv.swap 0 p).injective.comp (Fin.succ_injective n)

theorem deletePrincipal_symmetric {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hQ : Qᵀ = Q) :
    (deletePrincipal Q p)ᵀ = deletePrincipal Q p := by
  ext i j
  have h := congrArg
    (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
      M (tailCoordinate p j) (tailCoordinate p i)) hQ
  simpa [deletePrincipal] using h.symm

theorem deletePrincipal_unitDiagonal {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hdiag : ∀ i, Q i i = 1) :
    ∀ i, deletePrincipal Q p i i = 1 := by
  intro i
  exact hdiag _

@[simp]
theorem orderedLower_decomposed_zero_zero {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    orderedLower Q (Equiv.Perm.decomposeFin.symm (p, e)) 0 0 = 1 := by
  simp [orderedLower, hdiag]

@[simp]
theorem orderedLower_decomposed_zero_succ {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    orderedLower Q (Equiv.Perm.decomposeFin.symm (p, e)) 0 j.succ = 0 := by
  simp [orderedLower]

@[simp]
theorem orderedLower_decomposed_succ_zero {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    orderedLower Q (Equiv.Perm.decomposeFin.symm (p, e)) i.succ 0 =
      Q (tailCoordinate p (e i)) p := by
  simp [orderedLower, tailCoordinate]

@[simp]
theorem orderedLower_decomposed_succ_succ {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    orderedLower Q (Equiv.Perm.decomposeFin.symm (p, e)) i.succ j.succ =
      orderedLower (deletePrincipal Q p) e i j := by
  simp [orderedLower, deletePrincipal, tailCoordinate]

/-- A column matrix, used to state the conditioned block factor without
coercion-heavy vector notation. -/
def columnMatrix {n : ℕ} (q : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  fun i _ ↦ q i

/-- Generic lower block-triangular factor `[1 0; q L]`. -/
def lowerBlock {n : ℕ} (q : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 (columnMatrix q) L

/-- Reindex `Fin (n+1)` as the first position followed by its `n`-element
tail. -/
def firstRestEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr i => i.succ
  invFun := Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr i)
  left_inv x := by
    rcases x with i | i
    · fin_cases i
      rfl
    · rfl
  right_inv x := by
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> rfl

@[simp] theorem firstRestEquiv_inl (n : ℕ) (i : Fin 1) :
    firstRestEquiv n (Sum.inl i) = 0 := by
  fin_cases i
  rfl

@[simp] theorem firstRestEquiv_inr (n : ℕ) (i : Fin n) :
    firstRestEquiv n (Sum.inr i) = i.succ := rfl

@[simp] theorem firstRestEquiv_symm_zero (n : ℕ) :
    (firstRestEquiv n).symm 0 = Sum.inl 0 := rfl

@[simp] theorem firstRestEquiv_symm_succ (n : ℕ) (i : Fin n) :
    (firstRestEquiv n).symm i.succ = Sum.inr i := rfl

/-- The concrete position matrix for an order with first coordinate `p` is
exactly the lower block factor formed from the deleted principal matrix. -/
theorem orderedLower_decomposed_block {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    Matrix.reindex (firstRestEquiv n).symm (firstRestEquiv n).symm
      (orderedLower Q (Equiv.Perm.decomposeFin.symm (p, e))) =
    lowerBlock (fun i ↦ Q (tailCoordinate p (e i)) p)
      (orderedLower (deletePrincipal Q p) e) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    simp [lowerBlock, Matrix.reindex_apply,
      orderedLower_decomposed_zero_zero Q p e hdiag]
  · fin_cases i
    simp [lowerBlock, Matrix.reindex_apply]
  · fin_cases j
    simp [lowerBlock, Matrix.reindex_apply, columnMatrix]
  · simp [lowerBlock, Matrix.reindex_apply]

/-- Exact inverse of the generic conditioned lower block. -/
theorem lowerBlock_inverse {n : ℕ} (q : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L) :
    (lowerBlock q L)⁻¹ =
      Matrix.fromBlocks 1 0 (-(L⁻¹ * columnMatrix q)) L⁻¹ := by
  have hiff : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) ↔ IsUnit L :=
    iff_of_true isUnit_one hL
  simpa [lowerBlock] using
    (Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (columnMatrix q) L hiff)

/-- Projector onto the first block coordinate. -/
def firstProjector {n : ℕ} :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 0

/-- The manuscript matrix `G=[-q^T; I]`. -/
def extensionMatrix {n : ℕ} (q : Fin n → ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows (-(columnMatrix q)ᵀ) 1

/-- Block expansion of the inverse Gram matrix. -/
theorem lowerBlock_inverseGram_blocks {n : ℕ} (q : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L) :
    (lowerBlock q L)⁻¹ᵀ * (lowerBlock q L)⁻¹ =
      let C := -(L⁻¹ * columnMatrix q)
      Matrix.fromBlocks
        (1 + Cᵀ * C) (Cᵀ * L⁻¹)
        (L⁻¹ᵀ * C) (L⁻¹ᵀ * L⁻¹) := by
  rw [lowerBlock_inverse q L hL]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one,
    Matrix.mul_zero, zero_add]

/-- Exact conditioned identity
`L^{-T}L^{-1}=e_1e_1^T+G(L_tail^{-T}L_tail^{-1})G^T`. -/
theorem lowerBlock_inverseGram {n : ℕ} (q : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L) :
    (lowerBlock q L)⁻¹ᵀ * (lowerBlock q L)⁻¹ =
      firstProjector + extensionMatrix q * (L⁻¹ᵀ * L⁻¹) *
        (extensionMatrix q)ᵀ := by
  rw [lowerBlock_inverseGram_blocks q L hL]
  let A : Matrix (Fin 1) (Fin n) ℝ := -(columnMatrix q)ᵀ
  let H : Matrix (Fin n) (Fin n) ℝ := L⁻¹ᵀ * L⁻¹
  change Matrix.fromBlocks
      (1 + (-(L⁻¹ * columnMatrix q))ᵀ * (-(L⁻¹ * columnMatrix q)))
      ((-(L⁻¹ * columnMatrix q))ᵀ * L⁻¹)
      (L⁻¹ᵀ * (-(L⁻¹ * columnMatrix q))) H =
    firstProjector + Matrix.fromRows A 1 * H * (Matrix.fromRows A 1)ᵀ
  unfold firstProjector
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  simp only [Matrix.one_mul, zero_add]
  congr 1 <;> simp [A, H, Matrix.mul_assoc]

/-- Reindexing by a simultaneous row/column equivalence commutes with the
nonsingular inverse of an invertible matrix. -/
theorem reindex_nonsingInverse {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (e : m ≃ n)
    (hdet : IsUnit A.det) :
    Matrix.reindex e e A⁻¹ = (Matrix.reindex e e A)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  have h := congrArg (Matrix.reindexRingEquiv ℝ e)
    (Matrix.nonsing_inv_mul A hdet)
  simpa using h

/-- Reindexing commutes with the inverse-Gram construction. -/
theorem reindex_inverseGram {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (e : m ≃ n)
    (hdet : IsUnit A.det) :
    Matrix.reindex e e (A⁻¹ᵀ * A⁻¹) =
      (Matrix.reindex e e A)⁻¹ᵀ * (Matrix.reindex e e A)⁻¹ := by
  change (A⁻¹ᵀ * A⁻¹).submatrix e.symm e.symm = _
  rw [← Matrix.submatrix_mul_equiv A⁻¹ᵀ A⁻¹ e.symm e.symm e.symm,
    ← Matrix.transpose_submatrix]
  change (Matrix.reindex e e A⁻¹)ᵀ * Matrix.reindex e e A⁻¹ = _
  rw [reindex_nonsingInverse A e hdet]

/-- Relabel only the tail block by the residual permutation. -/
def blockTailRelabel {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin 1 ⊕ Fin n) :=
  Equiv.sumCongr (Equiv.refl (Fin 1)) e

@[simp]
theorem blockTailRelabel_inl {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin 1) :
    blockTailRelabel e (Sum.inl i) = Sum.inl i := rfl

@[simp]
theorem blockTailRelabel_inr {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    blockTailRelabel e (Sum.inr i) = Sum.inr (e i) := rfl

theorem reindex_firstProjector {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Matrix.reindex (blockTailRelabel e) (blockTailRelabel e)
      (firstProjector : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) =
      firstProjector := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [firstProjector, Matrix.reindex_apply, blockTailRelabel]

theorem reindex_extensionMatrix {n : ℕ} (q : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    Matrix.reindex (blockTailRelabel e) e (extensionMatrix (q ∘ e)) =
      extensionMatrix q := by
  ext i j
  rcases i with i | i
  · fin_cases i
    simp [extensionMatrix, columnMatrix, Matrix.reindex_apply,
      blockTailRelabel, Function.comp_def]
  · by_cases h : i = j
    · subst j
      simp [extensionMatrix, Matrix.reindex_apply, blockTailRelabel]
    · have he : e.symm i ≠ e.symm j := e.symm.injective.ne h
      simp [extensionMatrix, Matrix.reindex_apply, blockTailRelabel, h, he]

theorem reindex_mul_equiv {m n p m' n' p' : Type*}
    [Fintype n] [Fintype n']
    (M : Matrix m n ℝ) (N : Matrix n p ℝ)
    (em : m ≃ m') (en : n ≃ n') (ep : p ≃ p') :
    Matrix.reindex em ep (M * N) =
      Matrix.reindex em en M * Matrix.reindex en ep N := by
  exact (Matrix.submatrix_mul_equiv M N em.symm en.symm ep.symm).symm

theorem reindex_add_equiv {m n m' n' : Type*}
    (A B : Matrix m n ℝ) (em : m ≃ m') (en : n ≃ n') :
    Matrix.reindex em en (A + B) =
      Matrix.reindex em en A + Matrix.reindex em en B := rfl

/-- Applying two successive reindexings is the same as reindexing by the
composite equivalences. -/
theorem reindex_reindex {m n m' n' m'' n'' : Type*}
    (A : Matrix m n ℝ) (em : m ≃ m') (en : n ≃ n')
    (em' : m' ≃ m'') (en' : n' ≃ n'') :
    Matrix.reindex em' en' (Matrix.reindex em en A) =
      Matrix.reindex (em.trans em') (en.trans en') A := by
  exact congrArg (fun e : Matrix m n ℝ ≃ Matrix m'' n'' ℝ ↦ e A)
    (Matrix.reindex_trans em en em' en')

/-- Relabeling the residual positions converts the conditioned identity to
the fixed deleted-coordinate labeling, so that the common `G` factors out
of the residual permutation average. -/
theorem relabel_conditioned_inverseGram {n : ℕ} (q : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex (blockTailRelabel e) (blockTailRelabel e)
      (firstProjector + extensionMatrix (q ∘ e) * H *
        (extensionMatrix (q ∘ e))ᵀ) =
      firstProjector + extensionMatrix q * (Matrix.reindex e e H) *
        (extensionMatrix q)ᵀ := by
  rw [reindex_add_equiv, reindex_firstProjector]
  rw [reindex_mul_equiv
    (extensionMatrix (q ∘ e) * H) (extensionMatrix (q ∘ e))ᵀ
    (blockTailRelabel e) e (blockTailRelabel e)]
  rw [reindex_mul_equiv
    (extensionMatrix (q ∘ e)) H (blockTailRelabel e) e e]
  rw [← Matrix.transpose_reindex, reindex_extensionMatrix]

/-- The inverse Gram matrix for an order conditioned to start with `p`,
expressed in the block labeling `p ⊕ (coordinates other than p)`. -/
def conditionedInverseGram {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  let sigma := Equiv.Perm.decomposeFin.symm (p, e)
  let L := orderedLower Q sigma
  Matrix.reindex (blockTailRelabel e) (blockTailRelabel e)
    (Matrix.reindex (firstRestEquiv n).symm (firstRestEquiv n).symm
      (L⁻¹ᵀ * L⁻¹))

/-- Exact first-coordinate conditional Gram identity with the residual
inverse Gram returned to the fixed deleted-coordinate labels. -/
theorem conditionedInverseGram_exact {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (hdiag : ∀ i, Q i i = 1) :
    conditionedInverseGram Q p e =
      firstProjector +
        extensionMatrix (fun i ↦ Q (tailCoordinate p i) p) *
          inverseGram (deletePrincipal Q p) e *
        (extensionMatrix (fun i ↦ Q (tailCoordinate p i) p))ᵀ := by
  let sigma := Equiv.Perm.decomposeFin.symm (p, e)
  let Ltail := orderedLower (deletePrincipal Q p) e
  have hdet : IsUnit (orderedLower Q sigma).det := by
    rw [orderedLower_det Q sigma hdiag]
    exact isUnit_one
  have htail : IsUnit Ltail := by
    exact orderedLower_isUnit (deletePrincipal Q p) e
      (deletePrincipal_unitDiagonal Q p hdiag)
  unfold conditionedInverseGram
  dsimp only
  rw [reindex_inverseGram (orderedLower Q sigma) (firstRestEquiv n).symm hdet]
  rw [orderedLower_decomposed_block Q p e hdiag]
  change Matrix.reindex (blockTailRelabel e) (blockTailRelabel e)
      ((lowerBlock (fun i ↦ Q (tailCoordinate p (e i)) p) Ltail)⁻¹ᵀ *
        (lowerBlock (fun i ↦ Q (tailCoordinate p (e i)) p) Ltail)⁻¹) = _
  rw [lowerBlock_inverseGram _ Ltail htail]
  simpa [Function.comp_def, inverseGram, Ltail] using
    relabel_conditioned_inverseGram
      (fun i ↦ Q (tailCoordinate p i) p) e (Ltail⁻¹ᵀ * Ltail⁻¹)

/-- Finite uniform averaging commutes with a fixed affine congruence. -/
theorem uniform_average_fixed_congruence
    {ι m n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n]
    (P : Matrix m m ℝ) (G : Matrix m n ℝ)
    (H : ι → Matrix n n ℝ) :
    ((Fintype.card ι : ℝ)⁻¹) •
        Finset.univ.sum (fun i : ι ↦ P + G * H i * Gᵀ) =
      P + G * (((Fintype.card ι : ℝ)⁻¹) •
        Finset.univ.sum (fun i : ι ↦ H i)) * Gᵀ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const]
  rw [← Matrix.sum_mul Finset.univ (fun i : ι ↦ G * H i) Gᵀ]
  rw [← Matrix.mul_sum Finset.univ H G]
  rw [smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Finset.card_univ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]

/-- Uniform conditional average over the residual order. -/
def conditionedAverage {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1)) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
    ∑ e : Equiv.Perm (Fin n), conditionedInverseGram Q p e

/-- Exact finite first-coordinate conditional expectation identity from the
manuscript: `E[L^{-T}L^{-1} | first=p] = e_p e_p^T + G_p B(Q_p)G_p^T`. -/
theorem conditionedAverage_exact {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (hdiag : ∀ i, Q i i = 1) :
    conditionedAverage Q p =
      firstProjector +
        extensionMatrix (fun i ↦ Q (tailCoordinate p i) p) *
          averagedInverseGram (deletePrincipal Q p) *
        (extensionMatrix (fun i ↦ Q (tailCoordinate p i) p))ᵀ := by
  unfold conditionedAverage averagedInverseGram
  simp_rw [conditionedInverseGram_exact Q p _ hdiag]
  exact uniform_average_fixed_congruence
    (firstProjector : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ)
    (extensionMatrix (fun i ↦ Q (tailCoordinate p i) p))
    (fun e : Equiv.Perm (Fin n) ↦ inverseGram (deletePrincipal Q p) e)

/-- Return the conditioned block labeling to the original coordinates. -/
def firstDeletedEquiv {n : ℕ} (p : Fin (n + 1)) :
    Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (firstRestEquiv n).trans (Equiv.swap 0 p)

@[simp]
theorem firstDeletedEquiv_inl {n : ℕ} (p : Fin (n + 1)) (i : Fin 1) :
    firstDeletedEquiv p (Sum.inl i) = p := by
  fin_cases i
  simp [firstDeletedEquiv]

@[simp]
theorem firstDeletedEquiv_inr {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    firstDeletedEquiv p (Sum.inr i) = tailCoordinate p i := by
  simp [firstDeletedEquiv, tailCoordinate]

theorem decomposed_order_factorization {n : ℕ} (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) :
    (firstRestEquiv n).symm.trans
        ((blockTailRelabel e).trans (firstDeletedEquiv p)) =
      Equiv.Perm.decomposeFin.symm (p, e) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [firstDeletedEquiv, blockTailRelabel]
  · simp [firstDeletedEquiv, blockTailRelabel]

/-- The conditioned block object is exactly the corresponding summand of
the global permutation average after returning to original labels. -/
theorem conditionedInverseGram_return_original {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
      (conditionedInverseGram Q p e) =
      inverseGram Q (Equiv.Perm.decomposeFin.symm (p, e)) := by
  unfold conditionedInverseGram inverseGram
  dsimp only
  rw [reindex_reindex, reindex_reindex]
  rw [decomposed_order_factorization]

/-- Unnormalized law of total expectation: summing first over the residual
order and then over the first coordinate enumerates every global order once. -/
theorem inverseGram_sum_by_first {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∑ sigma : Equiv.Perm (Fin (n + 1)), inverseGram Q sigma =
      ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
        Matrix.reindex (firstDeletedEquiv p) (firstDeletedEquiv p)
          (conditionedInverseGram Q p e) := by
  rw [sum_permutations_by_first]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro e _
  exact (conditionedInverseGram_return_original Q p e).symm

/-! ## Quadratic-form order interface for the induction -/

/-- Adding the same quadratic form to both sides preserves quadratic-form
order.  No symmetry hypothesis is needed for this elementary implication. -/
theorem quadraticLE_add_same {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (P : Matrix m m ℝ)
    (hAB : QuadraticLE A B) : QuadraticLE (P + A) (P + B) := by
  intro x
  have h := hAB x
  simp only [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Nonnegative scalar multiplication preserves quadratic-form order. -/
theorem quadraticLE_smul {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hAB : QuadraticLE A B) : QuadraticLE (a • A) (a • B) := by
  intro x
  have h := mul_le_mul_of_nonneg_left (hAB x) ha
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h

/-- Finite sums preserve quadratic-form order term by term. -/
theorem quadraticLE_finset_sum {ι m : Type*} [Fintype m]
    (s : Finset ι) (A B : ι → Matrix m m ℝ)
    (hAB : ∀ i ∈ s, QuadraticLE (A i) (B i)) :
    QuadraticLE (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro x
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_le_sum fun i hi ↦ hAB i hi x

/-- The exact conditioned identity transports the induction hypothesis on
the deleted principal subproblem through the fixed extension matrix. -/
theorem conditionedAverage_lower_of_tail {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1))
    (Ctail : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (hdiag : ∀ i, Q i i = 1)
    (hTail : QuadraticLE (gamma • Ctail)
      (averagedInverseGram (deletePrincipal Q p))) :
    QuadraticLE
      (firstProjector +
        extensionMatrix (fun i ↦ Q (tailCoordinate p i) p) *
          (gamma • Ctail) *
        (extensionMatrix (fun i ↦ Q (tailCoordinate p i) p))ᵀ)
      (conditionedAverage Q p) := by
  let G := extensionMatrix (fun i ↦ Q (tailCoordinate p i) p)
  have hG := quadraticLE_congruence hTail Gᵀ
  have hG' : QuadraticLE (G * (gamma • Ctail) * Gᵀ)
      (G * averagedInverseGram (deletePrincipal Q p) * Gᵀ) := by
    simpa [G] using hG
  rw [conditionedAverage_exact Q p hdiag]
  exact quadraticLE_add_same firstProjector hG'

/-- Abstract final averaging step in the inverse--Gauss--Seidel induction.
This isolates the remaining leave-one-coordinate identity and PSD remainder:
once the conditional lower bounds average to `gamma • C + R` and `R` is
positive semidefinite, the desired global lower bound follows. -/
theorem inverseGS_induction_finish {m : Type*} [Fintype m]
    (B C R : Matrix m m ℝ) (gamma : ℝ)
    (hdecomp : B = gamma • C + R)
    (hR : QuadraticLE 0 R) :
    QuadraticLE (gamma • C) B := by
  intro x
  rw [hdecomp, Matrix.add_mulVec, dotProduct_add]
  have h := hR x
  simp only [Matrix.zero_mulVec, dotProduct_zero] at h
  linarith

end

end MergedRpcdAudit
