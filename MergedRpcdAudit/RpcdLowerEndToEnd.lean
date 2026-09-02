import Mathlib
import MergedRpcdAudit.CovarianceAlgebra
import MergedRpcdAudit.EquicorrelationFull
import MergedRpcdAudit.MinimaxBridges
import MergedRpcdAudit.EquicorrelationAsymptotics
import MergedRpcdAudit.FiniteIsotropicInitialization

/-!
# End-to-end bridges for the RPCD equicorrelation lower bound

This module formalizes the finite canonical sweep and the scalar limiting
arguments used by the worst-case lower-bound construction.  Expectations are
represented by exact finite sums.
-/

namespace MergedRpcdAudit

open Matrix BigOperators Filter Topology

noncomputable section

/-! ## The actual canonical sweep -/

/-- Execute the coordinates `0,...,k-1`.  The fallback branch makes the
definition total; all mathematical uses below have `k <= n`. -/
def equiCanonicalPartial {n : ℕ} (μ : ℝ) (x : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x
  | k + 1 =>
      if hk : k < n then
        equiUpdate μ ⟨k, hk⟩ (equiCanonicalPartial μ x k)
      else
        equiCanonicalPartial μ x k

@[simp] theorem equiCanonicalPartial_zero {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) :
    equiCanonicalPartial μ x 0 = x := rfl

theorem equiCanonicalPartial_succ {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k < n) :
    equiCanonicalPartial μ x (k + 1) =
      equiUpdate μ ⟨k, hk⟩ (equiCanonicalPartial μ x k) := by
  simp [equiCanonicalPartial, hk]

theorem equiSweep_append {n : ℕ} (μ : ℝ)
    (l₁ l₂ : List (Fin n)) (x : Fin n → ℝ) :
    equiSweep μ (l₁ ++ l₂) x = equiSweep μ l₂ (equiSweep μ l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons i l ih =>
      simp only [List.cons_append, equiSweep]
      exact ih (equiUpdate μ i x)

/-- The recursive execution agrees with the prefix of `List.finRange`. -/
theorem equiSweep_take_finRange {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k ≤ n) :
    equiSweep μ ((List.finRange n).take k) x =
      equiCanonicalPartial μ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [List.take_add_one]
      have hget : (List.finRange n)[k]? = some ⟨k, hkn⟩ := by
        apply List.getElem?_eq_some_iff.mpr
        refine ⟨?_, ?_⟩
        · simpa
        · apply Fin.ext
          simp
      rw [hget]
      simp only [Option.toList_some, equiSweep_append, equiSweep]
      rw [ih (Nat.le_of_lt hkn), equiCanonicalPartial_succ μ x hkn]

/-- The canonical list sweep is the total recursive canonical sweep. -/
theorem equiSweep_finRange {n : ℕ} (μ : ℝ) (x : Fin n → ℝ) :
    equiSweep μ (List.finRange n) x = equiCanonicalPartial μ x n := by
  have htake : (List.finRange n).take n = List.finRange n := by
    simpa using (@List.take_length (Fin n) (List.finRange n))
  rw [← htake]
  exact equiSweep_take_finRange μ x (le_refl n)

theorem equiVecSum_update {n : ℕ} (x : Fin n → ℝ)
    (i : Fin n) (b : ℝ) :
    equiVecSum (Function.update x i b) = equiVecSum x - x i + b := by
  classical
  unfold equiVecSum
  have hu := Finset.sum_update_of_mem (Finset.mem_univ i) x b
  have he := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase] at hu
  rw [hu]
  rw [← he]
  linarith

theorem equiVecSum_equiUpdate {n : ℕ} (μ : ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    equiVecSum (equiUpdate μ i x) = μ * (equiVecSum x - x i) := by
  rw [equiUpdate, equiVecSum_update]
  ring

/-- Weighted contribution of the coordinates already visited before step
`k`. -/
def equiRemovedPrefix {n : ℕ} (μ : ℝ) (x : Fin n → ℝ)
    (k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ.filter (fun j : Fin n => j.val < k)),
    μ ^ (k - j.val) * x j

/-- Closed value written into coordinate `i` by the canonical sweep. -/
def equiClosedValue {n : ℕ} (μ : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (1 - μ) *
    (x i - μ ^ i.val * equiVecSum x +
      equiRemovedPrefix μ x i.val)

theorem equiRemovedPrefix_zero {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (h0 : 0 ≤ n) :
    equiRemovedPrefix μ x 0 = 0 := by
  simp [equiRemovedPrefix]

theorem equiRemovedPrefix_succ {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k < n) :
    equiRemovedPrefix μ x (k + 1) =
      μ * equiRemovedPrefix μ x k + μ * x ⟨k, hk⟩ := by
  classical
  let ik : Fin n := ⟨k, hk⟩
  have hsets :
      Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
        insert ik (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hj
      by_cases heq : j.val = k
      · left
        apply Fin.ext
        exact heq
      · right
        omega
    · rintro (hji | hj)
      · subst j
        simp [ik]
      · omega
  unfold equiRemovedPrefix
  have hnot : ik ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by
    simp [ik]
  rw [hsets, Finset.sum_insert hnot]
  have hterm :
      μ ^ (k + 1 - ik.val) * x ik = μ * x ⟨k, hk⟩ := by
    simp [ik]
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          μ ^ (k + 1 - j.val) * x j) =
        μ * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          μ ^ (k - j.val) * x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j.val < k := by simpa using hj
    rw [show k + 1 - j.val = (k - j.val) + 1 by omega, pow_succ']
    ring
  rw [hterm, hsum]
  ring

/-- Coordinates not yet visited by a canonical prefix are unchanged. -/
theorem equiCanonicalPartial_eq_of_le {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k ≤ n) (i : Fin n) (hki : k ≤ i.val) :
    equiCanonicalPartial μ x k i = x i := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [equiCanonicalPartial_succ μ x hkn]
      have hne : i ≠ ⟨k, hkn⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      rw [equiUpdate]
      simp [hne, ih hkn.le (Nat.le_trans (Nat.le_succ k) hki)]

theorem equiCanonicalPartial_sum {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k ≤ n) :
    equiVecSum (equiCanonicalPartial μ x k) =
      μ ^ k * equiVecSum x - equiRemovedPrefix μ x k := by
  induction k with
  | zero => simp [equiRemovedPrefix_zero]
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [equiCanonicalPartial_succ μ x hkn,
        equiVecSum_equiUpdate, ih hkn.le]
      have hcoord : equiCanonicalPartial μ x k ⟨k, hkn⟩ = x ⟨k, hkn⟩ := by
        exact equiCanonicalPartial_eq_of_le μ x hkn.le ⟨k, hkn⟩ (le_refl k)
      rw [hcoord, equiRemovedPrefix_succ μ x hkn, pow_succ']
      ring

/-- Every coordinate already visited by a canonical prefix has its final
closed-form value. -/
theorem equiCanonicalPartial_eq_closed_of_lt {n k : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (hk : k ≤ n) (i : Fin n) (hik : i.val < k) :
    equiCanonicalPartial μ x k i = equiClosedValue μ x i := by
  induction k with
  | zero => omega
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [equiCanonicalPartial_succ μ x hkn]
      by_cases hieq : i = ⟨k, hkn⟩
      · subst i
        have hcoord :
            equiCanonicalPartial μ x k ⟨k, hkn⟩ = x ⟨k, hkn⟩ :=
          equiCanonicalPartial_eq_of_le μ x hkn.le ⟨k, hkn⟩ (le_refl k)
        simp only [equiUpdate]
        rw [Function.update_self]
        rw [equiCanonicalPartial_sum μ x hkn.le, hcoord]
        simp only [equiClosedValue]
        ring
      · have hlt : i.val < k := by
          have hneval : i.val ≠ k := by
            intro hval
            apply hieq
            apply Fin.ext
            exact hval
          omega
        simp only [equiUpdate]
        rw [Function.update_of_ne hieq]
        exact ih hkn.le hlt

theorem equiCanonicalPartial_full {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    equiCanonicalPartial μ x n i = equiClosedValue μ x i := by
  exact equiCanonicalPartial_eq_closed_of_lt μ x (le_refl n) i i.isLt

theorem equiSweep_finRange_closed {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    equiSweep μ (List.finRange n) x i = equiClosedValue μ x i := by
  rw [equiSweep_finRange]
  exact equiCanonicalPartial_full μ x i

def equiLowerSet {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val ≤ i.val)

def equiStrictLowerSet {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val < i.val)

theorem equiLowerSet_eq_insert {n : ℕ} (i : Fin n) :
    equiLowerSet i = insert i (equiStrictLowerSet i) := by
  classical
  ext j
  simp only [equiLowerSet, equiStrictLowerSet, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hji
    by_cases hval : j.val = i.val
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (lt_of_le_of_ne hji hval)
  · rintro (rfl | hji)
    · exact le_rfl
    · exact hji.le

theorem equiLowerWeightedSum {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ equiLowerSet i, μ ^ (i.val - j.val) * x j) =
      x i + equiRemovedPrefix μ x i.val := by
  classical
  rw [equiLowerSet_eq_insert, Finset.sum_insert]
  · simp [equiRemovedPrefix, equiStrictLowerSet]
  · simp [equiStrictLowerSet]

/-- The paper's closed-form matrix acts exactly as the closed coordinate
formula obtained from recursively executing the canonical sweep. -/
theorem equiT_mulVec_closed {n : ℕ} (μ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (equiT μ *ᵥ x) i = equiClosedValue μ x i := by
  classical
  let lo : Finset (Fin n) := equiLowerSet i
  let hi : Finset (Fin n) :=
    Finset.univ.filter (fun j => ¬j.val ≤ i.val)
  have hsplitT :
      (∑ j, equiT μ i j * x j) =
        (∑ j ∈ lo, equiT μ i j * x j) +
          ∑ j ∈ hi, equiT μ i j * x j := by
    simpa [lo, hi, equiLowerSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n => j.val ≤ i.val) (fun j => equiT μ i j * x j)).symm
  have hsplitX :
      (∑ j ∈ lo, x j) + (∑ j ∈ hi, x j) = equiVecSum x := by
    simpa [lo, hi, equiLowerSet, equiVecSum] using
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n => j.val ≤ i.val) x
  have hlo :
      (∑ j ∈ lo, equiT μ i j * x j) =
        (1 - μ) * (∑ j ∈ lo, μ ^ (i.val - j.val) * x j) -
          (1 - μ) * μ ^ i.val * (∑ j ∈ lo, x j) := by
    calc
      (∑ j ∈ lo, equiT μ i j * x j) =
          ∑ j ∈ lo,
            ((1 - μ) * (μ ^ (i.val - j.val) - μ ^ i.val)) * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≤ i := by
          exact Fin.mk_le_mk.mpr (by simpa [lo, equiLowerSet] using hj)
        rw [equiT_lower μ hji]
      _ = (1 - μ) * (∑ j ∈ lo, μ ^ (i.val - j.val) * x j) -
          (1 - μ) * μ ^ i.val * (∑ j ∈ lo, x j) := by
        calc
          (∑ j ∈ lo,
              ((1 - μ) * (μ ^ (i.val - j.val) - μ ^ i.val)) * x j) =
              (∑ j ∈ lo, (1 - μ) * (μ ^ (i.val - j.val) * x j)) -
                ∑ j ∈ lo, ((1 - μ) * μ ^ i.val) * x j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = (1 - μ) * (∑ j ∈ lo, μ ^ (i.val - j.val) * x j) -
              (1 - μ) * μ ^ i.val * (∑ j ∈ lo, x j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
  have hhi :
      (∑ j ∈ hi, equiT μ i j * x j) =
        -(1 - μ) * μ ^ i.val * (∑ j ∈ hi, x j) := by
    calc
      (∑ j ∈ hi, equiT μ i j * x j) =
          ∑ j ∈ hi, (-(1 - μ) * μ ^ i.val) * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i < j := by
          exact Fin.mk_lt_mk.mpr (by simpa [hi] using hj)
        rw [equiT_upper μ hij]
      _ = -(1 - μ) * μ ^ i.val * (∑ j ∈ hi, x j) := by
        rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [hsplitT, hlo, hhi]
  have hlowerLo :
      (∑ j ∈ lo, μ ^ (i.val - j.val) * x j) =
        x i + equiRemovedPrefix μ x i.val := by
    simpa [lo] using equiLowerWeightedSum μ x i
  rw [hlowerLo]
  unfold equiClosedValue
  rw [← hsplitX]
  ring

/-- Generic-dimensional bridge: the recursively executed identity-order
sweep matrix is exactly the paper's entrywise closed form. -/
theorem equiSweepMatrix_finRange_eq_equiT {n : ℕ} (μ : ℝ) :
    equiSweepMatrix μ (List.finRange n) = equiT μ := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  funext i
  rw [equiSweepMatrix_mulVec, equiSweep_finRange_closed,
    equiT_mulVec_closed]

/-! ## Exact finite covariance statistics -/

def equiExchangeableCovariance {n : ℕ} (α β : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • (1 : Matrix (Fin n) (Fin n) ℝ) +
    β • Matrix.vecMulVec (1 : Fin n → ℝ) (1 : Fin n → ℝ)

def matrixTotal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 : Fin n → ℝ) ⬝ᵥ (X *ᵥ (1 : Fin n → ℝ))

theorem trace_equiT_mul_transpose {n : ℕ} (μ : ℝ) :
    Matrix.trace (equiT (n := n) μ * (equiT (n := n) μ)ᵀ) =
      equiA μ n := by
  unfold Matrix.trace equiA Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

theorem equiNormSq_equiT_ones {n : ℕ} (μ : ℝ) :
    equiNormSq (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ)) = equiB μ n := by
  simp [equiNormSq, equiB, Matrix.mulVec, dotProduct]

theorem equiNormSq_transpose_equiT_ones {n : ℕ} (μ : ℝ) :
    equiNormSq ((equiT (n := n) μ)ᵀ *ᵥ (1 : Fin n → ℝ)) =
      equiC μ n := by
  unfold equiNormSq equiC Matrix.mulVec dotProduct
  simp only [Matrix.transpose_apply, Pi.one_apply, mul_one]

theorem matrixTotal_vecMulVec {n : ℕ} (x : Fin n → ℝ) :
    matrixTotal (Matrix.vecMulVec x x) = (equiVecSum x) ^ 2 := by
  unfold matrixTotal equiVecSum Matrix.mulVec dotProduct Matrix.vecMulVec
  simp only [Pi.one_apply, one_mul, mul_one]
  calc
    (∑ i, ∑ j, x i * x j) = ∑ i, x i * (∑ j, x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = (∑ i, x i) * (∑ j, x j) := by
      rw [Finset.sum_mul]
    _ = (∑ i, x i) ^ 2 := by ring

theorem matrixTotal_equiT_mul_transpose {n : ℕ} (μ : ℝ) :
    matrixTotal (equiT (n := n) μ * (equiT (n := n) μ)ᵀ) =
      equiC μ n := by
  have hadj := Matrix.dotProduct_transpose_mulVec
    (equiT (n := n) μ)
      ((equiT (n := n) μ)ᵀ *ᵥ (1 : Fin n → ℝ))
      (1 : Fin n → ℝ)
  calc
    matrixTotal (equiT (n := n) μ * (equiT (n := n) μ)ᵀ) =
        ((equiT (n := n) μ)ᵀ *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ
          ((equiT (n := n) μ)ᵀ *ᵥ (1 : Fin n → ℝ)) := by
      unfold matrixTotal
      rw [← Matrix.mulVec_mulVec]
      exact hadj.symm
    _ = equiNormSq
        ((equiT (n := n) μ)ᵀ *ᵥ (1 : Fin n → ℝ)) := by
      simp [equiNormSq, dotProduct, pow_two]
    _ = equiC μ n := equiNormSq_transpose_equiT_ones μ

theorem matrixTotal_equiT_ones_outer {n : ℕ} (μ : ℝ) :
    matrixTotal (Matrix.vecMulVec
        (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ))
        (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ))) = equiD μ n := by
  rw [matrixTotal_vecMulVec]
  unfold equiD equiVecSum
  congr 1
  simp [Matrix.mulVec, dotProduct]

/-- Canonical covariance propagation of `αI+β11ᵀ`, written in the two
rank components produced by `T`. -/
def equiCanonicalCovarianceAfter {n : ℕ} (μ α β : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • (equiT μ * (equiT μ)ᵀ) +
    β • Matrix.vecMulVec
      (equiT μ *ᵥ (1 : Fin n → ℝ))
      (equiT μ *ᵥ (1 : Fin n → ℝ))

theorem equiCanonicalCovarianceAfter_eq_mul {n : ℕ} (μ α β : ℝ) :
    equiCanonicalCovarianceAfter (n := n) μ α β =
      equiT μ * equiExchangeableCovariance (n := n) α β *
        (equiT μ)ᵀ := by
  unfold equiCanonicalCovarianceAfter equiExchangeableCovariance
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.mul_one]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem trace_equiCanonicalCovarianceAfter {n : ℕ} (μ α β : ℝ) :
    Matrix.trace (equiCanonicalCovarianceAfter (n := n) μ α β) =
      α * equiA μ n + β * equiB μ n := by
  unfold equiCanonicalCovarianceAfter
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_equiT_mul_transpose]
  rw [Matrix.trace_vecMulVec]
  simp only [smul_eq_mul]
  rw [show (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ)) ⬝ᵥ
      (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ)) =
      equiNormSq (equiT (n := n) μ *ᵥ (1 : Fin n → ℝ)) by
    simp [equiNormSq, dotProduct, pow_two]]
  rw [equiNormSq_equiT_ones]

theorem matrixTotal_add {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal (X + Y) = matrixTotal X + matrixTotal Y := by
  simp [matrixTotal, Matrix.add_mulVec, dotProduct_add]

theorem matrixTotal_smul {n : ℕ} (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal (c • X) = c * matrixTotal X := by
  simp [matrixTotal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem matrixTotal_equiCanonicalCovarianceAfter {n : ℕ}
    (μ α β : ℝ) :
    matrixTotal (equiCanonicalCovarianceAfter (n := n) μ α β) =
      α * equiC μ n + β * equiD μ n := by
  unfold equiCanonicalCovarianceAfter
  rw [matrixTotal_add, matrixTotal_smul, matrixTotal_smul,
    matrixTotal_equiT_mul_transpose, matrixTotal_equiT_ones_outer]

theorem equiPermMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) *
        (equiPermMatrix σ)ᵀ = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, equiPermMatrix_transpose,
    equiPermMatrix_mulVec, equiPermMatrix_mulVec,
    permuteVec_symm_cancel]
  simp

theorem equiPermMatrix_transpose_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        equiPermMatrix σ = 1 := by
  rw [equiPermMatrix_transpose]
  simpa only [equiPermMatrix_transpose, Equiv.symm_symm] using
    equiPermMatrix_mul_transpose σ.symm

theorem equiExchangeableCovariance_conjugacy {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (α β : ℝ) :
    equiPermMatrix σ * equiExchangeableCovariance α β *
        (equiPermMatrix σ)ᵀ =
      equiExchangeableCovariance α β := by
  unfold equiExchangeableCovariance
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  rw [Matrix.mul_one, equiPermMatrix_mul_transpose]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  rw [equiPermMatrix_mulVec]
  have hones : permuteVec σ (1 : Fin n → ℝ) = 1 := by rfl
  rw [hones]

theorem equiSweepMatrix_permuted_eq_conjugate {n : ℕ}
    (μ : ℝ) (σ : Equiv.Perm (Fin n)) :
    equiSweepMatrix μ ((List.finRange n).map σ) =
      equiPermMatrix σ * equiT μ * (equiPermMatrix σ)ᵀ := by
  rw [← equiSweepMatrix_conjugacy μ σ (List.finRange n),
    equiSweepMatrix_finRange_eq_equiT]

theorem trace_permutation_conjugate {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (equiPermMatrix σ * X * (equiPermMatrix σ)ᵀ) =
      Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, equiPermMatrix_transpose_mul, Matrix.one_mul]

theorem matrixTotal_permutation_conjugate {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal (equiPermMatrix σ * X * (equiPermMatrix σ)ᵀ) =
      matrixTotal X := by
  unfold matrixTotal
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    equiPermMatrix_transpose, equiPermMatrix_mulVec]
  have hpt :
      equiPermMatrix σ.symm *ᵥ (1 : Fin n → ℝ) = 1 := by
    rw [equiPermMatrix_mulVec]
    rfl
  rw [hpt]
  have honeDot (y : Fin n → ℝ) :
      (1 : Fin n → ℝ) ⬝ᵥ y = equiVecSum y := by
    simp [dotProduct, equiVecSum]
  rw [honeDot, honeDot]
  exact equiVecSum_permute σ _

/-- Every permutation order produces the same two covariance moments from
an exchangeable input; the finite uniform average therefore has exactly
these moments. -/
theorem equiPermutedCovariance_moments {n : ℕ}
    (μ α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
    let X := equiExchangeableCovariance (n := n) α β
    Matrix.trace (Tσ * X * Tσᵀ) = α * equiA μ n + β * equiB μ n ∧
      matrixTotal (Tσ * X * Tσᵀ) = α * equiC μ n + β * equiD μ n := by
  dsimp only
  rw [equiSweepMatrix_permuted_eq_conjugate]
  let P := (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)
  let T := equiT (n := n) μ
  let X := equiExchangeableCovariance (n := n) α β
  have hPX : Pᵀ * X * P = X := by
    simpa [P, X, equiPermMatrix_transpose] using
      equiExchangeableCovariance_conjugacy σ.symm α β
  have hcov :
      (P * T * Pᵀ) * X * (P * T * Pᵀ)ᵀ =
        P * (T * X * Tᵀ) * Pᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      P * T * Pᵀ * X * (P * (Tᵀ * Pᵀ)) =
          P * T * (Pᵀ * X * P) * Tᵀ * Pᵀ := by noncomm_ring
      _ = P * (T * X * Tᵀ) * Pᵀ := by
        rw [hPX]
        noncomm_ring
  rw [hcov, trace_permutation_conjugate,
    matrixTotal_permutation_conjugate]
  rw [← equiCanonicalCovarianceAfter_eq_mul]
  exact ⟨trace_equiCanonicalCovarianceAfter μ α β,
    matrixTotal_equiCanonicalCovarianceAfter μ α β⟩

/-! ## Exact finite permutation averaging -/

theorem permutation_conjugate_apply {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ((((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
      (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i j) =
      X (σ.symm i) (σ.symm j) := by
  classical
  simp [Matrix.mul_apply, equiPermMatrix, equiPermMatrix_transpose]
  calc
    (∑ k, if i = σ k then X k (σ.symm j) else 0) =
        ∑ k, if σ.symm i = k then X k (σ.symm j) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hik : i = σ k
      · have hsk : σ.symm i = k := (Equiv.symm_apply_eq σ).2 hik
        rw [if_pos hik, if_pos hsk]
      · have hsk : σ.symm i ≠ k := by
          intro h
          exact hik ((Equiv.symm_apply_eq σ).1 h)
        rw [if_neg hik, if_neg hsk]
    _ = X (σ.symm i) (σ.symm j) := by simp

/-- Entrywise finite average over all permutation conjugates. -/
def equiPermutationTwirl {n : ℕ}
  (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
    ((((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
      (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i j))

theorem equiPermutationTwirl_apply {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    equiPermutationTwirl X i j =
      finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
        X (σ.symm i) (σ.symm j)) := by
  unfold equiPermutationTwirl
  congr 1
  funext σ
  exact permutation_conjugate_apply σ X i j

/-- The finite permutation twirl is invariant under simultaneous relabelling
of its row and column. -/
theorem equiPermutationTwirl_relabel {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    equiPermutationTwirl X (τ i) (τ j) = equiPermutationTwirl X i j := by
  rw [equiPermutationTwirl_apply, equiPermutationTwirl_apply]
  unfold finiteUniformAverage
  congr 1
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulLeft τ.symm
  have hsum := Equiv.sum_comp e
    (fun σ : Equiv.Perm (Fin n) => X (σ.symm i) (σ.symm j))
  dsimp only [e] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro σ _
  rfl

theorem finiteUniformAverage_sum
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ → ℝ) :
    (∑ k, finiteUniformAverage (fun i => f i k)) =
      finiteUniformAverage (fun i => ∑ k, f i k) := by
  unfold finiteUniformAverage
  rw [← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

theorem matrixTotal_eq_double_sum {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal X = ∑ i, ∑ j, X i j := by
  unfold matrixTotal Matrix.mulVec dotProduct
  simp only [Pi.one_apply, one_mul, mul_one]

theorem trace_equiPermutationTwirl {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (equiPermutationTwirl X) = Matrix.trace X := by
  classical
  unfold Matrix.trace Matrix.diag
  rw [show (∑ i, equiPermutationTwirl X i i) =
      finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
        ∑ i, ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
          (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i) by
    simpa [equiPermutationTwirl] using finiteUniformAverage_sum
      (fun σ : Equiv.Perm (Fin n) => fun i =>
        ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
          (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i)]
  have hpoint : (fun σ : Equiv.Perm (Fin n) =>
      ∑ i, ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
        (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i) =
      fun _ => Matrix.trace X := by
    funext σ
    exact trace_permutation_conjugate σ X
  rw [hpoint]
  exact finiteUniformAverage_const _

theorem matrixTotal_equiPermutationTwirl {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal (equiPermutationTwirl X) = matrixTotal X := by
  classical
  rw [matrixTotal_eq_double_sum]
  rw [show (∑ i, ∑ j, equiPermutationTwirl X i j) =
      finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
        ∑ i, ∑ j,
          ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
            (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j) by
    calc
      (∑ i, ∑ j, equiPermutationTwirl X i j) =
          ∑ i, finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
            ∑ j, ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
              (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [equiPermutationTwirl] using finiteUniformAverage_sum
          (fun σ : Equiv.Perm (Fin n) => fun j =>
            ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
              (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j)
      _ = finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
          ∑ i, ∑ j,
            ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
              (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j) := by
        exact finiteUniformAverage_sum _]
  have hpoint : (fun σ : Equiv.Perm (Fin n) =>
      ∑ i, ∑ j,
        ((equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ) * X *
          (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j) =
      fun _ => matrixTotal X := by
    funext σ
    rw [← matrixTotal_eq_double_sum]
    exact matrixTotal_permutation_conjugate σ X
  rw [hpoint]
  exact finiteUniformAverage_const _

theorem exists_perm_map_ordered_pair {n : ℕ}
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
  let f : Fin 2 → Fin n := ![i, j]
  let g : Fin 2 → Fin n := ![k, l]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, ?_, ?_⟩
  · simpa [f, g] using hσ (0 : Fin 2)
  · simpa [f, g] using hσ (1 : Fin 2)

theorem equiPermutationTwirl_diag_eq {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    equiPermutationTwirl X i i = equiPermutationTwirl X k k := by
  have h := equiPermutationTwirl_relabel X (Equiv.swap i k) i i
  simpa using h.symm

theorem equiPermutationTwirl_offdiag_eq {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    equiPermutationTwirl X i j = equiPermutationTwirl X k l := by
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_map_ordered_pair hij hkl
  have h := equiPermutationTwirl_relabel X σ i j
  simpa [hσi, hσj] using h.symm

theorem trace_equiExchangeableCovariance {n : ℕ} (α β : ℝ) :
    Matrix.trace (equiExchangeableCovariance (n := n) α β) =
      (n : ℝ) * (α + β) := by
  unfold Matrix.trace Matrix.diag equiExchangeableCovariance
  simp [Matrix.one_apply, Matrix.vecMulVec]
  ring

theorem matrixTotal_one {n : ℕ} :
    matrixTotal (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
  simp [matrixTotal, dotProduct]

theorem matrixTotal_equiExchangeableCovariance {n : ℕ} (α β : ℝ) :
    matrixTotal (equiExchangeableCovariance (n := n) α β) =
      (n : ℝ) * α + (n : ℝ) ^ 2 * β := by
  unfold equiExchangeableCovariance
  rw [matrixTotal_add, matrixTotal_smul, matrixTotal_smul,
    matrixTotal_one, matrixTotal_vecMulVec]
  simp [equiVecSum]
  ring

/-- The exact group average of an arbitrary matrix is exchangeable, with
coefficients determined by its trace and total sum. -/
theorem equiPermutationTwirl_eq_exchangeable
    {n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) :
    let nr : ℝ := n
    equiPermutationTwirl X = equiExchangeableCovariance
      ((nr * Matrix.trace X - matrixTotal X) / (nr * (nr - 1)))
      ((matrixTotal X - Matrix.trace X) / (nr * (nr - 1))) := by
  dsimp only
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let d := equiPermutationTwirl X i₀ i₀
  let o := equiPermutationTwirl X i₀ i₁
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have hrepr : equiPermutationTwirl X =
      equiExchangeableCovariance (d - o) o := by
    ext i j
    unfold equiExchangeableCovariance
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.vecMulVec, Pi.one_apply, mul_one]
    by_cases hij : i = j
    · subst j
      have hd := equiPermutationTwirl_diag_eq X i i₀
      simp [hd, d]
    · have ho := equiPermutationTwirl_offdiag_eq X hij hi01
      simp [hij, ho, o]
  have htr : Matrix.trace X = (n : ℝ) * d := by
    rw [← trace_equiPermutationTwirl X, hrepr,
      trace_equiExchangeableCovariance]
    ring
  have htot : matrixTotal X =
      (n : ℝ) * (d - o) + (n : ℝ) ^ 2 * o := by
    rw [← matrixTotal_equiPermutationTwirl X, hrepr,
      matrixTotal_equiExchangeableCovariance]
  rw [hrepr]
  congr 1
  · rw [htr, htot]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    field_simp [hn0, hn1]
    ring
  · rw [htr, htot]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    field_simp [hn0, hn1]
    ring

/-- Exchangeable covariance parametrized by its common diagonal `u` and
normalized total sum `v = (1ᵀX1)/n²`. -/
def equiCovarianceUV (n : ℕ) (u v : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let nr : ℝ := n
  equiExchangeableCovariance
    (nr * (u - v) / (nr - 1))
    ((nr * v - u) / (nr - 1))

theorem trace_equiCovarianceUV {n : ℕ} (hn : 2 ≤ n) (u v : ℝ) :
    Matrix.trace (equiCovarianceUV n u v) = (n : ℝ) * u := by
  unfold equiCovarianceUV
  rw [trace_equiExchangeableCovariance]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  field_simp [hn1]
  ring

theorem matrixTotal_equiCovarianceUV {n : ℕ} (hn : 2 ≤ n) (u v : ℝ) :
    matrixTotal (equiCovarianceUV n u v) = (n : ℝ) ^ 2 * v := by
  unfold equiCovarianceUV
  rw [matrixTotal_equiExchangeableCovariance]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  field_simp [hn1]
  ring

theorem equiPermutationTwirl_eq_covarianceUV
    {n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) :
    equiPermutationTwirl X = equiCovarianceUV n
      (Matrix.trace X / (n : ℝ))
      (matrixTotal X / (n : ℝ) ^ 2) := by
  rw [equiPermutationTwirl_eq_exchangeable hn]
  unfold equiCovarianceUV
  dsimp only
  congr 1
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    field_simp [hn0, hn1]
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    field_simp [hn0, hn1]

/-- One epoch indexed by a uniformly sampled permutation. -/
def equiPermutationEpochStep {n : ℕ} (μ : ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  equiSweep μ ((List.finRange n).map σ) x

/-- Exact finite uniform covariance operator for one RPCD epoch. -/
def equiPermutationCovarianceStep {n : ℕ} (μ : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => finiteUniformAverage (fun σ : Equiv.Perm (Fin n) =>
    let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
    (Tσ * X * Tσᵀ) i j)

theorem equiPermutedExchangeableCovariance_eq_conjugate {n : ℕ}
    (μ α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
    let X := equiExchangeableCovariance (n := n) α β
    Tσ * X * Tσᵀ =
      equiPermMatrix σ * (equiT μ * X * (equiT μ)ᵀ) *
        (equiPermMatrix σ)ᵀ := by
  dsimp only
  rw [equiSweepMatrix_permuted_eq_conjugate]
  let P := (equiPermMatrix σ : Matrix (Fin n) (Fin n) ℝ)
  let T := equiT (n := n) μ
  let X := equiExchangeableCovariance (n := n) α β
  have hPX : Pᵀ * X * P = X := by
    simpa [P, X, equiPermMatrix_transpose] using
      equiExchangeableCovariance_conjugacy σ.symm α β
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    P * T * Pᵀ * X * (P * (Tᵀ * Pᵀ)) =
        P * T * (Pᵀ * X * P) * Tᵀ * Pᵀ := by noncomm_ring
    _ = P * (T * X * Tᵀ) * Pᵀ := by
      rw [hPX]
      noncomm_ring

theorem equiPermutationCovarianceStep_exchangeable {n : ℕ}
    (μ α β : ℝ) :
    equiPermutationCovarianceStep μ
        (equiExchangeableCovariance (n := n) α β) =
      equiPermutationTwirl
        (equiT μ * equiExchangeableCovariance α β * (equiT μ)ᵀ) := by
  ext i j
  unfold equiPermutationCovarianceStep equiPermutationTwirl
  congr 1
  funext σ
  dsimp only
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (equiPermutedExchangeableCovariance_eq_conjugate μ α β σ)

/-- Exact one-step covariance recursion in `(u,v)` coordinates. -/
theorem equiPermutationCovarianceStep_covarianceUV
    {n : ℕ} (hn : 2 ≤ n) (μ u v : ℝ) :
    equiPermutationCovarianceStep μ (equiCovarianceUV n u v) =
      equiCovarianceUV n
        (equiCovarianceMap μ n (u, v)).1
        (equiCovarianceMap μ n (u, v)).2 := by
  let nr : ℝ := n
  let α : ℝ := nr * (u - v) / (nr - 1)
  let β : ℝ := (nr * v - u) / (nr - 1)
  have hUV : equiCovarianceUV n u v =
      equiExchangeableCovariance α β := by rfl
  rw [hUV, equiPermutationCovarianceStep_exchangeable,
    equiPermutationTwirl_eq_covarianceUV hn]
  have hmom :
      (Matrix.trace (equiT (n := n) μ *
          equiExchangeableCovariance (n := n) α β *
          (equiT (n := n) μ)ᵀ) / nr,
        matrixTotal (equiT (n := n) μ *
          equiExchangeableCovariance (n := n) α β *
          (equiT (n := n) μ)ᵀ) / nr ^ 2) =
        equiCovarianceMap μ n (u, v) := by
    rw [← equiCanonicalCovarianceAfter_eq_mul,
      trace_equiCanonicalCovarianceAfter,
      matrixTotal_equiCanonicalCovarianceAfter]
    simpa [nr, α, β] using equiCovarianceMap_exact hn μ u v
  have hfst := congrArg Prod.fst hmom
  have hsnd := congrArg Prod.snd hmom
  simp only at hfst hsnd
  rw [← hfst, ← hsnd]

/-- Repeated exact scalar covariance recursion.  The recursive orientation
matches the nested finite expectation (`k` remaining epochs after the first
sample); it is extensionally the ordinary iterate of the same map. -/
def equiCovarianceIter (μ : ℝ) (n : ℕ) :
    ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, z => z
  | k + 1, z => equiCovarianceIter μ n k (equiCovarianceMap μ n z)

/-- Repeated actual finite uniform-permutation covariance operator. -/
def equiPermutationCovarianceIter {n : ℕ} (μ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, X => X
  | k + 1, X =>
      equiPermutationCovarianceIter μ k
        (equiPermutationCovarianceStep μ X)

@[simp] theorem equiCovarianceIter_zero (μ : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    equiCovarianceIter μ n 0 z = z := rfl

@[simp] theorem equiCovarianceIter_succ (μ : ℝ) (n k : ℕ)
    (z : ℝ × ℝ) :
    equiCovarianceIter μ n (k + 1) z =
      equiCovarianceIter μ n k (equiCovarianceMap μ n z) := rfl

@[simp] theorem equiPermutationCovarianceIter_zero {n : ℕ}
    (μ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    equiPermutationCovarianceIter μ 0 X = X := rfl

@[simp] theorem equiPermutationCovarianceIter_succ {n : ℕ}
    (μ : ℝ) (k : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    equiPermutationCovarianceIter μ (k + 1) X =
      equiPermutationCovarianceIter μ k
        (equiPermutationCovarianceStep μ X) := rfl

/-- Generic exact `K`-epoch covariance recursion from every exchangeable
initial covariance, expressed in diagonal/normalized-total coordinates. -/
theorem equiPermutationCovarianceIter_covarianceUV
    {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    ∀ K u v,
      equiPermutationCovarianceIter μ K (equiCovarianceUV n u v) =
        equiCovarianceUV n
          (equiCovarianceIter μ n K (u, v)).1
          (equiCovarianceIter μ n K (u, v)).2 := by
  intro K
  induction K with
  | zero => intro u v; rfl
  | succ K ih =>
      intro u v
      rw [equiPermutationCovarianceIter_succ,
        equiPermutationCovarianceStep_covarianceUV hn]
      exact ih _ _

/-! ## Nested finite expectations and actual trajectories -/

/-- Entrywise uniform average of a finite family of matrices. -/
def finiteUniformMatrixAverage {ι : Type*} [Fintype ι] {n : ℕ}
    (F : ι → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => finiteUniformAverage (fun a => F a i j)

theorem finiteUniformAverage_prod
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (f : ι → κ → ℝ) :
    finiteUniformAverage (fun p : ι × κ => f p.1 p.2) =
      finiteUniformAverage (fun a => finiteUniformAverage (f a)) := by
  unfold finiteUniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  have hi : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hk : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  field_simp [hi, hk]

theorem finiteUniformMatrixAverage_prod
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {n : ℕ} (F : ι → κ → Matrix (Fin n) (Fin n) ℝ) :
    finiteUniformMatrixAverage (fun p : ι × κ => F p.1 p.2) =
      finiteUniformMatrixAverage
        (fun a => finiteUniformMatrixAverage (F a)) := by
  ext i j
  exact finiteUniformAverage_prod (fun a b => F a b i j)

theorem matrix_mul_finiteUniformMatrixAverage
    {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    A * finiteUniformMatrixAverage F =
      finiteUniformMatrixAverage (fun a => A * F a) := by
  ext i j
  simp only [Matrix.mul_apply, finiteUniformMatrixAverage]
  calc
    (∑ k, A i k * finiteUniformAverage (fun a => F a k j)) =
        ∑ k, finiteUniformAverage (fun a => A i k * F a k j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [finiteUniformAverage_mul]
    _ = finiteUniformAverage (fun a => ∑ k, A i k * F a k j) :=
      finiteUniformAverage_sum _

theorem finiteUniformMatrixAverage_mul_matrix
    {ι : Type*} [Fintype ι] {n : ℕ}
    (F : ι → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    finiteUniformMatrixAverage F * A =
      finiteUniformMatrixAverage (fun a => F a * A) := by
  ext i j
  simp only [Matrix.mul_apply, finiteUniformMatrixAverage]
  calc
    (∑ k, finiteUniformAverage (fun a => F a i k) * A k j) =
        ∑ k, finiteUniformAverage (fun a => A k j * F a i k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [finiteUniformAverage_mul]
      ring
    _ = finiteUniformAverage (fun a => ∑ k, F a i k * A k j) := by
      rw [finiteUniformAverage_sum]
      congr 1
      funext a
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem finiteUniformMatrixAverage_conjugate
    {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    A * finiteUniformMatrixAverage F * Aᵀ =
      finiteUniformMatrixAverage (fun a => A * F a * Aᵀ) := by
  rw [matrix_mul_finiteUniformMatrixAverage,
    finiteUniformMatrixAverage_mul_matrix]

theorem equiPermutationCovarianceStep_matrixAverage
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (μ : ℝ) (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    equiPermutationCovarianceStep μ (finiteUniformMatrixAverage F) =
      finiteUniformMatrixAverage
        (fun a => equiPermutationCovarianceStep μ (F a)) := by
  rw [show equiPermutationCovarianceStep μ
        (finiteUniformMatrixAverage F) =
      finiteUniformMatrixAverage (fun σ : Equiv.Perm (Fin n) =>
        let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
        Tσ * finiteUniformMatrixAverage F * Tσᵀ) by rfl]
  simp_rw [finiteUniformMatrixAverage_conjugate]
  rw [← finiteUniformMatrixAverage_prod]
  rw [show finiteUniformMatrixAverage
        (fun p : Equiv.Perm (Fin n) × ι =>
          let Tσ := equiSweepMatrix μ ((List.finRange n).map p.1)
          Tσ * F p.2 * Tσᵀ) =
      finiteUniformMatrixAverage
        (fun p : ι × Equiv.Perm (Fin n) =>
          let Tσ := equiSweepMatrix μ ((List.finRange n).map p.2)
          Tσ * F p.1 * Tσᵀ) by
    ext i j
    unfold finiteUniformMatrixAverage
    unfold finiteUniformAverage
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [Fintype.card_prod, mul_comm]]
  calc
    finiteUniformMatrixAverage
        (fun p : ι × Equiv.Perm (Fin n) =>
          let Tσ := equiSweepMatrix μ ((List.finRange n).map p.2)
          Tσ * F p.1 * Tσᵀ) =
      finiteUniformMatrixAverage (fun a : ι =>
        finiteUniformMatrixAverage (fun σ : Equiv.Perm (Fin n) =>
          let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
          Tσ * F a * Tσᵀ)) :=
        finiteUniformMatrixAverage_prod
          (ι := ι) (κ := Equiv.Perm (Fin n)) (n := n)
          (fun a σ =>
            let Tσ := equiSweepMatrix μ ((List.finRange n).map σ)
            Tσ * F a * Tσᵀ)
    _ = finiteUniformMatrixAverage
        (fun a => equiPermutationCovarianceStep μ (F a)) := by
      congr 1

theorem equiPermutationCovarianceStep_outer {n : ℕ}
    (μ : ℝ) (x : Fin n → ℝ) :
    equiPermutationCovarianceStep μ (Matrix.vecMulVec x x) =
      finiteUniformMatrixAverage (fun σ : Equiv.Perm (Fin n) =>
        Matrix.vecMulVec (equiPermutationEpochStep μ σ x)
          (equiPermutationEpochStep μ σ x)) := by
  ext i j
  unfold equiPermutationCovarianceStep finiteUniformMatrixAverage
  congr 1
  funext σ
  dsimp only
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]
  rw [equiSweepMatrix_mulVec]
  rfl

/-- Entrywise exact nested expectation of the outer product of the RPCD
trajectory after `K` independently sampled permutation epochs. -/
def equiPermutationExpectedOuter {n : ℕ} (μ : ℝ) (K : ℕ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => finiteMarkovAverage (equiPermutationEpochStep μ) K
    (fun y => y i * y j) x

@[simp] theorem equiPermutationExpectedOuter_zero {n : ℕ}
    (μ : ℝ) (x : Fin n → ℝ) :
    equiPermutationExpectedOuter μ 0 x = Matrix.vecMulVec x x := by
  rfl

theorem equiPermutationExpectedOuter_succ {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : Fin n → ℝ) :
    equiPermutationExpectedOuter μ (K + 1) x =
      finiteUniformMatrixAverage (fun σ : Equiv.Perm (Fin n) =>
        equiPermutationExpectedOuter μ K
          (equiPermutationEpochStep μ σ x)) := by
  rfl

/-- Fubini plus one-step covariance propagation: averaging the exact nested
trajectory covariance over any finite initial family equals applying the
actual covariance iterator to that family's averaged outer product. -/
theorem finiteMatrixAverage_expectedOuter_eq_covarianceIter {n : ℕ}
    (μ : ℝ) : ∀ K,
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Fin n → ℝ),
      finiteUniformMatrixAverage
          (fun a => equiPermutationExpectedOuter μ K (x a)) =
        equiPermutationCovarianceIter μ K
          (finiteUniformMatrixAverage
            (fun a => Matrix.vecMulVec (x a) (x a))) := by
  intro K
  induction K with
  | zero =>
      intro ι _ _ x
      rfl
  | succ K ih =>
      intro ι _ _ x
      calc
        finiteUniformMatrixAverage
            (fun a => equiPermutationExpectedOuter μ (K + 1) (x a)) =
          finiteUniformMatrixAverage (fun a : ι =>
            finiteUniformMatrixAverage (fun σ : Equiv.Perm (Fin n) =>
              equiPermutationExpectedOuter μ K
                (equiPermutationEpochStep μ σ (x a)))) := by
            congr 1
        _ = finiteUniformMatrixAverage
            (fun p : ι × Equiv.Perm (Fin n) =>
          equiPermutationExpectedOuter μ K
                (equiPermutationEpochStep μ p.2 (x p.1))) := by
            symm
            exact finiteUniformMatrixAverage_prod
              (ι := ι) (κ := Equiv.Perm (Fin n)) (n := n)
              (fun a σ => equiPermutationExpectedOuter μ K
                (equiPermutationEpochStep μ σ (x a)))
        _ = equiPermutationCovarianceIter μ K
            (finiteUniformMatrixAverage
              (fun p : ι × Equiv.Perm (Fin n) =>
                Matrix.vecMulVec
                  (equiPermutationEpochStep μ p.2 (x p.1))
                  (equiPermutationEpochStep μ p.2 (x p.1)))) := by
            exact ih _
        _ = equiPermutationCovarianceIter μ K
            (finiteUniformMatrixAverage (fun a : ι =>
              equiPermutationCovarianceStep μ
                (Matrix.vecMulVec (x a) (x a)))) := by
            apply congrArg (fun X : Matrix (Fin n) (Fin n) ℝ =>
              equiPermutationCovarianceIter μ K X)
            calc
              finiteUniformMatrixAverage
                  (fun p : ι × Equiv.Perm (Fin n) =>
                    Matrix.vecMulVec
                      (equiPermutationEpochStep μ p.2 (x p.1))
                      (equiPermutationEpochStep μ p.2 (x p.1))) =
                finiteUniformMatrixAverage (fun a : ι =>
                  finiteUniformMatrixAverage
                    (fun σ : Equiv.Perm (Fin n) =>
                      Matrix.vecMulVec
                        (equiPermutationEpochStep μ σ (x a))
                        (equiPermutationEpochStep μ σ (x a)))) :=
                  finiteUniformMatrixAverage_prod
                    (ι := ι) (κ := Equiv.Perm (Fin n)) (n := n)
                    (fun a σ => Matrix.vecMulVec
                      (equiPermutationEpochStep μ σ (x a))
                      (equiPermutationEpochStep μ σ (x a)))
              _ = finiteUniformMatrixAverage (fun a : ι =>
                  equiPermutationCovarianceStep μ
                    (Matrix.vecMulVec (x a) (x a))) := by
                  congr 1
                  funext a
                  exact (equiPermutationCovarianceStep_outer μ (x a)).symm
        _ = equiPermutationCovarianceIter μ K
            (equiPermutationCovarianceStep μ
              (finiteUniformMatrixAverage
                (fun a => Matrix.vecMulVec (x a) (x a)))) := by
            rw [equiPermutationCovarianceStep_matrixAverage]
        _ = equiPermutationCovarianceIter μ (K + 1)
            (finiteUniformMatrixAverage
              (fun a => Matrix.vecMulVec (x a) (x a))) := rfl

/-- Exact arbitrary-initialization bridge requested by the finite stochastic
model: nested finite averaging of the actual trajectory outer product is
the covariance-operator iterate applied to `xxᵀ`. -/
theorem equiPermutationExpectedOuter_eq_covarianceIter {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : Fin n → ℝ) :
    equiPermutationExpectedOuter μ K x =
      equiPermutationCovarianceIter μ K (Matrix.vecMulVec x x) := by
  have h := finiteMatrixAverage_expectedOuter_eq_covarianceIter
    (n := n) μ K (ι := Unit) (fun _ => x)
  have havg (M : Matrix (Fin n) (Fin n) ℝ) :
      finiteUniformMatrixAverage (fun _ : Unit => M) = M := by
    ext i j
    exact finiteUniformAverage_const _
  rw [havg, havg] at h
  exact h

/-! ## Exact finite rescaled covariance map -/

def equiCoeffA (μ : ℝ) (n : ℕ) : ℝ :=
  let nr : ℝ := n
  (nr * equiA μ n - equiB μ n) / (nr * (nr - 1))

def equiCoeffBHat (μ : ℝ) (n : ℕ) : ℝ :=
  let nr : ℝ := n
  (equiB μ n - equiA μ n) / (nr * (nr - 1))

def equiCoeffCHat (μ : ℝ) (n : ℕ) : ℝ :=
  let nr : ℝ := n
  (nr * equiC μ n - equiD μ n) / (nr * (nr - 1))

def equiCoeffD (μ : ℝ) (n : ℕ) : ℝ :=
  let nr : ℝ := n
  (equiD μ n - equiC μ n) / (nr * (nr - 1))

def equiRescaledCovarianceMap (μ : ℝ) (n : ℕ)
    (z : ℝ × ℝ) : ℝ × ℝ :=
  (equiCoeffA μ n * z.1 + equiCoeffBHat μ n * z.2,
    equiCoeffCHat μ n * z.1 + equiCoeffD μ n * z.2)

/-- Rescaling `(u,v)` to `(nu,n²v)` converts the exact finite covariance
map to the four-coefficient map above. -/
theorem equiCovarianceMap_rescaled {n : ℕ} (hn : 2 ≤ n)
    (μ p q : ℝ) :
    let nr : ℝ := n
    let uv := equiCovarianceMap μ n (p / nr, q / nr ^ 2)
    (nr * uv.1, nr ^ 2 * uv.2) = equiRescaledCovarianceMap μ n (p, q) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n ≠ 1 by omega)
  dsimp only
  unfold equiCovarianceMap equiRescaledCovarianceMap equiCoeffA
    equiCoeffBHat equiCoeffCHat equiCoeffD
  dsimp only
  apply Prod.ext <;> field_simp [hn0, hn1] <;> ring

def equiRescaledCovarianceIter (μ : ℝ) (n : ℕ) :
    ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, z => z
  | k + 1, z =>
      equiRescaledCovarianceMap μ n (equiRescaledCovarianceIter μ n k z)

@[simp] theorem equiRescaledCovarianceIter_zero (μ : ℝ) (n : ℕ)
    (z : ℝ × ℝ) : equiRescaledCovarianceIter μ n 0 z = z := rfl

@[simp] theorem equiRescaledCovarianceIter_succ (μ : ℝ) (n k : ℕ)
    (z : ℝ × ℝ) :
    equiRescaledCovarianceIter μ n (k + 1) z =
      equiRescaledCovarianceMap μ n
        (equiRescaledCovarianceIter μ n k z) := rfl

/-- Although `equiCovarianceIter` was defined in the recursive orientation
natural for a nested expectation, it is also the ordinary forward iterate of
the same one-step map. -/
theorem equiCovarianceIter_succ_forward (μ : ℝ) (n K : ℕ)
    (z : ℝ × ℝ) :
    equiCovarianceIter μ n (K + 1) z =
      equiCovarianceMap μ n (equiCovarianceIter μ n K z) := by
  induction K generalizing z with
  | zero => rfl
  | succ K ih =>
      calc
        equiCovarianceIter μ n (K + 1 + 1) z =
            equiCovarianceIter μ n (K + 1)
              (equiCovarianceMap μ n z) := rfl
        _ = equiCovarianceMap μ n
              (equiCovarianceIter μ n K
                (equiCovarianceMap μ n z)) := ih _
        _ = equiCovarianceMap μ n
              (equiCovarianceIter μ n (K + 1) z) := rfl

/-- Exact compatibility of the unscaled and rescaled covariance recursions.
If `(p,q)=(nu,n²v)` initially, the identity remains true after every finite
number of epochs. -/
theorem equiCovarianceIter_rescaled {n : ℕ} (hn : 2 ≤ n)
    (μ : ℝ) : ∀ K p q,
    let nr : ℝ := n
    let uv := equiCovarianceIter μ n K (p / nr, q / nr ^ 2)
    (nr * uv.1, nr ^ 2 * uv.2) =
      equiRescaledCovarianceIter μ n K (p, q) := by
  intro K
  induction K with
  | zero =>
      intro p q
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [equiCovarianceIter_zero, equiRescaledCovarianceIter_zero,
        Prod.fst, Prod.snd]
      apply Prod.ext <;> field_simp [hn0]
  | succ K ih =>
      intro p q
      let nr : ℝ := n
      let uv := equiCovarianceIter μ n K (p / nr, q / nr ^ 2)
      have hscale : (nr * uv.1, nr ^ 2 * uv.2) =
          equiRescaledCovarianceIter μ n K (p, q) := by
        simpa [nr, uv] using ih p q
      have huv :
          uv = ((nr * uv.1) / nr, (nr ^ 2 * uv.2) / nr ^ 2) := by
        have hn0 : nr ≠ 0 := by dsimp only [nr]; positivity
        apply Prod.ext <;> dsimp only <;> field_simp [hn0]
      change
        (nr * (equiCovarianceIter μ n (K + 1)
            (p / nr, q / nr ^ 2)).1,
          nr ^ 2 * (equiCovarianceIter μ n (K + 1)
            (p / nr, q / nr ^ 2)).2) =
          equiRescaledCovarianceIter μ n (K + 1) (p, q)
      rw [equiCovarianceIter_succ_forward,
        equiRescaledCovarianceIter_succ]
      change
        (nr * (equiCovarianceMap μ n uv).1,
          nr ^ 2 * (equiCovarianceMap μ n uv).2) =
          equiRescaledCovarianceMap μ n
            (equiRescaledCovarianceIter μ n K (p, q))
      rw [huv]
      have hmap := equiCovarianceMap_rescaled hn μ
          (nr * uv.1) (nr ^ 2 * uv.2)
      change
        (nr * (equiCovarianceMap μ n
            (nr * uv.1 / nr, nr ^ 2 * uv.2 / nr ^ 2)).1,
          nr ^ 2 * (equiCovarianceMap μ n
            (nr * uv.1 / nr, nr ^ 2 * uv.2 / nr ^ 2)).2) =
          equiRescaledCovarianceMap μ n
            (nr * uv.1, nr ^ 2 * uv.2) at hmap
      rw [hmap, hscale]

/-- Fixed-horizon convergence of the exact finite rescaled recursion from
convergence of its four scalar coefficients. -/
theorem equiRescaledCovarianceIter_tendsto
    (μ ρ : ℝ)
    (ha : Tendsto (equiCoeffA μ) atTop (𝓝 ρ))
    (hb : Tendsto (equiCoeffBHat μ) atTop (𝓝 ρ))
    (hc : Tendsto (equiCoeffCHat μ) atTop (𝓝 0))
    (hd : Tendsto (equiCoeffD μ) atTop (𝓝 0))
    (K : ℕ) (z : ℝ × ℝ) :
    Tendsto (fun n => equiRescaledCovarianceIter μ n K z) atTop
      (𝓝 (limitingIter ρ K z)) := by
  induction K with
  | zero => simp [equiRescaledCovarianceIter, limitingIter]
  | succ K ih =>
      have ihfst : Tendsto
          (fun n => (equiRescaledCovarianceIter μ n K z).1) atTop
          (𝓝 (limitingIter ρ K z).1) := by
        rw [nhds_prod_eq] at ih
        exact ih.fst
      have ihsnd : Tendsto
          (fun n => (equiRescaledCovarianceIter μ n K z).2) atTop
          (𝓝 (limitingIter ρ K z).2) := by
        rw [nhds_prod_eq] at ih
        exact ih.snd
      rw [show 𝓝 (limitingIter ρ (K + 1) z) =
          𝓝 (limitingStep ρ (limitingIter ρ K z)) by
        rfl, nhds_prod_eq]
      simpa [equiRescaledCovarianceIter, equiRescaledCovarianceMap,
        limitingStep] using
        ((ha.mul ihfst).add (hb.mul ihsnd)).prodMk
          ((hc.mul ihfst).add (hd.mul ihsnd))

theorem equiRescaledCovarianceIter_slow_limit
    (μ ρ : ℝ)
    (ha : Tendsto (equiCoeffA μ) atTop (𝓝 ρ))
    (hb : Tendsto (equiCoeffBHat μ) atTop (𝓝 ρ))
    (hc : Tendsto (equiCoeffCHat μ) atTop (𝓝 0))
    (hd : Tendsto (equiCoeffD μ) atTop (𝓝 0))
    (K : ℕ) :
    Tendsto (fun n => equiRescaledCovarianceIter μ n K (1, 0)) atTop
      (𝓝 (ρ ^ K, 0)) := by
  simpa [limitingIter_slow] using
    equiRescaledCovarianceIter_tendsto μ ρ ha hb hc hd K (1, 0)

/-! ## From normalized finite statistics to the limiting recursion -/

/-- The four coefficients of the rescaled covariance recursion have their
claimed limits as soon as the four normalized finite statistics do.  This
lemma isolates the purely algebraic passage from `Aₙ,Bₙ,Cₙ,Dₙ` to the
two-scalar limiting map. -/
theorem equiCoefficients_tendsto_of_normalized_statistics
    (μ ρ : ℝ)
    (hA : Tendsto (fun n : ℕ => equiA μ n / (n : ℝ)) atTop (𝓝 (2 * ρ)))
    (hB : Tendsto (fun n : ℕ => equiB μ n / (n : ℝ) ^ 2) atTop (𝓝 ρ))
    (hC : Tendsto (fun n : ℕ => equiC μ n / (n : ℝ)) atTop (𝓝 0))
    (hD : Tendsto (fun n : ℕ => equiD μ n / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (equiCoeffA μ) atTop (𝓝 ρ) ∧
      Tendsto (equiCoeffBHat μ) atTop (𝓝 ρ) ∧
      Tendsto (equiCoeffCHat μ) atTop (𝓝 0) ∧
      Tendsto (equiCoeffD μ) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ)) atTop
      (𝓝 1) := by
    convert tendsto_const_nhds.sub hinv using 1 <;> norm_num
  have heA : (equiCoeffA μ) =ᶠ[atTop]
      fun n => ((equiA μ n / (n : ℝ)) - equiB μ n / (n : ℝ) ^ 2) /
        (1 - (1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_atTop.2 ⟨2, fun _ hn => hn⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    unfold equiCoeffA
    dsimp only
    field_simp [hn0, hn1]
  have heB : (equiCoeffBHat μ) =ᶠ[atTop]
      fun n => (equiB μ n / (n : ℝ) ^ 2 -
          (equiA μ n / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))) /
        (1 - (1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_atTop.2 ⟨2, fun _ hn => hn⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    unfold equiCoeffBHat
    dsimp only
    field_simp [hn0, hn1]
  have heC : (equiCoeffCHat μ) =ᶠ[atTop]
      fun n => (equiC μ n / (n : ℝ) - equiD μ n / (n : ℝ) ^ 2) /
        (1 - (1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_atTop.2 ⟨2, fun _ hn => hn⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    unfold equiCoeffCHat
    dsimp only
    field_simp [hn0, hn1]
  have heD : (equiCoeffD μ) =ᶠ[atTop]
      fun n => (equiD μ n / (n : ℝ) ^ 2 -
          (equiC μ n / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))) /
        (1 - (1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_atTop.2 ⟨2, fun _ hn => hn⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    unfold equiCoeffD
    dsimp only
    field_simp [hn0, hn1]
  constructor
  · have hlim : Tendsto
        (fun n : ℕ => ((equiA μ n / (n : ℝ)) -
          equiB μ n / (n : ℝ) ^ 2) /
            (1 - (1 : ℝ) / (n : ℝ))) atTop (𝓝 ρ) := by
      have hraw := (hA.sub hB).div hden (by norm_num)
      convert hraw using 1
      · ext n
        simp only [Pi.div_apply]
      · congr 1
        ring
    exact hlim.congr' heA.symm
  constructor
  · have hlim : Tendsto
        (fun n : ℕ => (equiB μ n / (n : ℝ) ^ 2 -
          (equiA μ n / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))) /
            (1 - (1 : ℝ) / (n : ℝ))) atTop (𝓝 ρ) := by
      have hraw := (hB.sub (hA.mul hinv)).div hden (by norm_num)
      convert hraw using 1
      · ext n
        simp only [Pi.div_apply]
      · congr 1
        ring
    exact hlim.congr' heB.symm
  constructor
  · have hlim : Tendsto
        (fun n : ℕ => (equiC μ n / (n : ℝ) -
          equiD μ n / (n : ℝ) ^ 2) /
            (1 - (1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have hraw := (hC.sub hD).div hden (by norm_num)
      convert hraw using 1
      · ext n
        simp only [Pi.div_apply]
      · congr 1
        ring
    exact hlim.congr' heC.symm
  · have hlim : Tendsto
        (fun n : ℕ => (equiD μ n / (n : ℝ) ^ 2 -
          (equiC μ n / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))) /
            (1 - (1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have hraw := (hD.sub (hC.mul hinv)).div hden (by norm_num)
      convert hraw using 1
      · ext n
        simp only [Pi.div_apply]
      · congr 1
        ring
    exact hlim.congr' heD.symm

/-! ## Limits of the exact finite statistics -/

/-- Reversing the finite index turns the decaying tail appearing in `Cₙ`
into an ordinary geometric sum. -/
theorem equiReverseGeometricSum (μ : ℝ) (n : ℕ) :
    (∑ j : Fin n, μ ^ (2 * (n - j.val))) =
      μ ^ 2 * ∑ j : Fin n, (μ ^ 2) ^ j.val := by
  rw [Fin.sum_univ_eq_sum_range
      (fun j => μ ^ (2 * (n - j))) n,
    Fin.sum_univ_eq_sum_range (fun j => (μ ^ 2) ^ j) n,
    Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => μ ^ (2 * (n - j))) n]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  calc
    μ ^ (2 * (n - (n - 1 - j))) = μ ^ (2 * (j + 1)) := by
      congr 1
      omega
    _ = μ ^ 2 * (μ ^ 2) ^ j := by
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, ← pow_mul]

/-- `Cₙ` is uniformly bounded in dimension for `0 ≤ μ < 1`. -/
theorem equiC_uniform_bound {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ < 1)
    (n : ℕ) :
    equiC μ n ≤ μ ^ 2 / (1 - μ ^ 2) := by
  have hsq0 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hsq1 : μ ^ 2 < 1 := by nlinarith
  have hsqne : μ ^ 2 ≠ 1 := ne_of_lt hsq1
  rw [equiC_finite_formula]
  calc
    (∑ j : Fin n, μ ^ (2 * (n - j.val)) * (1 - μ ^ j.val) ^ 2) ≤
        ∑ j : Fin n, μ ^ (2 * (n - j.val)) := by
      apply Finset.sum_le_sum
      intro j _
      have hp0 : 0 ≤ μ ^ j.val := pow_nonneg hμ _
      have hp1 : μ ^ j.val ≤ 1 := pow_le_one₀ hμ hμ1.le
      have hone : (1 - μ ^ j.val) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_right (pow_nonneg hμ _) hone
    _ = μ ^ 2 * ∑ j : Fin n, (μ ^ 2) ^ j.val :=
      equiReverseGeometricSum μ n
    _ = μ ^ 2 * ((1 - (μ ^ 2) ^ n) / (1 - μ ^ 2)) := by
      rw [fin_geom_sum (μ ^ 2) n hsqne]
    _ ≤ μ ^ 2 / (1 - μ ^ 2) := by
      have hden : 0 < 1 - μ ^ 2 := sub_pos.mpr hsq1
      have hpown : 0 ≤ (μ ^ 2) ^ n := pow_nonneg hsq0 n
      calc
        μ ^ 2 * ((1 - (μ ^ 2) ^ n) / (1 - μ ^ 2)) =
            (μ ^ 2 * (1 - (μ ^ 2) ^ n)) / (1 - μ ^ 2) := by ring
        _ ≤ μ ^ 2 / (1 - μ ^ 2) := by
          apply (div_le_div_iff_of_pos_right hden).2
          nlinarith

/-- The normalized column statistic vanishes. -/
theorem equiC_normalized_tendsto {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (fun n : ℕ => equiC μ n / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hupper : Tendsto
      (fun n : ℕ => (μ ^ 2 / (1 - μ ^ 2)) * ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    convert (tendsto_const_nhds.mul hinv) using 1 <;> ring
  apply squeeze_zero'
  · filter_upwards [eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
    exact div_nonneg (equiC_nonneg μ n) (by positivity)
  · filter_upwards [eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
    have hnpos : (0 : ℝ) < n := by positivity
    calc
      equiC μ n / (n : ℝ) ≤
          (μ ^ 2 / (1 - μ ^ 2)) / (n : ℝ) :=
        (div_le_div_iff_of_pos_right hnpos).2
          (equiC_uniform_bound hμ hμ1 n)
      _ = (μ ^ 2 / (1 - μ ^ 2)) * ((1 : ℝ) / (n : ℝ)) := by ring
  · exact hupper

/-- Geometric prefix through exponent `i`. -/
def equiGeomPrefix (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (i + 1), μ ^ s

/-- The same prefix for the squared ratio. -/
def equiGeomSqPrefix (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (i + 1), (μ ^ 2) ^ s

theorem equiGeomPrefix_closed (μ : ℝ) (i : ℕ) (hμ1 : μ ≠ 1) :
    equiGeomPrefix μ i = (1 - μ ^ (i + 1)) / (1 - μ) := by
  unfold equiGeomPrefix
  have hden : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
  apply (eq_div_iff hden).2
  exact geom_sum_mul_neg μ (i + 1)

theorem equiGeomPrefix_tendsto {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (equiGeomPrefix μ) atTop (𝓝 (1 / (1 - μ))) := by
  have hp : Tendsto (fun i : ℕ => μ ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hμ hμ1
  have hp1 : Tendsto (fun i : ℕ => μ ^ (i + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using hp.mul_const μ
  have hclosed : (equiGeomPrefix μ) =ᶠ[atTop]
      fun i => (1 - μ ^ (i + 1)) / (1 - μ) :=
    Eventually.of_forall (fun i => equiGeomPrefix_closed μ i (ne_of_lt hμ1))
  apply Tendsto.congr' hclosed.symm
  convert (tendsto_const_nhds.sub hp1).div_const (1 - μ) using 1 <;> ring

theorem equiGeomSqPrefix_tendsto {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (equiGeomSqPrefix μ) atTop (𝓝 (1 / (1 - μ ^ 2))) := by
  have hsq0 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hsq1 : μ ^ 2 < 1 := by nlinarith
  change Tendsto (equiGeomPrefix (μ ^ 2)) atTop (𝓝 (1 / (1 - μ ^ 2)))
  exact equiGeomPrefix_tendsto hsq0 hsq1

/-- Algebraic cancellation within one row of `Aₙ`: the two copies of the
`μ^(2i)` multiplicity add to exactly `n`. -/
theorem equiARow_decomposition (μ : ℝ) {n i : ℕ} (hi : i < n) :
    (∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) +
        (n - (i + 1) : ℕ) * μ ^ (2 * i) =
      equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
        (n : ℝ) * (μ ^ 2) ^ i := by
  have hpow (s : ℕ) : (μ ^ s) ^ 2 = (μ ^ 2) ^ s := by
    rw [← pow_mul, Nat.mul_comm s 2, pow_mul]
  have hexpand :
      (∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) =
        equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
          (i + 1 : ℕ) * (μ ^ 2) ^ i := by
    unfold equiGeomSqPrefix equiGeomPrefix
    simp_rw [show ∀ s : ℕ, (μ ^ s - μ ^ i) ^ 2 =
        (μ ^ 2) ^ s - 2 * μ ^ i * μ ^ s + (μ ^ 2) ^ i by
      intro s
      rw [← hpow s, ← hpow i]
      ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.mul_sum]
  rw [hexpand]
  have hnat : i + 1 + (n - (i + 1)) = n := by omega
  have hcast : ((i + 1 : ℕ) : ℝ) + (n - (i + 1) : ℕ) = (n : ℝ) := by
    exact_mod_cast hnat
  rw [show μ ^ (2 * i) = (μ ^ 2) ^ i by rw [pow_mul]]
  calc
    equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
          ↑(i + 1) * (μ ^ 2) ^ i + ↑(n - (i + 1)) * (μ ^ 2) ^ i =
        equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
          (↑(i + 1) + ↑(n - (i + 1))) * (μ ^ 2) ^ i := by ring
    _ = equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
          (n : ℝ) * (μ ^ 2) ^ i := by rw [hcast]

/-- Exact decomposition of `Aₙ` into two Cesaro averages and one geometric
sum. -/
theorem equiA_cesaro_decomposition (μ : ℝ) (n : ℕ) :
    equiA μ n = (1 - μ) ^ 2 *
      ((∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) -
        2 * (∑ i ∈ Finset.range n,
          μ ^ i * equiGeomPrefix μ i) +
        (n : ℝ) * (∑ i ∈ Finset.range n, (μ ^ 2) ^ i)) := by
  rw [equiA_finite_formula]
  congr 1
  calc
    (∑ i : Fin n,
        ((∑ s ∈ Finset.range (i.val + 1), (μ ^ s - μ ^ i.val) ^ 2) +
          ↑(n - (i.val + 1)) * μ ^ (2 * i.val))) =
        ∑ i ∈ Finset.range n,
          ((∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) +
            ↑(n - (i + 1)) * μ ^ (2 * i)) := by
      exact Fin.sum_univ_eq_sum_range
        (fun i => (∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) +
          ↑(n - (i + 1)) * μ ^ (2 * i)) n
    _ = ∑ i ∈ Finset.range n,
        ((∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) +
          ↑(n - (i + 1)) * μ ^ (2 * i)) := rfl
    _ = ∑ i ∈ Finset.range n,
        (equiGeomSqPrefix μ i - 2 * μ ^ i * equiGeomPrefix μ i +
          (n : ℝ) * (μ ^ 2) ^ i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact equiARow_decomposition μ (Finset.mem_range.mp hi)
    _ = (∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) -
        2 * (∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i) +
        (n : ℝ) * (∑ i ∈ Finset.range n, (μ ^ 2) ^ i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum]
      ring

/-- Ordinary finite geometric sums converge to their infinite sum. -/
theorem equiGeomRange_tendsto {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, q ^ i) atTop
      (𝓝 (1 / (1 - q))) := by
  have hp : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq1)
  have heq : (fun n : ℕ => ∑ i ∈ Finset.range n, q ^ i) =ᶠ[atTop]
      fun n => (1 - q ^ n) / (1 - q) := by
    apply Eventually.of_forall
    intro n
    apply (eq_div_iff hden).2
    exact geom_sum_mul_neg q n
  apply Tendsto.congr' heq.symm
  convert (tendsto_const_nhds.sub hp).div_const (1 - q) using 1 <;> ring

/-- Exact normalized limit of the Frobenius statistic. -/
theorem equiA_normalized_tendsto {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ < 1) :
    Tendsto (fun n : ℕ => equiA μ n / (n : ℝ)) atTop
      (𝓝 (2 * ((1 - μ) / (1 + μ)))) := by
  let L : ℝ := 1 / (1 - μ ^ 2)
  have hsq0 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hsq1 : μ ^ 2 < 1 := by nlinarith
  have hsqp : Tendsto (equiGeomSqPrefix μ) atTop (𝓝 L) := by
    simpa [L] using equiGeomSqPrefix_tendsto hμ hμ1
  have hcesSq : Tendsto
      (fun n : ℕ => ((n : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) atTop (𝓝 L) :=
    hsqp.cesaro
  have hp : Tendsto (fun i : ℕ => μ ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hμ hμ1
  have hprefix := equiGeomPrefix_tendsto hμ hμ1
  have hcross : Tendsto
      (fun i : ℕ => μ ^ i * equiGeomPrefix μ i) atTop (𝓝 0) := by
    convert hp.mul hprefix using 1 <;> ring
  have hcesCross : Tendsto
      (fun n : ℕ => ((n : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i)
      atTop (𝓝 0) := by
    simpa using hcross.cesaro
  have hgeom : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (μ ^ 2) ^ i)
      atTop (𝓝 L) := by
    simpa [L] using equiGeomRange_tendsto hsq0 hsq1
  have htwocross : Tendsto
      (fun n : ℕ => 2 * (((n : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i))
      atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul hcesCross using 1 <;> ring
  have hinside : Tendsto
      (fun n : ℕ =>
        ((n : ℝ)⁻¹) * (∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) -
          2 * (((n : ℝ)⁻¹) *
            ∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i) +
          ∑ i ∈ Finset.range n, (μ ^ 2) ^ i)
      atTop (𝓝 (2 * L)) := by
    convert (hcesSq.sub htwocross).add hgeom using 1 <;> ring
  have hscaled : Tendsto
      (fun n : ℕ => (1 - μ) ^ 2 *
        (((n : ℝ)⁻¹) * (∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) -
          2 * (((n : ℝ)⁻¹) *
            ∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i) +
          ∑ i ∈ Finset.range n, (μ ^ 2) ^ i))
      atTop (𝓝 ((1 - μ) ^ 2 * (2 * L))) := by
    exact tendsto_const_nhds.mul hinside
  have heq : (fun n : ℕ => equiA μ n / (n : ℝ)) =ᶠ[atTop]
      fun n => (1 - μ) ^ 2 *
        (((n : ℝ)⁻¹) * (∑ i ∈ Finset.range n, equiGeomSqPrefix μ i) -
          2 * (((n : ℝ)⁻¹) *
            ∑ i ∈ Finset.range n, μ ^ i * equiGeomPrefix μ i) +
          ∑ i ∈ Finset.range n, (μ ^ 2) ^ i) := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [equiA_cesaro_decomposition]
    field_simp [hn0]
  apply Tendsto.congr' heq.symm
  convert hscaled using 1
  congr 1
  have hminus : 1 - μ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hμ1)
  have hplus : 1 + μ ≠ 0 := by nlinarith
  have hsqminus : 1 - μ ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsq1)
  simp only [L]
  field_simp [hminus, hplus, hsqminus] <;> ring

/-- All four coefficients of the exact finite covariance recursion converge
to the limiting rank-one map used in the lower-bound proof. -/
theorem equiCoefficients_tendsto
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (equiCoeffA μ) atTop (𝓝 (rho μ)) ∧
      Tendsto (equiCoeffBHat μ) atTop (𝓝 (rho μ)) ∧
      Tendsto (equiCoeffCHat μ) atTop (𝓝 0) ∧
      Tendsto (equiCoeffD μ) atTop (𝓝 0) := by
  apply equiCoefficients_tendsto_of_normalized_statistics μ (rho μ)
  · simpa [rho] using equiA_normalized_tendsto hμ.le hμ1
  · exact equiB_normalized_tendsto hμ hμ1
  · exact equiC_normalized_tendsto hμ.le hμ1
  · exact equiD_normalized_tendsto hμ hμ1

/-- End of the finite-to-limit scalar chain for a fixed number of epochs. -/
theorem equiRescaledCovarianceIter_slow_rho_tendsto
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (K : ℕ) :
    Tendsto (fun n => equiRescaledCovarianceIter μ n K (1, 0)) atTop
      (𝓝 ((rho μ) ^ K, 0)) := by
  obtain ⟨ha, hb, hc, hd⟩ := equiCoefficients_tendsto hμ hμ1
  exact equiRescaledCovarianceIter_slow_limit μ (rho μ) ha hb hc hd K

/-! ## Exact simplex family and the worst-case endpoint -/

/-- Linearity of the exact finite trajectory expectation.  The local prefix
keeps this module independent of similarly named lemmas in the RCD audit. -/
theorem equiFiniteMarkovAverage_add
    {ι X : Type*} [Fintype ι]
    (step : ι → X → X) (F G : X → ℝ) : ∀ K x,
    finiteMarkovAverage step K (fun y => F y + G y) x =
      finiteMarkovAverage step K F x +
        finiteMarkovAverage step K G x := by
  intro K
  induction K with
  | zero => intro x; rfl
  | succ K ih =>
      intro x
      simp only [finiteMarkovAverage_succ, ih]
      exact finiteUniformAverage_add _ _

/-- Exact finite trajectory expectations commute with finite sums. -/
theorem equiFiniteMarkovAverage_sum
    {ι κ X : Type*} [Fintype ι] [Fintype κ]
    (step : ι → X → X) (F : κ → X → ℝ) : ∀ K x,
    finiteMarkovAverage step K (fun y => ∑ k, F k y) x =
      ∑ k, finiteMarkovAverage step K (F k) x := by
  intro K
  induction K with
  | zero => intro x; rfl
  | succ K ih =>
      intro x
      simp only [finiteMarkovAverage_succ, ih]
      exact (finiteUniformAverage_sum
        (fun i => fun k => finiteMarkovAverage step K (F k) (step i x))).symm

/-- Exact finite trajectory expectations respect pointwise identities. -/
theorem equiFiniteMarkovAverage_congr
    {ι X : Type*} [Fintype ι]
    (step : ι → X → X) {F G : X → ℝ}
    (hFG : ∀ x, F x = G x) : ∀ K x,
    finiteMarkovAverage step K F x =
      finiteMarkovAverage step K G x := by
  intro K
  induction K with
  | zero => exact hFG
  | succ K ih =>
      intro x
      simp only [finiteMarkovAverage_succ]
      congr 1
      funext i
      exact ih (step i x)

/-- The trace of the expected outer product is the exact expected squared
Euclidean norm of the actual nested RPCD trajectory. -/
theorem trace_equiPermutationExpectedOuter {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : Fin n → ℝ) :
    Matrix.trace (equiPermutationExpectedOuter μ K x) =
      finiteMarkovAverage (equiPermutationEpochStep μ) K equiNormSq x := by
  unfold Matrix.trace Matrix.diag equiPermutationExpectedOuter equiNormSq
  rw [equiFiniteMarkovAverage_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext y
  ring

/-- The total sum of the expected outer product is the exact expected square
of the coordinate sum of the actual nested RPCD trajectory. -/
theorem matrixTotal_equiPermutationExpectedOuter {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : Fin n → ℝ) :
    matrixTotal (equiPermutationExpectedOuter μ K x) =
      finiteMarkovAverage (equiPermutationEpochStep μ) K
        (fun y => (equiVecSum y) ^ 2) x := by
  rw [matrixTotal_eq_double_sum]
  unfold equiPermutationExpectedOuter
  calc
    (∑ i, ∑ j,
        finiteMarkovAverage (equiPermutationEpochStep μ) K
          (fun y => y i * y j) x) =
        ∑ i, finiteMarkovAverage (equiPermutationEpochStep μ) K
          (fun y => ∑ j, y i * y j) x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (equiFiniteMarkovAverage_sum
        (equiPermutationEpochStep μ) (fun j y => y i * y j) K x).symm
    _ = finiteMarkovAverage (equiPermutationEpochStep μ) K
        (fun y => ∑ i, ∑ j, y i * y j) x := by
      exact (equiFiniteMarkovAverage_sum
        (equiPermutationEpochStep μ) (fun i y => ∑ j, y i * y j) K x).symm
    _ = finiteMarkovAverage (equiPermutationEpochStep μ) K
        (fun y => (equiVecSum y) ^ 2) x := by
      apply equiFiniteMarkovAverage_congr
      intro y
      unfold equiVecSum
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring

/-- Exact expected equicorrelation energy after `K` independent random
permutation epochs. -/
def equiPermutationExpectedEnergy {n : ℕ} (μ : ℝ) (K : ℕ)
    (x : Fin n → ℝ) : ℝ :=
  finiteMarkovAverage (equiPermutationEpochStep μ) K (equiEnergy μ) x

/-- Identification of the actual expected energy with the two moments of the
expected outer-product matrix. -/
theorem equiPermutationExpectedEnergy_eq_outer_moments {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : Fin n → ℝ) :
    equiPermutationExpectedEnergy μ K x =
      μ * Matrix.trace (equiPermutationExpectedOuter μ K x) +
        (1 - μ) * matrixTotal (equiPermutationExpectedOuter μ K x) := by
  unfold equiPermutationExpectedEnergy
  rw [show equiEnergy μ = fun y : Fin n → ℝ =>
      μ * equiNormSq y + (1 - μ) * (equiVecSum y) ^ 2 by rfl]
  rw [equiFiniteMarkovAverage_add,
    finiteMarkovAverage_mul, finiteMarkovAverage_mul,
    trace_equiPermutationExpectedOuter,
    matrixTotal_equiPermutationExpectedOuter]

/-- Trace commutes with a finite uniform matrix average. -/
theorem trace_finiteUniformMatrixAverage
    {ι : Type*} [Fintype ι] {n : ℕ}
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (finiteUniformMatrixAverage F) =
      finiteUniformAverage (fun a => Matrix.trace (F a)) := by
  unfold Matrix.trace Matrix.diag finiteUniformMatrixAverage
  exact finiteUniformAverage_sum (fun a i => F a i i)

/-- The total matrix sum commutes with a finite uniform matrix average. -/
theorem matrixTotal_finiteUniformMatrixAverage
    {ι : Type*} [Fintype ι] {n : ℕ}
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    matrixTotal (finiteUniformMatrixAverage F) =
      finiteUniformAverage (fun a => matrixTotal (F a)) := by
  simp_rw [matrixTotal_eq_double_sum]
  unfold finiteUniformMatrixAverage
  calc
    (∑ i, ∑ j, finiteUniformAverage (fun a => F a i j)) =
        ∑ i, finiteUniformAverage (fun a => ∑ j, F a i j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact finiteUniformAverage_sum (fun a j => F a i j)
    _ = finiteUniformAverage (fun a => ∑ i, ∑ j, F a i j) :=
      finiteUniformAverage_sum (fun a i => ∑ j, F a i j)

/-- Averaging exact expected energies over a finite family is equivalent to
taking the energy moments of its averaged expected outer product. -/
theorem finiteAverage_expectedEnergy_eq_outer_moments
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (μ : ℝ) (K : ℕ) (x : ι → Fin n → ℝ) :
    finiteUniformAverage
        (fun a => equiPermutationExpectedEnergy μ K (x a)) =
      μ * Matrix.trace (finiteUniformMatrixAverage
        (fun a => equiPermutationExpectedOuter μ K (x a))) +
      (1 - μ) * matrixTotal (finiteUniformMatrixAverage
        (fun a => equiPermutationExpectedOuter μ K (x a))) := by
  simp_rw [equiPermutationExpectedEnergy_eq_outer_moments]
  rw [finiteUniformAverage_add, finiteUniformAverage_mul,
    finiteUniformAverage_mul, trace_finiteUniformMatrixAverage,
    matrixTotal_finiteUniformMatrixAverage]

/-- The covariance of the finite regular-simplex initialization is exactly
the slow-mode covariance `(u,v)=(1/n,0)`. -/
theorem simplexCovariance_eq_covarianceUV {n : ℕ} (hn : 2 ≤ n) :
    simplexCovariance n = equiCovarianceUV n (1 / (n : ℝ)) 0 := by
  ext i j
  rw [simplexCovariance_apply hn]
  unfold equiCovarianceUV equiExchangeableCovariance
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hn0, hn1] <;> ring

/-- The entrywise matrix average of the simplex outer products is its
covariance by definition. -/
theorem finiteUniformMatrixAverage_simplex_outer (n : ℕ) :
    finiteUniformMatrixAverage
        (fun i : Fin n => Matrix.vecMulVec (simplexInit i) (simplexInit i)) =
      simplexCovariance n := by
  rfl

/-- Exact finite-dimensional averaged outer product after `K` epochs from
the simplex family. -/
theorem simplexExpectedOuter_average_exact {n : ℕ} (hn : 2 ≤ n)
    (μ : ℝ) (K : ℕ) :
    finiteUniformMatrixAverage
        (fun i : Fin n =>
          equiPermutationExpectedOuter μ K (simplexInit i)) =
      let uv := equiCovarianceIter μ n K (1 / (n : ℝ), 0)
      equiCovarianceUV n uv.1 uv.2 := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [finiteMatrixAverage_expectedOuter_eq_covarianceIter,
    finiteUniformMatrixAverage_simplex_outer,
    simplexCovariance_eq_covarianceUV hn,
    equiPermutationCovarianceIter_covarianceUV hn]

/-- Exact finite-dimensional averaged expected energy from the simplex
family, written in the rescaled covariance coordinates. -/
theorem simplexExpectedEnergy_average_exact {n : ℕ} (hn : 2 ≤ n)
    (μ : ℝ) (K : ℕ) :
    finiteUniformAverage
        (fun i : Fin n =>
          equiPermutationExpectedEnergy μ K (simplexInit i)) =
      let pq := equiRescaledCovarianceIter μ n K (1, 0)
      μ * pq.1 + (1 - μ) * pq.2 := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let uv := equiCovarianceIter μ n K (1 / (n : ℝ), 0)
  let pq := equiRescaledCovarianceIter μ n K (1, 0)
  have houter := simplexExpectedOuter_average_exact hn μ K
  have havg := finiteAverage_expectedEnergy_eq_outer_moments
    (ι := Fin n) μ K (fun i => simplexInit i)
  rw [houter, trace_equiCovarianceUV hn,
    matrixTotal_equiCovarianceUV hn] at havg
  have hscale : ((n : ℝ) * uv.1, (n : ℝ) ^ 2 * uv.2) = pq := by
    have h := equiCovarianceIter_rescaled hn μ K 1 0
    simpa [uv, pq] using h
  have hfst := congrArg Prod.fst hscale
  have hsnd := congrArg Prod.snd hscale
  simp only at hfst hsnd
  change (n : ℝ) *
      (equiCovarianceIter μ n K (1 / (n : ℝ), 0)).1 = pq.1 at hfst
  change (n : ℝ) ^ 2 *
      (equiCovarianceIter μ n K (1 / (n : ℝ), 0)).2 = pq.2 at hsnd
  rw [hfst, hsnd] at havg
  simpa [pq] using havg

/-- Average of the actual relative expected energy over the simplex family. -/
def simplexAverageExpectedRatio (μ : ℝ) (K n : ℕ) : ℝ :=
  finiteUniformAverage (fun i : Fin n =>
    equiPermutationExpectedEnergy μ K (simplexInit i) / μ)

/-- Exact finite-dimensional formula for the simplex averaged relative
expected energy. -/
theorem simplexAverageExpectedRatio_exact {n : ℕ} (hn : 2 ≤ n)
    {μ : ℝ} (hμ : μ ≠ 0) (K : ℕ) :
    simplexAverageExpectedRatio μ K n =
      let pq := equiRescaledCovarianceIter μ n K (1, 0)
      (μ * pq.1 + (1 - μ) * pq.2) / μ := by
  have havg := simplexExpectedEnergy_average_exact hn μ K
  unfold simplexAverageExpectedRatio
  calc
    finiteUniformAverage (fun i : Fin n =>
        equiPermutationExpectedEnergy μ K (simplexInit i) / μ) =
        μ⁻¹ * finiteUniformAverage (fun i : Fin n =>
          equiPermutationExpectedEnergy μ K (simplexInit i)) := by
      rw [← finiteUniformAverage_mul]
      congr 1
      funext i
      rw [inv_mul_eq_div]
    _ = (μ * (equiRescaledCovarianceIter μ n K (1, 0)).1 +
        (1 - μ) * (equiRescaledCovarianceIter μ n K (1, 0)).2) / μ := by
      rw [havg]
      field_simp [hμ]

/-- The exact simplex averaged expected-energy ratio converges, for every
fixed epoch count, to the slow factor `rho(μ)^K`. -/
theorem simplexAverageExpectedRatio_tendsto
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (K : ℕ) :
    Tendsto (fun n => simplexAverageExpectedRatio μ K n) atTop
      (𝓝 ((rho μ) ^ K)) := by
  have hpq := equiRescaledCovarianceIter_slow_rho_tendsto hμ hμ1 K
  rw [nhds_prod_eq] at hpq
  have hp : Tendsto
      (fun n => (equiRescaledCovarianceIter μ n K (1, 0)).1)
      atTop (𝓝 ((rho μ) ^ K)) := hpq.fst
  have hq : Tendsto
      (fun n => (equiRescaledCovarianceIter μ n K (1, 0)).2)
      atTop (𝓝 0) := hpq.snd
  have hformula : Tendsto
      (fun n =>
        (μ * (equiRescaledCovarianceIter μ n K (1, 0)).1 +
          (1 - μ) * (equiRescaledCovarianceIter μ n K (1, 0)).2) / μ)
      atTop (𝓝 ((rho μ) ^ K)) := by
    have hpμ : Tendsto
        (fun n => μ * (equiRescaledCovarianceIter μ n K (1, 0)).1)
        atTop (𝓝 (μ * (rho μ) ^ K)) :=
      tendsto_const_nhds.mul hp
    have hqμ : Tendsto
        (fun n => (1 - μ) *
          (equiRescaledCovarianceIter μ n K (1, 0)).2)
        atTop (𝓝 ((1 - μ) * 0)) :=
      tendsto_const_nhds.mul hq
    have h := (hpμ.add hqμ).div_const μ
    have hlim :
        (μ * (rho μ) ^ K + (1 - μ) * 0) / μ = (rho μ) ^ K := by
      field_simp [hμ.ne']
      ring
    rw [hlim] at h
    exact h
  apply Tendsto.congr'
    (show (fun n =>
        (μ * (equiRescaledCovarianceIter μ n K (1, 0)).1 +
          (1 - μ) * (equiRescaledCovarianceIter μ n K (1, 0)).2) / μ) =ᶠ[atTop]
      (fun n => simplexAverageExpectedRatio μ K n) by
      filter_upwards [eventually_atTop.2 ⟨2, fun _ hn => hn⟩] with n hn
      exact (simplexAverageExpectedRatio_exact hn hμ.ne' K).symm)
  exact hformula

/-- Any number strictly below the slow limit is attained by an actual
deterministic unit initialization in the zero-sum subspace, in some finite
dimension. -/
theorem exists_simplex_rpcd_ratio_gt
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (K : ℕ) {R : ℝ}
    (hR : R < (rho μ) ^ K) :
    ∃ (n : ℕ) (i : Fin n),
      2 ≤ n ∧
      equiNormSq (simplexInit i) = 1 ∧
      equiVecSum (simplexInit i) = 0 ∧
      R < equiPermutationExpectedEnergy μ K (simplexInit i) /
        equiEnergy μ (simplexInit i) := by
  have hlim := simplexAverageExpectedRatio_tendsto hμ hμ1 K
  have hevent : ∀ᶠ n : ℕ in atTop,
      R < simplexAverageExpectedRatio μ K n :=
    hlim.eventually_const_lt hR
  obtain ⟨n, havg, hn⟩ :=
    (hevent.and (eventually_atTop.2 ⟨2, fun _ hn => hn⟩)).exists
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let F : (Fin n → ℝ) → ℝ := fun x =>
    equiPermutationExpectedEnergy μ K x / equiEnergy μ x
  obtain ⟨i, hi, hnorm, hsum⟩ := simplex_deterministic_selection hn F
  have havgF : finiteUniformAverage
      (fun j : Fin n => F (simplexInit j)) =
      simplexAverageExpectedRatio μ K n := by
    unfold F simplexAverageExpectedRatio
    congr 1
    funext j
    rw [simplexInit_energy hn μ j]
  exact ⟨n, i, hn, hnorm, hsum,
    lt_of_lt_of_le (havgF ▸ havg) hi⟩

/-- Consequently, every dimension-uniform relative expected-energy factor
valid on unit zero-sum starts is at least `rho(μ)^K`. -/
theorem rpcd_uniform_factor_ge_slow
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (K : ℕ) (R : ℝ)
    (hupper : ∀ {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ),
      equiNormSq x = 1 → equiVecSum x = 0 →
      equiPermutationExpectedEnergy μ K x / equiEnergy μ x ≤ R) :
    (rho μ) ^ K ≤ R := by
  by_contra hnot
  have hR : R < (rho μ) ^ K := lt_of_not_ge hnot
  obtain ⟨n, i, hn, hnorm, hsum, hgt⟩ :=
    exists_simplex_rpcd_ratio_gt hμ hμ1 K hR
  exact (not_lt_of_ge (hupper hn (simplexInit i) hnorm hsum)) hgt

end

end MergedRpcdAudit
