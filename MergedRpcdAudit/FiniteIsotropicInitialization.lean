import Mathlib
import MergedRpcdAudit.MinimaxBridges
import MergedRpcdAudit.EquicorrelationFull

/-!
# A finite isotropic initialization in the zero-sum subspace

The paper uses the uniform sphere in `1⊥`.  For the worst-case lower bound only
its isotropic covariance and deterministic-selection consequence are needed.
The `n` vertices of a regular simplex provide an exact finite replacement,
so this entire logical step can be checked using finite sums.
-/

namespace MergedRpcdAudit

open Matrix BigOperators

noncomputable section

/-- The `i`th centered coordinate vector `e_i - 1/n·1`. -/
def simplexRaw {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j ↦ (if j = i then 1 else 0) - (n : ℝ)⁻¹

/-- Scale the centered coordinate vectors to unit Euclidean norm. -/
def simplexInit {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) • simplexRaw i

theorem simplexRaw_vecSum {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    equiVecSum (simplexRaw i) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold equiVecSum simplexRaw
  simp [Finset.sum_sub_distrib, hn0]

theorem simplexRaw_normSq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    equiNormSq (simplexRaw i) = ((n : ℝ) - 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold equiNormSq simplexRaw
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Finset.mul_sum, hn0]
  field_simp [hn0]
  ring

theorem simplexInit_vecSum {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    equiVecSum (simplexInit i) = 0 := by
  unfold simplexInit equiVecSum
  simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hsum := simplexRaw_vecSum hn i
  unfold equiVecSum at hsum
  rw [hsum, mul_zero]

theorem simplexInit_normSq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    equiNormSq (simplexInit i) = 1 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hcast : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    linarith
  have hn' : 1 ≤ n := by omega
  have hratio : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
  unfold simplexInit equiNormSq
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sq_sqrt hratio]
  have hnorm := simplexRaw_normSq hn' i
  unfold equiNormSq at hnorm
  rw [hnorm]
  field_simp [ne_of_gt hn0, ne_of_gt hn1]

/-- Entrywise covariance of the finite uniform simplex family. -/
def simplexCovariance (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k ↦ finiteUniformAverage (fun i : Fin n ↦ simplexInit i j * simplexInit i k)

theorem sum_simplexRaw_products {n : ℕ} (hn : 1 ≤ n)
    (j k : Fin n) :
    ∑ i : Fin n, simplexRaw i j * simplexRaw i k =
      (if j = k then 1 else 0) - (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let a : ℝ := (n : ℝ)⁻¹
  have hj : ∑ i : Fin n, (if j = i then (1 : ℝ) else 0) = 1 := by simp
  have hk : ∑ i : Fin n, (if k = i then (1 : ℝ) else 0) = 1 := by simp
  have hjkprod : ∑ i : Fin n,
      (if j = i then (1 : ℝ) else 0) * (if k = i then 1 else 0) =
        (if j = k then 1 else 0) := by
    by_cases h : j = k
    · subst k
      simp
    · have hz : ∀ i : Fin n,
          (if j = i then (1 : ℝ) else 0) * (if k = i then 1 else 0) = 0 := by
        intro i
        by_cases hji : j = i
        · subst i
          simp [h, Ne.symm h]
        · simp [hji]
      simp_rw [hz]
      simp [h]
  calc
    ∑ i : Fin n, simplexRaw i j * simplexRaw i k =
        ∑ i : Fin n,
          ((if j = i then (1 : ℝ) else 0) * (if k = i then 1 else 0) -
            a * (if j = i then 1 else 0) -
            a * (if k = i then 1 else 0) + a ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [simplexRaw, a]
      ring
    _ = (if j = k then 1 else 0) - a - a + (n : ℝ) * a ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hjkprod, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, hj, hk]
      simp only [Finset.card_univ, Fintype.card_fin]
      ring
    _ = (if j = k then 1 else 0) - (n : ℝ)⁻¹ := by
      dsimp only [a]
      field_simp [hn0]
      ring

/-- Exact finite analogue of
`E[ξξᵀ] = (I - 11ᵀ/n)/(n-1)` for a uniform unit vector in `1⊥`. -/
theorem simplexCovariance_apply {n : ℕ} (hn : 2 ≤ n) (j k : Fin n) :
    simplexCovariance n j k =
      ((n : ℝ) - 1)⁻¹ *
        ((if j = k then 1 else 0) - (n : ℝ)⁻¹) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hcast : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    linarith
  have hn' : 1 ≤ n := by omega
  let s : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  unfold simplexCovariance finiteUniformAverage simplexInit
  simp only [Fintype.card_fin, Pi.smul_apply, smul_eq_mul]
  change (∑ i : Fin n, (s * simplexRaw i j) * (s * simplexRaw i k)) /
      (n : ℝ) = _
  rw [show (∑ i : Fin n, (s * simplexRaw i j) * (s * simplexRaw i k)) =
      s ^ 2 * ∑ i : Fin n, simplexRaw i j * simplexRaw i k by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [show s ^ 2 = (n : ℝ) / ((n : ℝ) - 1) by
    dsimp only [s]
    exact Real.sq_sqrt (by positivity)]
  rw [sum_simplexRaw_products hn' j k]
  field_simp [ne_of_gt hn0, ne_of_gt hn1]

/-- Every simplex vertex lies in `1⊥`, has unit norm, and hence has
constant equicorrelation energy `μ`. -/
theorem simplexInit_energy {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (i : Fin n) :
    equiEnergy mu (simplexInit i) = mu := by
  have hn' : 1 ≤ n := by omega
  unfold equiEnergy
  rw [simplexInit_normSq hn i, simplexInit_vecSum hn' i]
  ring

/-- A finite average of relative expected errors over the simplex family is
attained (or exceeded) by one deterministic unit initialization in `1⊥`. -/
theorem simplex_deterministic_selection {n : ℕ} (hn : 2 ≤ n)
    (F : (Fin n → ℝ) → ℝ) :
    ∃ i : Fin n,
      finiteUniformAverage (fun j : Fin n ↦ F (simplexInit j)) ≤
        F (simplexInit i) ∧
      equiNormSq (simplexInit i) = 1 ∧
      equiVecSum (simplexInit i) = 0 := by
  have hn' : 1 ≤ n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := finiteUniformAverage_le_some
    (fun j : Fin n ↦ F (simplexInit j))
  exact ⟨i, hi, simplexInit_normSq hn i, simplexInit_vecSum hn' i⟩

end

end MergedRpcdAudit
