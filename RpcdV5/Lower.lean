import Mathlib

/-!
# The fixed three-dimensional RPCD lower example in manuscript v5

This file reconstructs the quadratic function and its actual coordinate
gradient updates.  The six possible permutations are enumerated bijectively,
and finite independent epoch expectations are computed exactly for every
number of epochs.  No contraction estimate is assumed.
-/

namespace RpcdV5

open scoped BigOperators ContDiff
open Matrix

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev SparseVec := Fin 3 → ℝ

def sparseQ (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, r, 0; r, 1, 0; 0, 0, 1]

def sparseFunction (r : ℝ) (x : SparseVec) : ℝ :=
  (x 0 ^ 2 + 2 * r * x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2) / 2

def sparseGradient (r : ℝ) (x : SparseVec) : SparseVec :=
  ![x 0 + r * x 1, r * x 0 + x 1, x 2]

def sparseU (r : ℝ) : SparseVec := ![1, -r, 0]
def sparseV (r : ℝ) : SparseVec := ![r, -1, 0]

def sparseBeta (r : ℝ) : ℝ := (r ^ 2 + r ^ 4) / 2

theorem sparseFunction_matrix (r : ℝ) (x : SparseVec) :
    sparseFunction r x = (∑ i, x i * (sparseQ r *ᵥ x) i) / 2 := by
  simp [sparseFunction, sparseQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem sparseGradient_matrix (r : ℝ) (x : SparseVec) :
    sparseGradient r x = sparseQ r *ᵥ x := by
  ext i
  fin_cases i <;> simp [sparseGradient, sparseQ, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

theorem sparseFunction_contDiff (r : ℝ) : ContDiff ℝ ∞ (sparseFunction r) := by
  unfold sparseFunction
  fun_prop

theorem sparseFunction_hasFDerivAt (r : ℝ) (x : SparseVec) :
    HasFDerivAt (sparseFunction r)
      (∑ i : Fin 3, sparseGradient r x i •
        (ContinuousLinearMap.proj i : SparseVec →L[ℝ] ℝ)) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have h := ((((h0.pow 2).add ((h0.const_mul (2 * r)).mul h1)).add
    (h1.pow 2)).add (h2.pow 2)).const_mul (1 / 2 : ℝ)
  convert! h using 1
  · funext y
    simp [sparseFunction]
    ring
  · ext v
    simp [sparseGradient, Fin.sum_univ_succ]
    ring

theorem sparseFunction_expansion (r : ℝ) (x y : SparseVec) :
    sparseFunction r y = sparseFunction r x +
      (∑ i, sparseGradient r x i * (y i - x i)) + sparseFunction r (y - x) := by
  simp [sparseFunction, sparseGradient, Fin.sum_univ_succ]
  ring

theorem sparseFunction_strongConvexity (r : ℝ) (hr : 0 ≤ r)
    (x y : SparseVec) :
    sparseFunction r x + (∑ i, sparseGradient r x i * (y i - x i)) +
      ((1 - r) / 2) * (∑ i, (y i - x i) ^ 2) ≤ sparseFunction r y := by
  rw [sparseFunction_expansion r x y]
  have h0 := mul_nonneg hr (sq_nonneg ((y 0 - x 0) + (y 1 - x 1)))
  have h1 := mul_nonneg hr (sq_nonneg (y 2 - x 2))
  simp only [sparseFunction, Pi.sub_apply, Fin.sum_univ_succ] at *
  norm_num at *
  nlinarith

theorem sparseFunction_coordinateSmoothness (r : ℝ) (x : SparseVec)
    (i : Fin 3) (t : ℝ) :
    sparseFunction r (Function.update x i (x i + t)) =
      sparseFunction r x + t * sparseGradient r x i + t ^ 2 / 2 := by
  fin_cases i <;> simp [sparseFunction, sparseGradient, Function.update] <;> ring

theorem sparseFunction_strongConvexity_optimal (r c : ℝ)
    (hc : ∀ x y : SparseVec,
      sparseFunction r x + (∑ i, sparseGradient r x i * (y i - x i)) +
        (c / 2) * (∑ i, (y i - x i) ^ 2) ≤ sparseFunction r y) :
    c ≤ 1 - r := by
  have h := hc 0 ![1, -1, 0]
  norm_num [sparseFunction, sparseGradient, Fin.sum_univ_succ, Matrix.cons_val_two] at h
  linarith

theorem sparseFunction_zero (r : ℝ) : sparseFunction r 0 = 0 := by
  simp [sparseFunction]

theorem sparseFunction_pos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (x : SparseVec) (hx : x ≠ 0) : 0 < sparseFunction r x := by
  have h := sparseFunction_strongConvexity r hr 0 x
  have hs : 0 < ∑ i, x i ^ 2 := by
    apply Finset.sum_pos'
    · intro i _
      exact sq_nonneg _
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hx (funext hh)
      exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  simp [sparseFunction, sparseGradient, Fin.sum_univ_succ] at h
  unfold sparseFunction
  simp only [Fin.sum_univ_succ] at hs
  norm_num at hs
  nlinarith

def sparseCoordinateUpdate (r : ℝ) (i : Fin 3) (x : SparseVec) : SparseVec :=
  Function.update x i (x i - sparseGradient r x i)

def sparseEpochOrder (r : ℝ) (a b c : Fin 3) (x : SparseVec) : SparseVec :=
  sparseCoordinateUpdate r c (sparseCoordinateUpdate r b (sparseCoordinateUpdate r a x))

def sparseOrders : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

theorem sparseOrders_bijective (j : Fin 6) : Function.Bijective (sparseOrders j) := by
  fin_cases j <;> decide

def sparsePermutation (j : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (sparseOrders j) (sparseOrders_bijective j)

theorem sparsePermutation_bijective : Function.Bijective sparsePermutation := by
  decide

def sparsePermutationEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective sparsePermutation sparsePermutation_bijective

def sparseEpoch (r : ℝ) (σ : Equiv.Perm (Fin 3)) (x : SparseVec) : SparseVec :=
  sparseEpochOrder r (σ 0) (σ 1) (σ 2) x

theorem sparseFunction_U (r a : ℝ) :
    sparseFunction r (a • sparseU r) = a ^ 2 * (1 - r ^ 2) / 2 := by
  simp [sparseFunction, sparseU]
  ring

theorem sparseFunction_V (r a : ℝ) :
    sparseFunction r (a • sparseV r) = a ^ 2 * (1 - r ^ 2) / 2 := by
  simp [sparseFunction, sparseV]
  ring

theorem sparseEpoch_U (r a : ℝ) (j : Fin 6) :
    sparseEpoch r (sparsePermutation j) (a • sparseU r) =
      if j = 0 ∨ j = 1 ∨ j = 4 then (a * r ^ 2) • sparseU r
      else (a * r) • sparseV r := by
  ext i
  fin_cases j <;> fin_cases i <;>
    norm_num [sparseEpoch, sparseEpochOrder, sparseCoordinateUpdate, sparseGradient,
      sparsePermutation, sparseOrders, sparseU, sparseV, Function.update,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Fin.ext_iff] <;> ring

theorem sparseEpoch_V (r a : ℝ) (j : Fin 6) :
    sparseEpoch r (sparsePermutation j) (a • sparseV r) =
      if j = 0 ∨ j = 1 ∨ j = 4 then (a * r) • sparseU r
      else (a * r ^ 2) • sparseV r := by
  ext i
  fin_cases j <;> fin_cases i <;>
    norm_num [sparseEpoch, sparseEpochOrder, sparseCoordinateUpdate, sparseGradient,
      sparsePermutation, sparseOrders, sparseU, sparseV, Function.update,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Fin.ext_iff] <;> ring

/-- Exact expectation over independent uniform permutation epochs. -/
def sparseExpectedEnergy (r : ℝ) : ℕ → SparseVec → ℝ
  | 0, x => sparseFunction r x
  | K + 1, x => (∑ σ : Equiv.Perm (Fin 3),
      sparseExpectedEnergy r K (sparseEpoch r σ x)) / 6

theorem sparseExpectedEnergy_succ (r : ℝ) (K : ℕ) (x : SparseVec) :
    sparseExpectedEnergy r (K + 1) x =
      (∑ j : Fin 6, sparseExpectedEnergy r K (sparseEpoch r (sparsePermutation j) x)) / 6 := by
  change (∑ σ : Equiv.Perm (Fin 3), sparseExpectedEnergy r K (sparseEpoch r σ x)) / 6 = _
  congr 1
  exact (sparsePermutationEquiv.sum_comp
    (fun σ => sparseExpectedEnergy r K (sparseEpoch r σ x))).symm

theorem sparseExpectedEnergy_exact (r : ℝ) (K : ℕ) :
    (∀ a : ℝ, sparseExpectedEnergy r K (a • sparseU r) =
      sparseBeta r ^ K * sparseFunction r (a • sparseU r)) ∧
    (∀ a : ℝ, sparseExpectedEnergy r K (a • sparseV r) =
      sparseBeta r ^ K * sparseFunction r (a • sparseV r)) := by
  induction K with
  | zero => simp [sparseExpectedEnergy]
  | succ K ih =>
    constructor
    · intro a
      rw [sparseExpectedEnergy_succ]
      simp_rw [sparseEpoch_U]
      simp only [Fin.sum_univ_succ]
      norm_num only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_succ,
        Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
        or_true, true_or, or_false, false_or, ite_true, ite_false]
      simp only [ih.1, ih.2, sparseFunction_U, sparseFunction_V, sparseBeta, pow_succ]
      ring
    · intro a
      rw [sparseExpectedEnergy_succ]
      simp_rw [sparseEpoch_V]
      simp only [Fin.sum_univ_succ]
      norm_num only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_succ,
        Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
        or_true, true_or, or_false, false_or, ite_true, ite_false]
      simp only [ih.1, ih.2, sparseFunction_U, sparseFunction_V, sparseBeta, pow_succ]
      ring

theorem sparseExpectedRatio_exact (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    sparseExpectedEnergy r K (sparseU r) / sparseFunction r (sparseU r) =
      sparseBeta r ^ K := by
  have he := (sparseExpectedEnergy_exact r K).1 1
  simp only [one_smul] at he
  rw [he, mul_div_cancel_right₀]
  have hf := sparseFunction_U r 1
  simp only [one_smul, one_pow, one_mul] at hf
  rw [hf]
  nlinarith [mul_pos hr0 (sub_pos.mpr hr1)]

theorem sparseBeta_pos (r : ℝ) (hr : 0 < r) : 0 < sparseBeta r := by
  unfold sparseBeta
  positivity

theorem sparseBeta_lt_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : sparseBeta r < 1 := by
  have hr2 : r ^ 2 < 1 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1.le)]
  have hr4 : r ^ 4 < 1 := by
    have h := mul_lt_mul_of_pos_left hr2 (by nlinarith [sq_nonneg r] : 0 < 1 + r ^ 2)
    nlinarith
  unfold sparseBeta
  linarith

theorem sparseBeta_ge_cube (r : ℝ) : r ^ 3 ≤ sparseBeta r := by
  unfold sparseBeta
  nlinarith [sq_nonneg (r * (1 - r))]

def sparseAlpha (r : ℝ) : ℝ := (2 + r ^ 2) / 3

theorem sparseAlpha_mu (μ : ℝ) :
    sparseAlpha (1 - μ) = 1 - μ * (2 - μ) / 3 := by
  unfold sparseAlpha
  ring

theorem sparseCoordinateUpdate_U (r a : ℝ) (i : Fin 3) :
    sparseCoordinateUpdate r i (a • sparseU r) =
      if i = 0 then (a * r) • sparseV r else a • sparseU r := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [sparseCoordinateUpdate, sparseGradient, sparseU, sparseV,
      Function.update, Matrix.cons_val_two, Fin.ext_iff] <;> ring

theorem sparseCoordinateUpdate_V (r a : ℝ) (i : Fin 3) :
    sparseCoordinateUpdate r i (a • sparseV r) =
      if i = 1 then (a * r) • sparseU r else a • sparseV r := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [sparseCoordinateUpdate, sparseGradient, sparseU, sparseV,
      Function.update, Matrix.cons_val_two, Fin.ext_iff] <;> ring

/-- Exact expectation over independent uniform single-coordinate updates. -/
def sparseRcdExpectedEnergy (r : ℝ) : ℕ → SparseVec → ℝ
  | 0, x => sparseFunction r x
  | t + 1, x => (∑ i : Fin 3,
      sparseRcdExpectedEnergy r t (sparseCoordinateUpdate r i x)) / 3

theorem sparseRcdExpectedEnergy_exact (r : ℝ) (t : ℕ) :
    (∀ a : ℝ, sparseRcdExpectedEnergy r t (a • sparseU r) =
      sparseAlpha r ^ t * sparseFunction r (a • sparseU r)) ∧
    (∀ a : ℝ, sparseRcdExpectedEnergy r t (a • sparseV r) =
      sparseAlpha r ^ t * sparseFunction r (a • sparseV r)) := by
  induction t with
  | zero => simp [sparseRcdExpectedEnergy]
  | succ t ih =>
    constructor
    · intro a
      simp only [sparseRcdExpectedEnergy]
      simp_rw [sparseCoordinateUpdate_U]
      simp only [Fin.sum_univ_succ]
      norm_num only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_succ,
        Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
        or_true, true_or, or_false, false_or, ite_true, ite_false]
      simp only [ih.1, ih.2, sparseFunction_U, sparseFunction_V, sparseAlpha, pow_succ]
      ring
    · intro a
      simp only [sparseRcdExpectedEnergy]
      simp_rw [sparseCoordinateUpdate_V]
      simp only [Fin.sum_univ_succ]
      norm_num only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_succ,
        Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
        or_true, true_or, or_false, false_or, ite_true, ite_false]
      simp only [ih.1, ih.2, sparseFunction_U, sparseFunction_V, sparseAlpha, pow_succ]
      ring

theorem sparseRcdExpectedRatio_exact (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (K : ℕ) :
    sparseRcdExpectedEnergy (1 - μ) (3 * K) (sparseU (1 - μ)) /
      sparseFunction (1 - μ) (sparseU (1 - μ)) =
      (1 - μ * (2 - μ) / 3) ^ (3 * K) := by
  have he := (sparseRcdExpectedEnergy_exact (1 - μ) (3 * K)).1 1
  simp only [one_smul] at he
  rw [he, mul_div_cancel_right₀, sparseAlpha_mu]
  have hf := sparseFunction_U (1 - μ) 1
  simp only [one_smul, one_pow, one_mul] at hf
  rw [hf]
  nlinarith [mul_pos hμ0 (sub_pos.mpr hμ1)]

end
end RpcdV5
