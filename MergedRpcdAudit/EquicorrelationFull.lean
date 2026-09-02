import Mathlib
import MergedRpcdAudit.Counterexamples
import MergedRpcdAudit.CovarianceAlgebra
import MergedRpcdAudit.RcdAlgebra

/-!
# Exact equicorrelation sweeps and permutation conjugacy

This file supplies the finite-dimensional layer that is implicit in the
equicorrelation lower-bound arguments.  In particular, it defines the
equicorrelation matrix and its exact coordinate update, proves equivariance of
an arbitrary sweep under simultaneous relabelling, proves invariance of the
quadratic energy, and promotes the six-dimensional identity-order
counterexample to every permutation order.

The later sections record the manuscript's closed-form identity-order matrix
and verify its row/column sums and all four finite-dimensional statistics used
by the exchangeable covariance map.  The generic identification of that
closed form with `equiSweepMatrix` on the canonical order remains a stated
boundary; the recursively executed sweep and its permutation conjugacy are
proved independently, and the `6 x 6` instance is linked end to end.
-/

namespace MergedRpcdAudit

open Matrix BigOperators

section EquicorrelationKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [Field 𝕜]

/-- Sum of the coordinates of a finite vector. -/
def equiVecSum (x : ι → 𝕜) : 𝕜 := ∑ i, x i

/-- Squared algebraic Euclidean norm (over `ℝ` or `ℚ` in applications). -/
def equiNormSq (x : ι → 𝕜) : 𝕜 := ∑ i, (x i) ^ 2

/-- `Q = μ I + (1-μ) 11ᵀ`, written entrywise. -/
def equiQ (μ : 𝕜) : Matrix ι ι 𝕜 := fun i j =>
  μ * (if i = j then 1 else 0) + (1 - μ)

@[simp] theorem equiQ_diagonal (μ : 𝕜) (i : ι) :
    equiQ μ i i = 1 := by
  simp [equiQ]

theorem equiQ_offDiagonal (μ : 𝕜) {i j : ι} (hij : i ≠ j) :
    equiQ μ i j = 1 - μ := by
  simp [equiQ, hij]

theorem equiQ_symmetric (μ : 𝕜) :
    (equiQ (ι := ι) μ)ᵀ = equiQ (ι := ι) μ := by
  ext i j
  simp only [Matrix.transpose_apply, equiQ]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Exact action of the equicorrelation matrix. -/
theorem equiQ_mulVec (μ : 𝕜) (x : ι → 𝕜) (i : ι) :
    (equiQ μ *ᵥ x) i = μ * x i + (1 - μ) * equiVecSum x := by
  classical
  simp only [Matrix.mulVec, dotProduct, equiQ, equiVecSum]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp [← Finset.mul_sum]

/-- The exact coordinate-minimization update for unit-diagonal `equiQ μ`. -/
def equiUpdate (μ : 𝕜) (i : ι) (x : ι → 𝕜) : ι → 𝕜 :=
  Function.update x i ((1 - μ) * (x i - equiVecSum x))

theorem equiUpdate_eq_gradient_step (μ : 𝕜) (i : ι) (x : ι → 𝕜) :
    equiUpdate μ i x = Function.update x i (x i - (equiQ μ *ᵥ x) i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [equiUpdate, equiQ_mulVec]
    ring
  · simp [equiUpdate, h]

/-- Execute the listed coordinates from left to right. -/
def equiSweep (μ : 𝕜) : List ι → (ι → 𝕜) → (ι → 𝕜)
  | [], x => x
  | i :: order, x => equiSweep μ order (equiUpdate μ i x)

/-- Relabel a vector by a permutation: old coordinate `i` moves to `σ i`. -/
def permuteVec (σ : Equiv.Perm ι) (x : ι → 𝕜) : ι → 𝕜 :=
  fun j => x (σ.symm j)

@[simp] theorem permuteVec_apply (σ : Equiv.Perm ι) (x : ι → 𝕜) (j : ι) :
    permuteVec σ x j = x (σ.symm j) := rfl

@[simp] theorem permuteVec_refl (x : ι → 𝕜) :
    permuteVec (Equiv.refl ι) x = x := by
  rfl

theorem equiVecSum_permute (σ : Equiv.Perm ι) (x : ι → 𝕜) :
    equiVecSum (permuteVec σ x) = equiVecSum x := by
  simpa [equiVecSum, permuteVec] using (Equiv.sum_comp σ.symm x)

theorem equiNormSq_permute (σ : Equiv.Perm ι) (x : ι → 𝕜) :
    equiNormSq (permuteVec σ x) = equiNormSq x := by
  simpa [equiNormSq, permuteVec] using
    (Equiv.sum_comp σ.symm (fun i => (x i) ^ 2))

theorem equiUpdate_equivariant
    (μ : 𝕜) (σ : Equiv.Perm ι) (i : ι) (x : ι → 𝕜) :
    permuteVec σ (equiUpdate μ i x) =
      equiUpdate μ (σ i) (permuteVec σ x) := by
  funext j
  by_cases h : j = σ i
  · subst j
    simp [permuteVec, equiUpdate, equiVecSum_permute]
  · have h' : σ.symm j ≠ i := by
      intro heq
      apply h
      simpa using congrArg σ heq
    simp [permuteVec, equiUpdate, h, h']

/-- A whole coordinate sweep is conjugated by relabelling its order. -/
theorem equiSweep_equivariant
    (μ : 𝕜) (σ : Equiv.Perm ι) (order : List ι) (x : ι → 𝕜) :
    permuteVec σ (equiSweep μ order x) =
      equiSweep μ (order.map σ) (permuteVec σ x) := by
  induction order generalizing x with
  | nil => rfl
  | cons i order ih =>
      simp only [equiSweep, List.map_cons]
      rw [ih, equiUpdate_equivariant]

/-- The equicorrelation quadratic form in its two-moment decomposition. -/
def equiEnergy (μ : 𝕜) (x : ι → 𝕜) : 𝕜 :=
  μ * equiNormSq x + (1 - μ) * (equiVecSum x) ^ 2

theorem equiEnergy_eq_matrix (μ : 𝕜) (x : ι → 𝕜) :
    equiEnergy μ x = x ⬝ᵥ (equiQ μ *ᵥ x) := by
  classical
  rw [equiEnergy]
  simp only [dotProduct]
  simp_rw [equiQ_mulVec]
  calc
    μ * equiNormSq x + (1 - μ) * equiVecSum x ^ 2 =
        ∑ i, (μ * (x i) ^ 2 + (1 - μ) * equiVecSum x * x i) := by
          simp [equiNormSq, equiVecSum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          ring
    _ = ∑ i, x i * (μ * x i + (1 - μ) * equiVecSum x) := by
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem equiEnergy_permute (μ : 𝕜) (σ : Equiv.Perm ι) (x : ι → 𝕜) :
    equiEnergy μ (permuteVec σ x) = equiEnergy μ x := by
  simp [equiEnergy, equiVecSum_permute, equiNormSq_permute]

def equiOnes : ι → 𝕜 := fun _ => 1

@[simp] theorem permuteVec_ones (σ : Equiv.Perm ι) :
    permuteVec σ (equiOnes : ι → 𝕜) = equiOnes := by
  rfl

/-- For the invariant all-ones initialization, every permuted order has
exactly the same equicorrelation energy after one epoch. -/
theorem equiEnergy_permuted_order_ones
    (μ : 𝕜) (σ : Equiv.Perm ι) (order : List ι) :
    equiEnergy μ (equiSweep μ (order.map σ) equiOnes) =
      equiEnergy μ (equiSweep μ order equiOnes) := by
  calc
    equiEnergy μ (equiSweep μ (order.map σ) equiOnes) =
        equiEnergy μ (permuteVec σ (equiSweep μ order equiOnes)) := by
          congr 1
          symm
          simpa using equiSweep_equivariant μ σ order
            (equiOnes : ι → 𝕜)
    _ = equiEnergy μ (equiSweep μ order equiOnes) :=
      equiEnergy_permute μ σ _

/-- Matrix of one exact equicorrelation coordinate update. -/
def equiUpdateMatrix (μ : 𝕜) (i : ι) : Matrix ι ι 𝕜 := fun j k =>
  if j = i then
    (if k = i then 1 else 0) - equiQ μ i k
  else
    if j = k then 1 else 0

theorem equiUpdateMatrix_mulVec
    (μ : 𝕜) (i : ι) (x : ι → 𝕜) :
    equiUpdateMatrix μ i *ᵥ x = equiUpdate μ i x := by
  rw [equiUpdate_eq_gradient_step]
  funext j
  by_cases hji : j = i
  · subst j
    simp only [equiUpdateMatrix, if_pos, Matrix.mulVec, dotProduct,
      Function.update_self]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    simp
  · simp [equiUpdateMatrix, hji, Matrix.mulVec, dotProduct]

/-- Matrix of a left-to-right sweep. -/
def equiSweepMatrix (μ : 𝕜) : List ι → Matrix ι ι 𝕜
  | [] => 1
  | i :: order => equiSweepMatrix μ order * equiUpdateMatrix μ i

theorem equiSweepMatrix_mulVec
    (μ : 𝕜) (order : List ι) (x : ι → 𝕜) :
    equiSweepMatrix μ order *ᵥ x = equiSweep μ order x := by
  induction order generalizing x with
  | nil => simp [equiSweepMatrix, equiSweep]
  | cons i order ih =>
      rw [equiSweepMatrix, ← Matrix.mulVec_mulVec, equiUpdateMatrix_mulVec,
        ih, equiSweep]

/-- Permutation matrix for the convention used by `permuteVec`. -/
def equiPermMatrix (σ : Equiv.Perm ι) : Matrix ι ι 𝕜 := fun i j =>
  if i = σ j then 1 else 0

theorem equiPermMatrix_mulVec
    (σ : Equiv.Perm ι) (x : ι → 𝕜) :
    equiPermMatrix σ *ᵥ x = permuteVec σ x := by
  funext i
  simp only [equiPermMatrix, Matrix.mulVec, dotProduct, permuteVec,
    ite_mul, one_mul, zero_mul]
  calc
    ∑ j, (if i = σ j then x j else 0) =
        ∑ j, (if σ.symm i = j then x j else 0) := by
      apply Fintype.sum_congr
      intro j
      by_cases h : i = σ j
      · have h' : σ.symm i = j := (Equiv.symm_apply_eq σ).2 h
        rw [if_pos h, if_pos h']
      · have h' : σ.symm i ≠ j := by
          intro hh
          exact h ((Equiv.symm_apply_eq σ).1 hh)
        rw [if_neg h, if_neg h']
    _ = x (σ.symm i) := by simp

theorem equiPermMatrix_transpose (σ : Equiv.Perm ι) :
    (equiPermMatrix σ : Matrix ι ι 𝕜)ᵀ = equiPermMatrix σ.symm := by
  ext i j
  simp only [Matrix.transpose_apply, equiPermMatrix]
  by_cases h : j = σ i
  · have h' : i = σ.symm j := by
      have hh := congrArg σ.symm h
      simp only [Equiv.symm_apply_apply] at hh
      exact hh.symm
    rw [if_pos h, if_pos h']
  · have h' : i ≠ σ.symm j := by
      intro hij
      apply h
      have hh := congrArg σ hij
      simp only [Equiv.apply_symm_apply] at hh
      exact hh.symm
    rw [if_neg h, if_neg h']

theorem permuteVec_symm_cancel (σ : Equiv.Perm ι) (x : ι → 𝕜) :
    permuteVec σ (permuteVec σ.symm x) = x := by
  funext i
  simp [permuteVec]

/-- Matrix-level conjugacy of the *actual recursively executed sweep*. -/
theorem equiSweepMatrix_conjugacy
    (μ : 𝕜) (σ : Equiv.Perm ι) (order : List ι) :
    equiPermMatrix σ * equiSweepMatrix μ order *
        (equiPermMatrix σ)ᵀ =
      equiSweepMatrix μ (order.map σ) := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    equiPermMatrix_transpose, equiPermMatrix_mulVec,
    equiSweepMatrix_mulVec, equiPermMatrix_mulVec,
    equiSweepMatrix_mulVec]
  rw [equiSweep_equivariant, permuteVec_symm_cancel]

end EquicorrelationKernel

section EquicorrelationTrajectoryBounds

variable {n : ℕ}

theorem equiUpdate_eq_rcdUpdate
    (μ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    equiUpdate μ i x = rcdUpdate (equiQ μ) i x := by
  rw [equiUpdate_eq_gradient_step]
  funext j
  by_cases h : j = i
  · subst j
    simp [rcdUpdate, basisVec]
  · simp [rcdUpdate, basisVec, h]

/-- Exact objective decrease of one equicorrelation coordinate update. -/
theorem equiUpdate_energy_drop
    (μ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    equiEnergy μ (equiUpdate μ i x) =
      equiEnergy μ x - ((equiQ μ *ᵥ x) i) ^ 2 := by
  rw [equiEnergy_eq_matrix, equiEnergy_eq_matrix,
    equiUpdate_eq_rcdUpdate]
  exact rcd_energy_drop (equiQ μ) x i (equiQ_symmetric μ)
    (equiQ_diagonal μ i)

theorem equiUpdate_energy_le
    (μ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    equiEnergy μ (equiUpdate μ i x) ≤ equiEnergy μ x := by
  rw [equiUpdate_energy_drop]
  exact sub_le_self _ (sq_nonneg _)

/-- Every finite coordinate sequence is objective nonincreasing. -/
theorem equiSweep_energy_le
    (μ : ℝ) (order : List (Fin n)) (x : Fin n → ℝ) :
    equiEnergy μ (equiSweep μ order x) ≤ equiEnergy μ x := by
  induction order generalizing x with
  | nil => rfl
  | cons i order ih =>
      exact (ih (equiUpdate μ i x)).trans (equiUpdate_energy_le μ i x)

theorem equiEnergy_lower_normSq
    {μ : ℝ} (hμ1 : μ ≤ 1) (x : Fin n → ℝ) :
    μ * equiNormSq x ≤ equiEnergy μ x := by
  unfold equiEnergy
  have hs : 0 ≤ (equiVecSum x) ^ 2 := sq_nonneg _
  have hr : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
  nlinarith

theorem equiEnergy_upper_normSq
    {μ : ℝ} (hμ1 : μ ≤ 1) (x : Fin n → ℝ) :
    equiEnergy μ x ≤
      (μ + (1 - μ) * (n : ℝ)) * equiNormSq x := by
  have hs : (equiVecSum x) ^ 2 ≤ (n : ℝ) * equiNormSq x := by
    simpa [equiVecSum, equiNormSq] using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin n))) (f := x))
  have hr : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
  have hrs := mul_le_mul_of_nonneg_left hs hr
  unfold equiEnergy
  nlinarith

/-- Finite-trajectory Euclidean-square bound used in the obstruction
argument.  It applies to every order and every number of updates. -/
theorem equiSweep_normSq_bound
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (order : List (Fin n)) (x : Fin n → ℝ) :
    equiNormSq (equiSweep μ order x) ≤
      ((μ + (1 - μ) * (n : ℝ)) / μ) * equiNormSq x := by
  have hlo := equiEnergy_lower_normSq hμ1
    (equiSweep μ order x)
  have hmono := equiSweep_energy_le μ order x
  have hupp := equiEnergy_upper_normSq hμ1 x
  calc
    equiNormSq (equiSweep μ order x) ≤
        equiEnergy μ (equiSweep μ order x) / μ :=
      (le_div_iff₀ hμ).2 (by simpa [mul_comm] using hlo)
    _ ≤ equiEnergy μ x / μ :=
      div_le_div_of_nonneg_right hmono hμ.le
    _ ≤ ((μ + (1 - μ) * (n : ℝ)) * equiNormSq x) / μ :=
      div_le_div_of_nonneg_right hupp hμ.le
    _ = ((μ + (1 - μ) * (n : ℝ)) / μ) * equiNormSq x := by
      ring

end EquicorrelationTrajectoryBounds

section SharpCounterexamplePromotion

def sharpOrder : List (Fin 6) := [0, 1, 2, 3, 4, 5]

theorem sharpQ_eq_equiQ :
    sharpQ = (equiQ (4 / 5 : ℚ) : Matrix (Fin 6) (Fin 6) ℚ) := by
  ext i j
  by_cases h : i = j
  · norm_num [sharpQ, equiQ, h]
  · norm_num [sharpQ, equiQ, h]

theorem sharpOrder_nodup : sharpOrder.Nodup := by
  simp [sharpOrder]

theorem sharpOrder_complete (i : Fin 6) : i ∈ sharpOrder := by
  fin_cases i <;> simp [sharpOrder]

theorem sharpPermutedOrder_nodup (σ : Equiv.Perm (Fin 6)) :
    (sharpOrder.map σ).Nodup :=
  sharpOrder_nodup.map σ.injective

theorem sharpPermutedOrder_complete
    (σ : Equiv.Perm (Fin 6)) (i : Fin 6) : i ∈ sharpOrder.map σ := by
  rw [List.mem_map]
  exact ⟨σ.symm i, sharpOrder_complete _, by simp⟩

def vec6ToFun (v : Vec6) : Fin 6 → ℚ :=
  ![v.a, v.b, v.c, v.d, v.e, v.f]

theorem vec6ToFun_sharpIdentityEpoch (v : Vec6) :
    vec6ToFun (sharpIdentityEpoch v) =
      equiSweep (4 / 5 : ℚ) sharpOrder (vec6ToFun v) := by
  funext i
  fin_cases i <;>
    simp [vec6ToFun, sharpIdentityEpoch, sharpOrder, equiSweep, equiUpdate,
      equiVecSum, step0, step1, step2, step3, step4, step5,
      Fin.sum_univ_succ] <;> ring

theorem vec6ToFun_ones : vec6ToFun ones6 = (equiOnes : Fin 6 → ℚ) := by
  funext i
  fin_cases i <;> norm_num [vec6ToFun, ones6, equiOnes]

theorem equiEnergy_vec6 (v : Vec6) :
    equiEnergy (4 / 5 : ℚ) (vec6ToFun v) = energy6 v := by
  simp [equiEnergy, equiNormSq, equiVecSum, vec6ToFun, energy6, normSq6,
    sum6, Fin.sum_univ_succ]
  ring

/-- Kernel-checked promotion of the paper's `6 x 6` calculation: its exact
ratio holds for the sweep order obtained from *every* permutation. -/
theorem sharp_all_permutation_energy_ratio (σ : Equiv.Perm (Fin 6)) :
    equiEnergy (4 / 5 : ℚ)
          (equiSweep (4 / 5 : ℚ) (sharpOrder.map σ)
            (equiOnes : Fin 6 → ℚ)) /
        equiEnergy (4 / 5 : ℚ) (equiOnes : Fin 6 → ℚ) =
      1344758 / 9765625 := by
  rw [equiEnergy_permuted_order_ones]
  rw [← vec6ToFun_ones, ← vec6ToFun_sharpIdentityEpoch]
  simp only [equiEnergy_vec6]
  exact sharp_energy_ratio_exact

theorem sharp_all_permutation_ratio_exceeds_rho
    (σ : Equiv.Perm (Fin 6)) :
    (1 / 9 : ℚ) <
      equiEnergy (4 / 5 : ℚ)
          (equiSweep (4 / 5 : ℚ) (sharpOrder.map σ)
            (equiOnes : Fin 6 → ℚ)) /
        equiEnergy (4 / 5 : ℚ) (equiOnes : Fin 6 → ℚ) := by
  rw [sharp_all_permutation_energy_ratio]
  exact sharp_ratio_exceeds_rho

end SharpCounterexamplePromotion

section ClosedFormEpoch

noncomputable section

/-- The paper's claimed identity-order closed form, in zero-based indices:
`Tᵢⱼ = -r μⁱ` for `i < j` and
`Tᵢⱼ = r(μ^(i-j)-μⁱ)` for `j ≤ i`, with `r=1-μ`. -/
def equiT {n : ℕ} (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i.val < j.val then
    -(1 - μ) * μ ^ i.val
  else
    (1 - μ) * (μ ^ (i.val - j.val) - μ ^ i.val)

theorem equiT_upper {n : ℕ} (μ : ℝ) {i j : Fin n}
    (hij : i < j) :
    equiT μ i j = -(1 - μ) * μ ^ i.val := by
  simp [equiT, hij]

theorem equiT_lower {n : ℕ} (μ : ℝ) {i j : Fin n}
    (hji : j ≤ i) :
    equiT μ i j =
      (1 - μ) * (μ ^ (i.val - j.val) - μ ^ i.val) := by
  simp [equiT, Nat.not_lt.mpr hji]

/-- Reversing a finite range does not change a geometric sum. -/
theorem sum_range_reverse_pow (μ : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, μ ^ (m - 1 - j) =
      ∑ j ∈ Finset.range m, μ ^ j := by
  exact Finset.sum_range_reflect (fun j => μ ^ j) m

def equiTNat (μ : ℝ) (i j : ℕ) : ℝ :=
  if i < j then
    -(1 - μ) * μ ^ i
  else
    (1 - μ) * (μ ^ (i - j) - μ ^ i)

theorem equiT_eq_equiTNat {n : ℕ} (μ : ℝ) (i j : Fin n) :
    equiT μ i j = equiTNat μ i.val j.val := by
  rfl

/-- Exact zero-based row-sum formula.  Here
`λₙ = μ + (1-μ)n`. -/
theorem equiTNat_row_sum (μ : ℝ) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, equiTNat μ i j =
      1 - (μ + (1 - μ) * (n : ℝ)) * μ ^ i := by
  have hin : i + 1 ≤ n := Nat.succ_le_iff.mpr hi
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => equiTNat μ i j) hin
  rw [← hsplit]
  have hlo :
      (∑ j ∈ Finset.range (i + 1), equiTNat μ i j) =
        ∑ j ∈ Finset.range (i + 1),
          (1 - μ) * (μ ^ (i - j) - μ ^ i) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := by
      have : j < i + 1 := Finset.mem_range.mp hj
      omega
    simp [equiTNat, Nat.not_lt.mpr hji]
  have hhi :
      (∑ j ∈ Finset.Ico (i + 1) n, equiTNat μ i j) =
        ∑ j ∈ Finset.Ico (i + 1) n, -(1 - μ) * μ ^ i := by
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i < j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    simp [equiTNat, hij]
  rw [hlo, hhi]
  have hrev :
      (∑ j ∈ Finset.range (i + 1), μ ^ (i - j)) =
        ∑ j ∈ Finset.range (i + 1), μ ^ j := by
    simpa using sum_range_reverse_pow μ (i + 1)
  rw [show (∑ j ∈ Finset.range (i + 1),
      (1 - μ) * (μ ^ (i - j) - μ ^ i)) =
      (1 - μ) * (∑ j ∈ Finset.range (i + 1), μ ^ (i - j)) -
        (i + 1 : ℝ) * (1 - μ) * μ ^ i by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      simp [← Finset.mul_sum]
      ring]
  rw [hrev]
  have hgeom := geom_sum_mul_neg μ (i + 1)
  rw [show (∑ _j ∈ Finset.Ico (i + 1) n, -(1 - μ) * μ ^ i) =
      (n - (i + 1) : ℕ) * (-(1 - μ) * μ ^ i) by
      simp]
  rw [Nat.cast_sub hin]
  have hgeom' :
      (1 - μ) * (∑ j ∈ Finset.range (i + 1), μ ^ j) =
        1 - μ ^ (i + 1) := by
    simpa [mul_comm] using hgeom
  rw [hgeom', pow_succ]
  push_cast
  ring

/-- Matrix form of the exact row-sum identity, equivalently `T 1`. -/
theorem equiT_row_sum {n : ℕ} (μ : ℝ) (i : Fin n) :
    ∑ j, equiT μ i j =
      1 - (μ + (1 - μ) * (n : ℝ)) * μ ^ i.val := by
  calc
    ∑ j : Fin n, equiT μ i j =
        ∑ j : Fin n, equiTNat μ i.val j.val := by rfl
    _ = ∑ j ∈ Finset.range n, equiTNat μ i.val j :=
      Fin.sum_univ_eq_sum_range (fun j => equiTNat μ i.val j) n
    _ = 1 - (μ + (1 - μ) * (n : ℝ)) * μ ^ i.val :=
      equiTNat_row_sum μ i.isLt

/-- Exact zero-based column-sum formula. -/
theorem equiTNat_column_sum (μ : ℝ) {n j : ℕ} (hj : j < n) :
    ∑ i ∈ Finset.range n, equiTNat μ i j =
      -(μ ^ (n - j)) * (1 - μ ^ j) := by
  have hjn : j ≤ n := hj.le
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i => equiTNat μ i j) hjn
  rw [← hsplit]
  have hlo :
      (∑ i ∈ Finset.range j, equiTNat μ i j) =
        ∑ i ∈ Finset.range j, -(1 - μ) * μ ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    simp [equiTNat, hij]
  have hhi :
      (∑ i ∈ Finset.Ico j n, equiTNat μ i j) =
        ∑ i ∈ Finset.Ico j n,
          (1 - μ) * (μ ^ (i - j) - μ ^ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
    simp [equiTNat, Nat.not_lt.mpr hji]
  rw [hlo, hhi]
  have hshift :
      (∑ i ∈ Finset.Ico j n, μ ^ (i - j)) =
        ∑ k ∈ Finset.range (n - j), μ ^ k := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp
  have hfullSplit := Finset.sum_range_add_sum_Ico
    (fun i => μ ^ i) hjn
  rw [show
      (∑ i ∈ Finset.range j, -(1 - μ) * μ ^ i) +
          ∑ i ∈ Finset.Ico j n,
            (1 - μ) * (μ ^ (i - j) - μ ^ i) =
        (1 - μ) * (∑ i ∈ Finset.Ico j n, μ ^ (i - j)) -
          (1 - μ) * (∑ i ∈ Finset.range n, μ ^ i) by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      rw [← hfullSplit]
      ring]
  rw [hshift]
  have hgeomShift := geom_sum_mul_neg μ (n - j)
  have hgeomFull := geom_sum_mul_neg μ n
  have hgeomShift' :
      (1 - μ) * (∑ k ∈ Finset.range (n - j), μ ^ k) =
        1 - μ ^ (n - j) := by
    simpa [mul_comm] using hgeomShift
  have hgeomFull' :
      (1 - μ) * (∑ i ∈ Finset.range n, μ ^ i) =
        1 - μ ^ n := by
    simpa [mul_comm] using hgeomFull
  rw [hgeomShift', hgeomFull']
  have hpow : μ ^ n = μ ^ (n - j) * μ ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hpow]
  ring

/-- Matrix form of the exact column-sum identity, equivalently `Tᵀ 1`. -/
theorem equiT_column_sum {n : ℕ} (μ : ℝ) (j : Fin n) :
    ∑ i, equiT μ i j = -(μ ^ (n - j.val)) * (1 - μ ^ j.val) := by
  calc
    ∑ i : Fin n, equiT μ i j =
        ∑ i : Fin n, equiTNat μ i.val j.val := by rfl
    _ = ∑ i ∈ Finset.range n, equiTNat μ i j.val :=
      Fin.sum_univ_eq_sum_range (fun i => equiTNat μ i j.val) n
    _ = -(μ ^ (n - j.val)) * (1 - μ ^ j.val) :=
      equiTNat_column_sum μ j.isLt

/-- Frobenius-square statistic `Aₙ = ‖Tₙ‖_F²`. -/
def equiA (μ : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (equiT μ i j) ^ 2

/-- Row-sum-square statistic `Bₙ = ‖Tₙ 1‖²`. -/
def equiB (μ : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, (∑ j : Fin n, equiT μ i j) ^ 2

/-- Column-sum-square statistic `Cₙ = ‖Tₙᵀ 1‖²`. -/
def equiC (μ : ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin n, (∑ i : Fin n, equiT μ i j) ^ 2

/-- Total-sum-square statistic `Dₙ = (1ᵀTₙ1)²`. -/
def equiD (μ : ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, equiT μ i j) ^ 2

/-- Exact finite `Bₙ` formula obtained from `Tₙ 1`. -/
theorem equiB_finite_formula (μ : ℝ) (n : ℕ) :
    equiB μ n =
      ∑ i : Fin n,
        (1 - (μ + (1 - μ) * (n : ℝ)) * μ ^ i.val) ^ 2 := by
  unfold equiB
  apply Fintype.sum_congr
  intro i
  rw [equiT_row_sum]

/-- Exact finite `Cₙ` formula obtained from `Tₙᵀ 1`. -/
theorem equiC_finite_formula (μ : ℝ) (n : ℕ) :
    equiC μ n =
      ∑ j : Fin n, μ ^ (2 * (n - j.val)) * (1 - μ ^ j.val) ^ 2 := by
  unfold equiC
  apply Fintype.sum_congr
  intro j
  rw [equiT_column_sum]
  rw [mul_pow, neg_sq, ← pow_mul]
  rw [Nat.mul_comm (n - j.val) 2]

/-- Exact finite `Dₙ` formula obtained from the row sums. -/
theorem equiD_finite_formula (μ : ℝ) (n : ℕ) :
    equiD μ n =
      (∑ i : Fin n,
        (1 - (μ + (1 - μ) * (n : ℝ)) * μ ^ i.val)) ^ 2 := by
  unfold equiD
  congr 1
  apply Fintype.sum_congr
  intro i
  rw [equiT_row_sum]

theorem fin_geom_sum (μ : ℝ) (n : ℕ) (hμ : μ ≠ 1) :
    ∑ i : Fin n, μ ^ i.val = (1 - μ ^ n) / (1 - μ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => μ ^ i) n]
  have hgeom := geom_sum_mul_neg μ n
  have hden : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  apply (eq_div_iff hden).2
  exact hgeom

/-- Fully closed exact `Dₙ` formula. -/
theorem equiD_closed_formula (μ : ℝ) (n : ℕ) (hμ : μ ≠ 1) :
    equiD μ n =
      ((n : ℝ) - (μ + (1 - μ) * (n : ℝ)) *
        (1 - μ ^ n) / (1 - μ)) ^ 2 := by
  rw [equiD_finite_formula]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [fin_geom_sum μ n hμ]
  ring

/-- Fully closed exact `Bₙ` formula. -/
theorem equiB_closed_formula (μ : ℝ) (n : ℕ)
    (hμ1 : μ ≠ 1) (hμneg : μ ≠ -1) :
    let lambda : ℝ := μ + (1 - μ) * n
    equiB μ n =
      n - 2 * lambda * (1 - μ ^ n) / (1 - μ) +
        lambda ^ 2 * (1 - μ ^ (2 * n)) /
          ((1 - μ) * (1 + μ)) := by
  dsimp only
  rw [equiB_finite_formula]
  let lambda : ℝ := μ + (1 - μ) * n
  have hsquare : μ ^ 2 ≠ 1 := sq_ne_one_iff.mpr ⟨hμ1, hμneg⟩
  have hgeom1 := fin_geom_sum μ n hμ1
  have hgeom2 := fin_geom_sum (μ ^ 2) n hsquare
  have hpows : ∀ i : Fin n, (μ ^ i.val) ^ 2 = (μ ^ 2) ^ i.val := by
    intro i
    calc
      (μ ^ i.val) ^ 2 = μ ^ (i.val * 2) := by rw [pow_mul]
      _ = μ ^ (2 * i.val) := by rw [Nat.mul_comm]
      _ = (μ ^ 2) ^ i.val := by rw [pow_mul]
  calc
    ∑ i : Fin n, (1 - (μ + (1 - μ) * ↑n) * μ ^ i.val) ^ 2 =
        (n : ℝ) - 2 * lambda * (∑ i : Fin n, μ ^ i.val) +
          lambda ^ 2 * (∑ i : Fin n, (μ ^ 2) ^ i.val) := by
      simp only [lambda]
      simp_rw [show ∀ i : Fin n,
          (1 - (μ + (1 - μ) * ↑n) * μ ^ i.val) ^ 2 =
            1 - 2 * (μ + (1 - μ) * ↑n) * μ ^ i.val +
              (μ + (1 - μ) * ↑n) ^ 2 * (μ ^ 2) ^ i.val by
        intro i
        rw [← hpows i]
        ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.mul_sum]
    _ = (n : ℝ) - 2 * lambda * (1 - μ ^ n) / (1 - μ) +
        lambda ^ 2 * (1 - μ ^ (2 * n)) /
          ((1 - μ) * (1 + μ)) := by
      rw [hgeom1, hgeom2]
      have hpown : (μ ^ 2) ^ n = μ ^ (2 * n) := by
        rw [← pow_mul]
      rw [hpown]
      have hden1 : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
      have hden2 : 1 + μ ≠ 0 := by
        intro h
        apply hμneg
        linarith
      field_simp [hden1, hden2]
      ring

/-- Exact squared-entry sum in one row of the closed-form epoch matrix. -/
theorem equiTNat_row_sq_sum (μ : ℝ) {n i : ℕ} (hi : i < n) :
    ∑ j ∈ Finset.range n, (equiTNat μ i j) ^ 2 =
      (1 - μ) ^ 2 *
        ((∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2) +
          (n - (i + 1) : ℕ) * μ ^ (2 * i)) := by
  have hin : i + 1 ≤ n := Nat.succ_le_iff.mpr hi
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => (equiTNat μ i j) ^ 2) hin
  rw [← hsplit]
  have hlo :
      (∑ j ∈ Finset.range (i + 1), (equiTNat μ i j) ^ 2) =
        ∑ j ∈ Finset.range (i + 1),
          (1 - μ) ^ 2 * (μ ^ (i - j) - μ ^ i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := by
      have := Finset.mem_range.mp hj
      omega
    simp [equiTNat, Nat.not_lt.mpr hji]
    ring
  have hhi :
      (∑ j ∈ Finset.Ico (i + 1) n, (equiTNat μ i j) ^ 2) =
        ∑ _j ∈ Finset.Ico (i + 1) n,
          (1 - μ) ^ 2 * μ ^ (2 * i) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i < j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    simp [equiTNat, hij]
    rw [show μ ^ (2 * i) = (μ ^ i) ^ 2 by
      calc
        μ ^ (2 * i) = μ ^ (i * 2) := by rw [Nat.mul_comm]
        _ = (μ ^ i) ^ 2 := by rw [pow_mul]]
    ring
  rw [hlo, hhi]
  have hrev :
      (∑ j ∈ Finset.range (i + 1), (μ ^ (i - j) - μ ^ i) ^ 2) =
        ∑ s ∈ Finset.range (i + 1), (μ ^ s - μ ^ i) ^ 2 := by
    simpa using Finset.sum_range_reflect
      (fun s => (μ ^ s - μ ^ i) ^ 2) (i + 1)
  rw [show
      (∑ j ∈ Finset.range (i + 1),
          (1 - μ) ^ 2 * (μ ^ (i - j) - μ ^ i) ^ 2) =
        (1 - μ) ^ 2 *
          (∑ j ∈ Finset.range (i + 1),
            (μ ^ (i - j) - μ ^ i) ^ 2) by
      rw [Finset.mul_sum]]
  rw [hrev]
  rw [show
      (∑ _j ∈ Finset.Ico (i + 1) n,
          (1 - μ) ^ 2 * μ ^ (2 * i)) =
        (n - (i + 1) : ℕ) * ((1 - μ) ^ 2 * μ ^ (2 * i)) by
      simp [Nat.card_Ico]]
  ring

/-- Exact finite `Aₙ` identity from the entry formula. -/
theorem equiA_finite_formula (μ : ℝ) (n : ℕ) :
    equiA μ n =
      (1 - μ) ^ 2 *
        ∑ i : Fin n,
          ((∑ s ∈ Finset.range (i.val + 1),
              (μ ^ s - μ ^ i.val) ^ 2) +
            (n - (i.val + 1) : ℕ) * μ ^ (2 * i.val)) := by
  unfold equiA
  calc
    ∑ i : Fin n, ∑ j : Fin n, (equiT μ i j) ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.range n,
          (equiTNat μ i.val j) ^ 2 := by
      apply Fintype.sum_congr
      intro i
      calc
        ∑ j : Fin n, (equiT μ i j) ^ 2 =
            ∑ j : Fin n, (equiTNat μ i.val j.val) ^ 2 := by rfl
        _ = ∑ j ∈ Finset.range n, (equiTNat μ i.val j) ^ 2 :=
          Fin.sum_univ_eq_sum_range
            (fun j => (equiTNat μ i.val j) ^ 2) n
    _ = ∑ i : Fin n, (1 - μ) ^ 2 *
        ((∑ s ∈ Finset.range (i.val + 1),
            (μ ^ s - μ ^ i.val) ^ 2) +
          (n - (i.val + 1) : ℕ) * μ ^ (2 * i.val)) := by
      apply Fintype.sum_congr
      intro i
      exact equiTNat_row_sq_sum μ i.isLt
    _ = (1 - μ) ^ 2 *
        ∑ i : Fin n,
          ((∑ s ∈ Finset.range (i.val + 1),
              (μ ^ s - μ ^ i.val) ^ 2) +
            (n - (i.val + 1) : ℕ) * μ ^ (2 * i.val)) := by
      rw [Finset.mul_sum]

def equiCovarianceMap (μ : ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let nr : ℝ := n
  let A := equiA μ n
  let B := equiB μ n
  let C := equiC μ n
  let D := equiD μ n
  (((nr * A - B) / (nr * (nr - 1))) * z.1 +
      ((B - A) / (nr - 1)) * z.2,
    ((nr * C - D) / (nr ^ 2 * (nr - 1))) * z.1 +
      ((D - C) / (nr * (nr - 1))) * z.2)

/-- Exact finite exchangeable-covariance update after substituting the four
statistics of the equicorrelation epoch matrix. -/
theorem equiCovarianceMap_exact
    {n : ℕ} (hn : 2 ≤ n) (μ u v : ℝ) :
    let nr : ℝ := n
    let alpha := nr * (u - v) / (nr - 1)
    let beta := (nr * v - u) / (nr - 1)
    ((alpha * equiA μ n + beta * equiB μ n) / nr,
        (alpha * equiC μ n + beta * equiD μ n) / nr ^ 2) =
      equiCovarianceMap μ n (u, v) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) ≠ 1 := by
    norm_num
    omega
  have h := rpcd_covariance_coefficients
    (n := (n : ℝ)) (A := equiA μ n) (B := equiB μ n)
    (C := equiC μ n) (D := equiD μ n) (u := u) (v := v) hn0 hn1
  dsimp only at h ⊢
  unfold equiCovarianceMap
  dsimp only
  exact Prod.ext h.1 h.2

theorem equiA_nonneg (μ : ℝ) (n : ℕ) : 0 ≤ equiA μ n := by
  unfold equiA
  positivity

theorem equiB_nonneg (μ : ℝ) (n : ℕ) : 0 ≤ equiB μ n := by
  unfold equiB
  positivity

theorem equiC_nonneg (μ : ℝ) (n : ℕ) : 0 ≤ equiC μ n := by
  unfold equiC
  positivity

theorem equiD_nonneg (μ : ℝ) (n : ℕ) : 0 ≤ equiD μ n := by
  unfold equiD
  positivity

end

end ClosedFormEpoch

end MergedRpcdAudit
