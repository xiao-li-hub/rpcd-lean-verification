import Mathlib

/-!
# Exact rational counterexamples in the merged paper

Both certificates reconstruct the relevant coordinate-descent maps from exact
rational updates.  No floating-point calculation is trusted.
-/

namespace MergedRpcdAudit

open Matrix BigOperators

section SlyEuclideanCounterexample

def slyQ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(1 : ℚ), (1 : ℚ) / 3, (102 : ℚ) / 125;
     (1 : ℚ) / 3, 1, (102 : ℚ) / 125;
     (102 : ℚ) / 125, (102 : ℚ) / 125, 1]

def slyL : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(1 : ℚ), 0, 0;
     (1 : ℚ) / 3, 1, 0;
     (102 : ℚ) / 125, (153 : ℚ) / 250, 1]

def slyD : Fin 3 → ℚ :=
  ![(1 : ℚ), (8 : ℚ) / 9, (19 : ℚ) / 15625]

theorem slyL_det : slyL.det = 1 := by
  norm_num [slyL, Matrix.det_fin_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]

theorem sly_ldlt :
    slyQ = slyL * Matrix.diagonal slyD * Matrix.conjTranspose slyL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slyQ, slyL, slyD, Matrix.mul_apply, Matrix.vecMul,
      Matrix.diagonal_apply, dotProduct, Fin.sum_univ_succ]

theorem slyQ_posDef : slyQ.PosDef := by
  rw [sly_ldlt]
  have hD : (Matrix.diagonal slyD).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [slyD]
  have hL : IsUnit slyL := by
    rw [Matrix.isUnit_iff_isUnit_det, slyL_det]
    exact isUnit_one
  exact hD.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hL)

def slyCoordinateUpdate (i : Fin 3) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  Function.update x i (x i - Matrix.mulVec slyQ x i)

def slyEpoch (i j k : Fin 3) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  slyCoordinateUpdate k
    (slyCoordinateUpdate j (slyCoordinateUpdate i x))

def slyEnumeratedMean (x : Fin 3 → ℚ) : Fin 3 → ℚ := fun i =>
  (slyEpoch 0 1 2 x i + slyEpoch 0 2 1 x i +
      slyEpoch 1 0 2 x i + slyEpoch 1 2 0 x i +
      slyEpoch 2 0 1 x i + slyEpoch 2 1 0 x i) / 6

def slyMeanEpoch : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(88453 : ℚ) / 281250, (343 : ℚ) / 18750,
      -(2389979 : ℚ) / 5859375;
     (343 : ℚ) / 18750, (88453 : ℚ) / 281250,
      -(2389979 : ℚ) / 5859375;
     -(374 : ℚ) / 1125, -(374 : ℚ) / 1125,
      (9248 : ℚ) / 15625]

theorem sly_mean_matrix_verified (x : Fin 3 → ℚ) :
    slyEnumeratedMean x = Matrix.mulVec slyMeanEpoch x := by
  funext i
  fin_cases i <;>
    simp [slyEnumeratedMean, slyEpoch, slyCoordinateUpdate, slyQ, slyMeanEpoch,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

def slyVector : Fin 3 → ℚ := ![(1 : ℚ), 1, -2]
def normSqQ3 (x : Fin 3 → ℚ) : ℚ := ∑ i, x i ^ 2

theorem sly_norm_expansion :
    normSqQ3 (slyEnumeratedMean slyVector) - normSqQ3 slyVector =
      (5755526174084 : ℚ) / 102996826171875 := by
  rw [sly_mean_matrix_verified]
  norm_num [normSqQ3, slyMeanEpoch, slyVector, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

theorem sly_mean_strictly_expands :
    normSqQ3 slyVector < normSqQ3 (slyEnumeratedMean slyVector) := by
  rw [← sub_pos, sly_norm_expansion]
  norm_num

end SlyEuclideanCounterexample

section SharpOneEpochCounterexample

def sharpQ : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  if i = j then 1 else 1 / 5

theorem sharpQ_symmetric : sharpQᵀ = sharpQ := by
  ext i j
  simp only [Matrix.transpose_apply, sharpQ]
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem sharpQ_unit_diagonal (i : Fin 6) : sharpQ i i = 1 := by
  simp [sharpQ]

theorem sharpQ_quadratic_decomposition (x : Fin 6 → ℚ) :
    x ⬝ᵥ (sharpQ *ᵥ x) =
      (4 / 5 : ℚ) * (∑ i, (x i) ^ 2) +
        (1 / 5 : ℚ) * (∑ i, x i) ^ 2 := by
  simp [sharpQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem sharpQ_rayleigh_lower (x : Fin 6 → ℚ) :
    (4 / 5 : ℚ) * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (sharpQ *ᵥ x) := by
  rw [sharpQ_quadratic_decomposition]
  have hs : 0 ≤ (∑ i, x i) ^ 2 := sq_nonneg _
  linarith

def sharpSlowVector : Fin 6 → ℚ := ![1, -1, 0, 0, 0, 0]

theorem sharpQ_has_eigenvalue_four_fifths :
    sharpQ *ᵥ sharpSlowVector = (4 / 5 : ℚ) • sharpSlowVector := by
  funext i
  fin_cases i <;>
    norm_num [sharpQ, sharpSlowVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

theorem sharpQ_posDef : sharpQ.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa [Matrix.IsHermitian, sharpQ_symmetric]
  · intro x hx
    have hdecomp := sharpQ_quadratic_decomposition x
    simp only [star_trivial] at hdecomp ⊢
    rw [hdecomp]
    have hex : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hex
    have hsum : 0 < ∑ j, (x j) ^ 2 := by
      apply Finset.sum_pos'
      · intro j _
        exact sq_nonneg _
      · exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have htot : 0 ≤ (∑ i, x i) ^ 2 := sq_nonneg _
    norm_num
    nlinarith

structure Vec6 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  deriving DecidableEq, Repr

def sum6 (v : Vec6) : ℚ := v.a + v.b + v.c + v.d + v.e + v.f
def normSq6 (v : Vec6) : ℚ :=
  v.a ^ 2 + v.b ^ 2 + v.c ^ 2 + v.d ^ 2 + v.e ^ 2 + v.f ^ 2
def energy6 (v : Vec6) : ℚ :=
  (4 / 5 : ℚ) * normSq6 v + (1 / 5 : ℚ) * (sum6 v) ^ 2

def step0 (v : Vec6) : Vec6 :=
  ⟨-(1 / 5 : ℚ) * (v.b + v.c + v.d + v.e + v.f), v.b, v.c, v.d, v.e, v.f⟩
def step1 (v : Vec6) : Vec6 :=
  ⟨v.a, -(1 / 5 : ℚ) * (v.a + v.c + v.d + v.e + v.f), v.c, v.d, v.e, v.f⟩
def step2 (v : Vec6) : Vec6 :=
  ⟨v.a, v.b, -(1 / 5 : ℚ) * (v.a + v.b + v.d + v.e + v.f), v.d, v.e, v.f⟩
def step3 (v : Vec6) : Vec6 :=
  ⟨v.a, v.b, v.c, -(1 / 5 : ℚ) * (v.a + v.b + v.c + v.e + v.f), v.e, v.f⟩
def step4 (v : Vec6) : Vec6 :=
  ⟨v.a, v.b, v.c, v.d, -(1 / 5 : ℚ) * (v.a + v.b + v.c + v.d + v.f), v.f⟩
def step5 (v : Vec6) : Vec6 :=
  ⟨v.a, v.b, v.c, v.d, v.e, -(1 / 5 : ℚ) * (v.a + v.b + v.c + v.d + v.e)⟩

def sharpIdentityEpoch (v : Vec6) : Vec6 :=
  step5 (step4 (step3 (step2 (step1 (step0 v)))))

def ones6 : Vec6 := ⟨1, 1, 1, 1, 1, 1⟩

theorem sharp_epoch_output :
    sharpIdentityEpoch ones6 =
      ⟨-1, -3 / 5, -7 / 25, -3 / 125, 113 / 625, 1077 / 3125⟩ := by
  norm_num [sharpIdentityEpoch, ones6, step0, step1, step2, step3, step4, step5]

theorem sharp_B_exact :
    normSq6 (sharpIdentityEpoch ones6) = 15531654 / 9765625 := by
  rw [sharp_epoch_output]
  norm_num [normSq6]

theorem sharp_D_exact :
    (sum6 (sharpIdentityEpoch ones6)) ^ 2 = 18558864 / 9765625 := by
  rw [sharp_epoch_output]
  norm_num [sum6]

theorem sharp_energy_ratio_exact :
    energy6 (sharpIdentityEpoch ones6) / energy6 ones6 =
      1344758 / 9765625 := by
  rw [sharp_epoch_output]
  norm_num [energy6, normSq6, sum6, ones6]

theorem sharp_ratio_exceeds_rho :
    (1 / 9 : ℚ) < 1344758 / 9765625 := by
  norm_num

theorem sharp_excess_exact :
    (1344758 / 9765625 : ℚ) - 1 / 9 =
      2337197 / 87890625 := by
  norm_num

end SharpOneEpochCounterexample

end MergedRpcdAudit
