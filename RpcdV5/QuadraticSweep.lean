import RpcdV5.Quadratic
import RpcdV5.Permutation
import MergedRpcdAudit.RpcdUpperEndToEnd

/-! The concrete triangular solve equals the actual sequential coordinate updates. -/

open scoped BigOperators
open Matrix MergedRpcdAudit

namespace RpcdV5
noncomputable section

def quadraticCoordinate {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (x i - (Q *ᵥ x) i)

def sweepPartial {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i => x i + if (σ.symm i).val < k then sweepDisplacement Q σ x (σ.symm i) else 0

theorem orderedStrictLower_apply {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (hdiag : ∀ i, Q i i = 1) (i j : Fin n) :
    orderedStrictLower Q σ i j = if j < i then Q (σ i) (σ j) else 0 := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [orderedStrictLower, orderedLower, hji, hji.le, hji.ne']
  · simp [orderedStrictLower, orderedLower, hdiag]
  · simp [orderedStrictLower, orderedLower, not_le.mpr hij, not_lt.mpr hij.le, hij.ne]

theorem sweepPartial_gradient {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1)
    (i : Fin n) : (Q *ᵥ sweepPartial Q σ x i.val) (σ i) = -sweepDisplacement Q σ x i := by
  have hs := congrFun (sweepDisplacement_sequential Q σ x hdiag) i
  have hp := congrFun (positionMatrix_mulVec_positionVector Q σ (sweepPartial Q σ x i.val)) i
  have hm : (positionMatrix Q σ *ᵥ positionVector σ (sweepPartial Q σ x i.val)) i =
      (positionMatrix Q σ *ᵥ positionVector σ x) i +
      (orderedStrictLower Q σ *ᵥ sweepDisplacement Q σ x) i := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [orderedStrictLower_apply Q σ hdiag]
    simp only [positionMatrix, positionVector, Matrix.reindex_apply, sweepPartial,
      Equiv.symm_apply_apply]
    by_cases hji : j < i
    · simp [hji]; ring
    · simp [hji]
  rw [hm] at hp
  simp only [Pi.sub_apply, Pi.neg_apply] at hs
  simp only [Function.comp_apply] at hp
  linarith

theorem sweepPartial_update {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1)
    (i : Fin n) : quadraticCoordinate Q (σ i) (sweepPartial Q σ x i.val) =
      sweepPartial Q σ x (i.val + 1) := by
  funext j
  by_cases hji : j = σ i
  · subst j
    simp [quadraticCoordinate, sweepPartial_gradient Q σ x hdiag i,
      sweepPartial]
  · have hneq : (σ.symm j).val ≠ i.val := by
      intro he
      have hfin : σ.symm j = i := Fin.ext he
      exact hji (by simpa using congrArg σ hfin)
    have heq : (σ.symm j).val < i.val + 1 ↔ (σ.symm j).val < i.val := by omega
    simp [quadraticCoordinate, hji, sweepPartial, heq]

theorem quadratic_fold_take {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1)
    (k : ℕ) (hk : k ≤ n) :
    ((List.finRange n).take k).foldl (fun y i => quadraticCoordinate Q (σ i) y) x =
      sweepPartial Q σ x k := by
  induction k with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    funext i
    simp [sweepPartial]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [List.take_succ_eq_append_getElem (by simpa using hkn), List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (by omega)]
    simpa using sweepPartial_update Q σ x hdiag ⟨k, hkn⟩

theorem quadratic_fold_eq_rpcdEpoch {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (hdiag : ∀ i, Q i i = 1) :
    ((List.finRange n).map σ).foldl (fun y i => quadraticCoordinate Q i y) x =
      rpcdEpoch Q σ x := by
  rw [List.foldl_map]
  have hh := quadratic_fold_take Q σ x hdiag n le_rfl
  have ht : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  rw [ht] at hh
  apply hh.trans
  funext i
  simp [sweepPartial, rpcdEpoch, sweepPosition, positionVector]

theorem quadratic_step_coordinates {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (x : Space n) :
    WithLp.ofLp (step (quadraticGradient Q) i x) = quadraticCoordinate Q i (WithLp.ofLp x) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [step, coordAdd, quadraticCoordinate, quadraticGradient, Matrix.toLpLin_apply,
      sub_eq_add_neg]
  · simp [step, coordAdd, quadraticCoordinate, hji]

theorem quadratic_fold_coordinates {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (l : List (Fin n)) (x : Space n) :
    WithLp.ofLp (l.foldl (fun y i => step (quadraticGradient Q) i y) x) =
      l.foldl (fun y i => quadraticCoordinate Q i y) (WithLp.ofLp x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, quadratic_step_coordinates]

theorem quadratic_actual_sweep_eq_rpcdEpoch {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Space n) (hdiag : ∀ i, Q i i = 1) :
    WithLp.ofLp ((List.ofFn σ).foldl (fun y i => step (quadraticGradient Q) i y) x) =
      rpcdEpoch Q σ (WithLp.ofLp x) := by
  rw [quadratic_fold_coordinates, List.ofFn_eq_map]
  exact quadratic_fold_eq_rpcdEpoch Q σ (WithLp.ofLp x) hdiag

theorem quadratic_orderedSweep_coordinates {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Space n) (hdiag : ∀ i, Q i i = 1) :
    WithLp.ofLp (orderedSweep (step (quadraticGradient Q)) id σ x) =
      rpcdEpoch Q σ (WithLp.ofLp x) := by
  simpa only [orderedSweep, id_eq] using quadratic_actual_sweep_eq_rpcdEpoch Q σ x hdiag

theorem quadratic_sweepAverage_eq_old {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Space n) (hdiag : ∀ i, Q i i = 1) :
    sweepAverage (step (quadraticGradient Q)) (quadraticFunction Q) Finset.univ x =
      rpcdExpectedEnergy Q (WithLp.ofLp x) / 2 := by
  rw [sweepAverage_univ_permutations, rpcdExpectedEnergy_eq_epoch_average]
  simp_rw [quadraticFunction_energy, quadratic_orderedSweep_coordinates Q _ x hdiag]
  rw [← Finset.sum_div]
  ring

theorem quadratic_sweepAverage_exact {n} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Space n) (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    sweepAverage (step (quadraticGradient Q)) (quadraticFunction Q) Finset.univ x =
      quadraticFunction Q x -
        (WithLp.ofLp x ⬝ᵥ ((Q * averagedInverseGram Q * Q) *ᵥ WithLp.ofLp x)) / 2 := by
  rw [quadratic_sweepAverage_eq_old Q x hdiag, rpcdExpectedEnergy_exact Q _ hQ hdiag,
    quadraticFunction_energy]
  ring

end
end RpcdV5
