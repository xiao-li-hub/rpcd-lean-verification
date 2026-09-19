import RpcdV5.Sampling
import MergedRpcdAudit.InverseGS

/-! The recursive random sweep is exactly the uniform average over all permutations. -/

namespace RpcdV5
open Finset BigOperators MergedRpcdAudit
noncomputable section
variable {ι X : Type*} [DecidableEq ι]

def orderedSweep {n : ℕ} (step : ι → X → X) (a : Fin n → ι)
    (σ : Equiv.Perm (Fin n)) (x : X) : X :=
  (List.ofFn (fun j ↦ a (σ j))).foldl (fun y i ↦ step i y) x

theorem orderedSweep_decompose {n : ℕ} (step : ι → X → X)
    (a : Fin (n+1) → ι) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (x : X) :
    orderedSweep step a (Equiv.Perm.decomposeFin.symm (p,e)) x =
      orderedSweep step (a ∘ tailCoordinate p) e (step (a p) x) := by
  simp [orderedSweep, List.ofFn_succ, Function.comp_def, tailCoordinate]

theorem image_tailCoordinate {n : ℕ} (a : Fin (n+1) → ι)
    (ha : Function.Injective a) (p : Fin (n+1)) :
    Finset.univ.image (a ∘ tailCoordinate p) = (Finset.univ.image a).erase (a p) := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    constructor
    · intro he
      have hh : firstDeletedEquiv p (Sum.inr i) =
          firstDeletedEquiv p (Sum.inl 0) := by simpa using ha he
      have hf := (firstDeletedEquiv p).injective hh
      cases hf
    · exact ⟨tailCoordinate p i, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    rcases (firstDeletedEquiv p).surjective k with ⟨i, hi⟩
    cases i with
    | inl t => exact False.elim (hne (congrArg a (by simpa using hi.symm)))
    | inr t => exact ⟨t, congrArg a (by simpa using hi)⟩

theorem sweepAverage_permutations (step : ι → X → X) (φ : X → ℝ)
    {n : ℕ} (a : Fin n → ι) (ha : Function.Injective a) (x : X) :
    sweepAverage step φ (Finset.univ.image a) x =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), φ (orderedSweep step a σ x) := by
  induction n generalizing x with
  | zero => simp [orderedSweep]
  | succ n ih =>
    have hne : (Finset.univ.image a).Nonempty := ⟨a 0, by simp⟩
    rw [sweepAverage_nonempty step φ _ hne,
      Finset.sum_coe_sort (Finset.univ.image a)
        (fun i ↦ sweepAverage step φ ((Finset.univ.image a).erase i) (step i x))]
    rw [Finset.sum_image (fun i _ j _ h ↦ ha h), Finset.card_image_of_injective _ ha,
      Finset.card_univ, Fintype.card_fin]
    simp_rw [← image_tailCoordinate a ha,
      ih _ (ha.comp (tailCoordinate_injective _))]
    rw [sum_permutations_by_first]
    simp_rw [orderedSweep_decompose]
    rw [← Finset.mul_sum]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ,
      Nat.cast_mul, mul_inv_rev]
    ring

theorem sweepAverage_univ_permutations {n : ℕ}
    (step : Fin n → X → X) (φ : X → ℝ) (x : X) :
    sweepAverage step φ Finset.univ x =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), φ (orderedSweep step id σ x) := by
  simpa using sweepAverage_permutations step φ id Function.injective_id x

end
end RpcdV5
