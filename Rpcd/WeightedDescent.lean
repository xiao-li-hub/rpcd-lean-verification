import Rpcd.Normalization
import MergedRpcdAudit.RcdFull

/-! One-step uniform RCD descent in the original coordinates. -/

namespace Rpcd

open BigOperators MergedRpcdAudit

noncomputable section

/-- Minimizing the coordinate quadratic upper model gives the decrease for a
step of length `1 / L i` in the original coordinates. -/
theorem weighted_coordinate_descent {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n}
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hu : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + L i / 2 * t ^ 2)
    (i : Fin n) (x : Space n) : f (weightedStep g L i x) ≤ f x - (g x i) ^ 2 / L i / 2 := by
  refine (hu x i (-(g x i) / L i)).trans_eq ?_
  field_simp [(hL i).ne']
  ring

/-- Finite expectation over the actual uniform choice of the coordinate. -/
theorem weighted_rcd_one_step {n : ℕ} (hn : 0 < n) {f : Space n → ℝ}
    {g : Space n → Space n} {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hu : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + L i / 2 * t ^ 2)
    (x : Space n) : finiteUniformAverage (fun i => f (weightedStep g L i x)) ≤
      f x - (1 / (2 * n)) * ∑ i, (g x i) ^ 2 / L i := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold finiteUniformAverage
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hnR).2
  calc
    _ ≤ ∑ i : Fin n, (f x - (g x i) ^ 2 / L i / 2) :=
      Finset.sum_le_sum fun i _ => weighted_coordinate_descent hL hu i x
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- Replacing each positive coordinate constant by a common upper bound gives
the Euclidean coarse estimate. This applies in particular to `max_i L_i`. -/
theorem norm_sq_div_le_weighted_sum {n : ℕ} (v : Space n) {L : Fin n → ℝ}
    {M : ℝ} (hL : ∀ i, 0 < L i) (hM : ∀ i, L i ≤ M) :
    ‖v‖ ^ 2 / M ≤ ∑ i, (v i) ^ 2 / L i := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) (hL i) (hM i)

end
end Rpcd
