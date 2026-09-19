import RpcdV5.Moreau
import RpcdV5.Sampling

/-! # General smooth strongly convex RPCD: the complete upper-bound chain -/

namespace RpcdV5

open Finset BigOperators

noncomputable section

theorem moreau_random_sweep {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (τ : ℝ) (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ)
    (S : Finset (Fin n)) (x : Space n) :
    gap f τ S x / 2 ≤ sweepDecrease (step g) f S x := by
  apply random_sweep_comparison (step g) f (gap f τ) (remainder f g τ) 2 (by norm_num)
  · intro y
    exact gap_empty f τ y
  · intro T y i
    exact gap_transfer h τ ht (by linarith) T y i.property
  · intro T y
    simpa only [Finset.sum_coe_sort] using remainder_sum_nonneg h τ ht ha T y

def rpcdFactor (μ : ℝ) : ℝ := 1 - min μ (1 / 2)

theorem rpcdFactor_pos {μ : ℝ} : 0 < rpcdFactor μ := by
  unfold rpcdFactor
  have := min_le_right μ (1 / 2 : ℝ)
  linarith

theorem rpcdFactor_lt_one {μ : ℝ} (hμ : 0 < μ) : rpcdFactor μ < 1 := by
  unfold rpcdFactor
  have : 0 < min μ (1 / 2 : ℝ) := lt_min hμ (by norm_num)
  linarith

theorem optimized_envelope_parameter {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ max (1 / 2 - μ) 0 ∧
    (1 / 2 : ℝ) ≤ μ + max (1 / 2 - μ) 0 ∧
    μ / (2 * (μ + max (1 / 2 - μ) 0)) = min μ (1 / 2) := by
  by_cases hm : μ ≤ 1 / 2
  · rw [max_eq_left (by linarith), min_eq_left hm]
    constructor
    · linarith
    constructor
    · linarith
    · have : μ + (1 / 2 - μ) = (1 / 2 : ℝ) := by ring
      rw [this]
      norm_num
  · have hm' : (1 / 2 : ℝ) ≤ μ := le_of_not_ge hm
    rw [max_eq_right (by linarith), min_eq_right hm']
    constructor
    · exact le_rfl
    constructor
    · simpa using hm'
    · field_simp
      ring

theorem rpcd_one_epoch_general {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hμ : 0 < μ) (x : Space n) :
    sweepAverage (step g) f Finset.univ x ≤ rpcdFactor μ * f x
      + (1 - rpcdFactor μ) * f 0 := by
  let τ := max (1 / 2 - μ) 0
  rcases optimized_envelope_parameter hμ with ⟨ht, ha, hc⟩
  have hd := moreau_random_sweep h τ ht ha Finset.univ x
  have hg := full_gap_strong_convexity h hμ τ ht x 0
  have hcoe : μ / (μ + τ) = 2 * min μ (1 / 2) := by
    change μ / (2 * (μ + τ)) = min μ (1 / 2) at hc
    have hp : μ + τ ≠ 0 := by dsimp [τ]; linarith
    have he : μ / (μ + τ) = 2 * (μ / (2 * (μ + τ))) := by field_simp
    linarith
  rw [hcoe] at hg
  dsimp [sweepDecrease, rpcdFactor] at hd ⊢
  linarith

/-- Actual nested finite expectation of the normalized objective after `K` epochs. -/
def rpcdExpected {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (K : ℕ) (x : Space n) : ℝ :=
  epochAverage (step g) Finset.univ f K x

theorem rpcd_expected_upper {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hμ : 0 < μ) (hzero : f 0 = 0) (K : ℕ) (x : Space n) :
    rpcdExpected f g K x ≤ rpcdFactor μ ^ K * f x := by
  apply epochAverage_geometric (step g) Finset.univ f (rpcdFactor μ)
    rpcdFactor_pos.le
  intro y
  simpa [hzero] using rpcd_one_epoch_general h hμ y

theorem rpcd_expected_small_mu {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hμ : 0 < μ) (hμhalf : μ ≤ 1 / 2)
    (hzero : f 0 = 0) (K : ℕ) (x : Space n) :
    rpcdExpected f g K x ≤ (1 - μ) ^ K * f x := by
  have he : rpcdFactor μ = 1 - μ := by unfold rpcdFactor; rw [min_eq_left hμhalf]
  simpa only [he] using rpcd_expected_upper h hμ hzero K x

theorem rpcd_expected_exponential {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hμ : 0 < μ) (hμhalf : μ ≤ 1 / 2)
    (hzero : f 0 = 0) (hmin : ∀ y, 0 ≤ f y) (K : ℕ) (x : Space n) :
    rpcdExpected f g K x ≤ Real.exp (-μ * K) * f x := by
  have hbase : 1 - μ ≤ Real.exp (-μ) := by
    have := Real.add_one_le_exp (-μ)
    linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 - μ by linarith) hbase K
  rw [← Real.exp_nat_mul] at hp
  have heq : (K : ℝ) * (-μ) = -μ * K := by ring
  rw [heq] at hp
  exact (rpcd_expected_small_mu h hμ hμhalf hzero K x).trans
    (mul_le_mul_of_nonneg_right hp (hmin x))

end
end RpcdV5
