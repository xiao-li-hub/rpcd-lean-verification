import RpcdV5.Upper
import RpcdV5.MoreauAnalysis

/-! Actual first-moment and weakly-convex consequences, not additional premises. -/
namespace RpcdV5
open Finset BigOperators
noncomputable section
variable {ι X : Type*} [DecidableEq ι]

theorem epochAverage_smul (step : ι → X → X) (S : Finset ι)
    (φ : X → ℝ) (c : ℝ) (K : ℕ) (x : X) :
    epochAverage step S (fun y ↦ c * φ y) K x = c * epochAverage step S φ K x := by
  induction K generalizing x with
  | zero => rfl
  | succ K ih =>
    change sweepAverage step (epochAverage step S (fun y ↦ c * φ y) K) S x = _
    rw [show epochAverage step S (fun y ↦ c * φ y) K =
      (fun y ↦ c * epochAverage step S φ K y) from funext ih]
    exact sweepAverage_smul step c _ _ _

theorem finite_mean_square_le {J : Type*} [Fintype J] [Nonempty J] (v : J → ℝ) :
    ((Fintype.card J : ℝ)⁻¹ * ∑ j, v j)^2 ≤
      (Fintype.card J : ℝ)⁻¹ * ∑ j, (v j)^2 := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun _ ↦ (1:ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  calc
    _ = (Fintype.card J : ℝ)⁻¹ ^ 2 * (∑ j, v j)^2 := by ring
    _ ≤ (Fintype.card J : ℝ)⁻¹ ^ 2 * ((∑ j, (v j)^2) * Fintype.card J) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp

theorem sweepAverage_square_le (step : ι → X → X) (φ : X → ℝ)
    (S : Finset ι) (x : X) :
    (sweepAverage step φ S x)^2 ≤ sweepAverage step (fun y ↦ (φ y)^2) S x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · letI : Nonempty S := hS.to_subtype
      rw [sweepAverage_nonempty step φ S hS, sweepAverage_nonempty step _ S hS]
      have hm := finite_mean_square_le (fun i : S ↦
        sweepAverage step φ (S.erase i) (step i x))
      simp only [Fintype.card_coe] at hm
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Finset.sum_le_sum fun i _ ↦ ih (S.erase i) (Finset.erase_ssubset i.property) _
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp

theorem epochAverage_square_le (step : ι → X → X) (S : Finset ι)
    (φ : X → ℝ) (K : ℕ) (x : X) :
    (epochAverage step S φ K x)^2 ≤ epochAverage step S (fun y ↦ (φ y)^2) K x := by
  induction K generalizing x with
  | zero => exact le_rfl
  | succ K ih =>
    exact (sweepAverage_square_le step _ S x).trans
      (sweepAverage_mono step ih S x)

/-- Jensen's first-moment corollary for any nonnegative norm-like observable
whose square equals twice the objective. -/
theorem rpcd_expected_first_moment {n : ℕ} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hμ : 0 < μ) (hzero : f 0 = 0)
    (N : Space n → ℝ) (hN : ∀ x, 0 ≤ N x) (hsq : ∀ x, (N x)^2 = 2 * f x)
    (K : ℕ) (x : Space n) :
    epochAverage (step g) Finset.univ N K x ≤
      Real.sqrt (rpcdFactor μ ^ K) * N x := by
  have he : ∀ k y, epochAverage (step g) Finset.univ (fun z ↦ 2 * f z) k y =
      2 * rpcdExpected f g k y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      change sweepAverage (step g) (epochAverage (step g) Finset.univ (fun z ↦ 2*f z) k)
        Finset.univ y = _
      rw [show epochAverage (step g) Finset.univ (fun z ↦ 2*f z) k =
        (fun z ↦ 2 * rpcdExpected f g k z) from funext ih]
      exact sweepAverage_smul (step g) 2 _ _ _
  have hj := epochAverage_square_le (step g) Finset.univ N K x
  simp_rw [hsq] at hj
  rw [he] at hj
  have hu := rpcd_expected_upper h hμ hzero K x
  have hq : 0 ≤ rpcdFactor μ ^ K := pow_nonneg rpcdFactor_pos.le _
  have hh : (epochAverage (step g) Finset.univ N K x)^2 ≤
      (Real.sqrt (rpcdFactor μ ^ K) * N x)^2 := by
    rw [mul_pow, Real.sq_sqrt hq, hsq]
    nlinarith
  exact le_of_sq_le_sq hh (mul_nonneg (Real.sqrt_nonneg _) (hN x))

theorem weakly_convex_random_sweep {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n}
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hu : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + 1/2*t^2)
    (γ τ : ℝ) (hγ : 0 ≤ γ)
    (hc : ConvexOn ℝ Set.univ (fun x ↦ f x + γ/2 * ‖x‖^2))
    (ht : γ + 1/2 ≤ τ) (S : Finset (Fin n)) (x : Space n) :
    gap f τ S x / 2 ≤ sweepDecrease (step g) f S x := by
  exact moreau_random_sweep (model_of_weakly_convex hg γ hc hu) τ
    (by linarith) (by linarith) S x

end
end RpcdV5
