import Mathlib
import MergedRpcdAudit.RateConstants

/-!
# Exchangeable RPCD covariance algebra

The stochastic conjugation argument and large-dimension coefficient limits
are explicit analytic inputs; the coordinate transformations below are fully
kernel-checked.
-/

namespace MergedRpcdAudit

noncomputable section

theorem exchangeable_coordinates_inverse
    {n alpha beta : ℝ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    n * ((alpha + beta) - (alpha / n + beta)) / (n - 1) = alpha ∧
      (n * (alpha / n + beta) - (alpha + beta)) / (n - 1) = beta := by
  have hnsub : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
  constructor <;> field_simp [hn0, hnsub] <;> ring

theorem rpcd_covariance_coefficients
    {n A B C D u v : ℝ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    let alpha := n * (u - v) / (n - 1)
    let beta := (n * v - u) / (n - 1)
    (alpha * A + beta * B) / n =
        ((n * A - B) / (n * (n - 1))) * u +
          ((B - A) / (n - 1)) * v
    ∧
    (alpha * C + beta * D) / n ^ 2 =
        ((n * C - D) / (n ^ 2 * (n - 1))) * u +
          ((D - C) / (n * (n - 1))) * v := by
  have hnsub : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
  dsimp
  constructor <;> field_simp [hn0, hnsub] <;> ring

theorem covariance_rescaling
    {n a b c d u v u' v' : ℝ} (hn0 : n ≠ 0)
    (hu : u' = a * u + b * v)
    (hv : v' = c * u + d * v) :
    n * u' = a * (n * u) + (b / n) * (n ^ 2 * v) ∧
      n ^ 2 * v' = (n * c) * (n * u) + d * (n ^ 2 * v) := by
  constructor
  · rw [hu]
    field_simp [hn0]
  · rw [hv]
    ring

def limitingStep (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r * z.1 + r * z.2, 0)

def limitingIter (r : ℝ) : ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, z => z
  | k + 1, z => limitingStep r (limitingIter r k z)

theorem limitingIter_slow (r : ℝ) (K : ℕ) :
    limitingIter r K (1, 0) = (r ^ K, 0) := by
  induction K with
  | zero => simp [limitingIter]
  | succ K ih =>
      simp [limitingIter, limitingStep, ih, pow_succ]
      ring

theorem limitingIter_parallel (r : ℝ) (K : ℕ) :
    limitingIter r (K + 1) (0, 1) = (r ^ (K + 1), 0) := by
  induction K with
  | zero => simp [limitingIter, limitingStep]
  | succ K ih =>
      rw [show Nat.succ K + 1 = (K + 1) + 1 by omega]
      simp only [limitingIter]
      change limitingStep r (limitingIter r K (0, 1)) =
        (r ^ (K + 1), 0) at ih
      rw [ih]
      simp [limitingStep, pow_succ]
      ring

theorem equicorrelation_energy_ratio
    {mu r p q : ℝ} (hmu : mu ≠ 0) :
    (mu * p + r * q) / mu = p + (r / mu) * q := by
  field_simp [hmu]

theorem two_lower_constructions_max
    {r t : ℝ} (K : ℕ) (hK : 1 ≤ K) (hr : 0 ≤ r) :
    max (r ^ K) (t * r ^ (K - 1)) =
      r ^ (K - 1) * max r t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  simp only [Nat.add_sub_cancel_left]
  rw [add_comm 1 j, pow_succ]
  rw [mul_comm t (r ^ j)]
  exact (mul_max_of_nonneg r t (pow_nonneg hr j)).symm

/-- Scalar induction used by the all-epoch Euclidean obstruction once the
eventual covariance coefficient inequalities have been established. -/
theorem geometric_lower_induction
    (u : ℕ → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hu1 : eta ≤ u 1)
    (hstep : ∀ k, eta * u k ≤ u (k + 1)) :
    ∀ K ≥ 1, eta ^ K ≤ u K := by
  intro K
  induction K with
  | zero => intro hK; omega
  | succ K ih =>
      intro _
      by_cases hK0 : K = 0
      · subst K
        simpa using hu1
      · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hK0)
        calc
          eta ^ (K + 1) = eta * eta ^ K := by rw [pow_succ']
          _ ≤ eta * u K := mul_le_mul_of_nonneg_left ih' heta
          _ ≤ u (K + 1) := hstep K

end

end MergedRpcdAudit
