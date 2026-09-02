import Mathlib
import MergedRpcdAudit.RcdFull
import MergedRpcdAudit.EquicorrelationFull
import MergedRpcdAudit.EquicorrelationAsymptotics
import MergedRpcdAudit.RpcdLowerEndToEnd
import MergedRpcdAudit.EuclideanObstruction

/-!
# Analytic RCD limit and Euclidean-obstruction bridges

This module continues the finite certificates in `RcdFull`.  The first part
derives the slow-root secant limit directly from the explicit square-root
formula, avoiding an external matrix-perturbation theorem.
-/

namespace MergedRpcdAudit

open Matrix BigOperators Filter Topology

noncomputable section

/-! ## Explicit first-order expansion of the slow eigenvalue -/

def rcdTraceSlope (mu : ℝ) : ℝ := -mu * (2 + mu)

def rcdDiscLinear (mu : ℝ) : ℝ :=
  2 * (1 + mu ^ 2) * rcdTraceSlope mu + 12 * mu ^ 2

def rcdDiscQuadratic (mu : ℝ) : ℝ :=
  rcdTraceSlope mu ^ 2 - 8 * mu ^ 2

theorem rcdTrace_expansion (mu eps : ℝ) :
    rcdTrace mu eps = 1 + mu ^ 2 + rcdTraceSlope mu * eps := by
  simp [rcdTrace, rcdTraceSlope]
  ring

theorem rcdDiscriminant_expansion (mu eps : ℝ) :
    rcdDiscriminant mu eps =
      (1 - mu ^ 2) ^ 2 + rcdDiscLinear mu * eps +
        rcdDiscQuadratic mu * eps ^ 2 := by
  simp [rcdDiscriminant, rcdTrace, rcdDet, rcdTraceSlope,
    rcdDiscLinear, rcdDiscQuadratic]
  ring

def rcdSlowSecantRhs (mu eps : ℝ) : ℝ :=
  (rcdTraceSlope mu +
      (rcdDiscLinear mu + rcdDiscQuadratic mu * eps) /
        (Real.sqrt (rcdDiscriminant mu eps) + (1 - mu ^ 2))) / 2

theorem rcd_slow_secant_formula
    {mu eps : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (heps : eps ≠ 0) (hdisc : 0 ≤ rcdDiscriminant mu eps) :
    (rcdSlowEigenvalue mu eps - 1) / eps =
      rcdSlowSecantRhs mu eps := by
  have hs0 : 0 < 1 - mu ^ 2 := by
    nlinarith [sq_nonneg (1 - mu)]
  have hsqrt0 : Real.sqrt ((1 - mu ^ 2) ^ 2) = 1 - mu ^ 2 := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hs0]
  have hsqrtD : Real.sqrt (rcdDiscriminant mu eps) ^ 2 =
      rcdDiscriminant mu eps := Real.sq_sqrt hdisc
  have hden : Real.sqrt (rcdDiscriminant mu eps) + (1 - mu ^ 2) ≠ 0 := by
    positivity
  have hdiscExp := rcdDiscriminant_expansion mu eps
  rw [rcdSlowEigenvalue, rcdSlowSecantRhs]
  rw [rcdTrace_expansion]
  field_simp [heps, hden]
  nlinarith [hsqrtD, hdiscExp]

theorem rcdSlowSecantRhs_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (rcdSlowSecantRhs mu) (𝓝 0)
      (𝓝 (-2 * mu / (1 + mu))) := by
  have hs0 : 0 < 1 - mu ^ 2 := by
    nlinarith [sq_nonneg (1 - mu)]
  have hdisc0 : rcdDiscriminant mu 0 = (1 - mu ^ 2) ^ 2 :=
    rcdDiscriminant_zero mu
  have hsqrt0 : Real.sqrt (rcdDiscriminant mu 0) = 1 - mu ^ 2 := by
    rw [hdisc0, Real.sqrt_sq_eq_abs, abs_of_pos hs0]
  have hdisc_cont : ContinuousAt (rcdDiscriminant mu) 0 := by
    unfold rcdDiscriminant rcdTrace rcdDet
    fun_prop
  have hsqrt_cont : ContinuousAt (fun eps => Real.sqrt (rcdDiscriminant mu eps)) 0 :=
    hdisc_cont.sqrt
  have hden0 : Real.sqrt (rcdDiscriminant mu 0) + (1 - mu ^ 2) ≠ 0 := by
    rw [hsqrt0]
    exact ne_of_gt (by linarith)
  have hnum_cont :
      ContinuousAt (fun eps => rcdDiscLinear mu + rcdDiscQuadratic mu * eps) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hden_cont :
      ContinuousAt (fun eps => Real.sqrt (rcdDiscriminant mu eps) + (1 - mu ^ 2)) 0 :=
    hsqrt_cont.add continuousAt_const
  have hcont : ContinuousAt (rcdSlowSecantRhs mu) 0 := by
    unfold rcdSlowSecantRhs
    exact (continuousAt_const.add (hnum_cont.div hden_cont hden0)).div_const 2
  have ht := hcont.tendsto
  rw [show rcdSlowSecantRhs mu 0 = -2 * mu / (1 + mu) by
    simp [rcdSlowSecantRhs, hsqrt0, rcdTraceSlope, rcdDiscLinear,
      rcdDiscQuadratic]
    have hden1 : 1 + mu ≠ 0 := by positivity
    have hden2 : 1 - mu ^ 2 ≠ 0 := ne_of_gt hs0
    field_simp [hden1, hden2]
    ring] at ht
  exact ht

/-- Along the dimension scale `eps = 1 / n`, the slow eigenvalue has the
paper's explicit first-order coefficient.  This is the analytic bridge that
was missing from the finite algebra in `RcdFull`. -/
theorem rcd_slow_scaled_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * (rcdSlowEigenvalue mu (1 / (n : ℝ)) - 1))
      atTop (𝓝 (-2 * mu / (1 + mu))) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsec := (rcdSlowSecantRhs_tendsto hmu hmu1).comp hinv
  refine hsec.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hn))
  have heps0 : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have heps2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hformula := rcd_slow_secant_formula hmu hmu1
    (one_div_ne_zero hn0) (rcdDiscriminant_nonneg heps0 heps2)
  simp only [Function.comp_apply]
  rw [← hformula]
  field_simp [hn0]

/-- The slow spectral mode after `n*K` with-replacement updates converges to
the fixed-epoch exponential appearing in the sharp RCD comparison. -/
theorem rcd_slow_power_nK_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    Tendsto
      (fun n : ℕ => rcdSlowEigenvalue mu (1 / (n : ℝ)) ^ (n * K))
      atTop (𝓝 (Real.exp (-2 * mu * K / (1 + mu)))) := by
  have hbase := Real.tendsto_one_add_pow_exp_of_tendsto
    (rcd_slow_scaled_tendsto hmu hmu1)
  have hbase' :
      Tendsto (fun n : ℕ => rcdSlowEigenvalue mu (1 / (n : ℝ)) ^ n)
        atTop (𝓝 (Real.exp (-2 * mu / (1 + mu)))) := by
    convert hbase using 1 <;> simp
  have hpow := hbase'.pow K
  convert hpow using 1
  · funext n
    rw [pow_mul]
  · rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [ne_of_gt (by positivity : 0 < 1 + mu)]

/-! ## Decay of the fast mode -/

theorem rcdFastEigenvalue_continuousAt (mu : ℝ) :
    ContinuousAt (rcdFastEigenvalue mu) 0 := by
  unfold rcdFastEigenvalue rcdDiscriminant rcdTrace rcdDet
  fun_prop

theorem rcd_fast_at_inv_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ => rcdFastEigenvalue mu (1 / (n : ℝ)))
      atTop (𝓝 (mu ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (rcdFastEigenvalue_continuousAt mu).tendsto.comp hinv
  rw [rcdFastEigenvalue_zero hmu.le hmu1.le] at h
  exact h

/-- A varying scalar mode converging strictly inside the unit interval dies
when raised to `n*K`, for every positive fixed `K`. -/
theorem varying_mode_power_nK_tendsto_zero
    {f : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hf : Tendsto f atTop (𝓝 c)) {K : ℕ} (hK : K ≠ 0) :
    Tendsto (fun n => f n ^ (n * K)) atTop (𝓝 0) := by
  let q : ℝ := (1 + c) / 2
  have hcq : c < q := by
    dsimp [q]
    linarith
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    linarith
  have habs_lim : Tendsto (fun n => |f n|) atTop (𝓝 c) := by
    have := hf.abs
    simpa [abs_of_nonneg hc0] using this
  have hevent : ∀ᶠ n in atTop, |f n| < q :=
    habs_lim.eventually (Iio_mem_nhds hcq)
  have hqK : q ^ K < 1 := pow_lt_one₀ hq0 hq1 hK
  have hqpow0 : Tendsto (fun n : ℕ => (q ^ K) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0 K) hqK
  have hqpow : Tendsto (fun n : ℕ => q ^ (n * K)) atTop (𝓝 0) := by
    convert hqpow0 using 1
    funext n
    rw [Nat.mul_comm, pow_mul]
  have hbound : ∀ᶠ n in atTop, |f n ^ (n * K)| ≤ q ^ (n * K) := by
    filter_upwards [hevent] with n hn
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hn.le _
  have habs_zero : Tendsto (fun n => |f n ^ (n * K)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hqpow
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs_zero

theorem rcd_fast_power_nK_tendsto_zero
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : K ≠ 0) :
    Tendsto
      (fun n : ℕ => rcdFastEigenvalue mu (1 / (n : ℝ)) ^ (n * K))
      atTop (𝓝 0) := by
  apply varying_mode_power_nK_tendsto_zero (sq_nonneg mu)
  · nlinarith [sq_nonneg (1 - mu)]
  · exact rcd_fast_at_inv_tendsto hmu hmu1
  · exact hK

/-! ## Exact two-mode formula for the RCD observable -/

def rcdObservableRow (gamma : ℝ) : Fin 2 → ℝ := ![1, gamma]

def rcdScalarMoment (mu eps gamma : ℝ) (t : ℕ) : ℝ :=
  rcdObservableRow gamma ⬝ᵥ
    ((rcdMomentMatrix mu eps) ^ t *ᵥ slowRight)

def rcdScalarMomentOne (mu eps gamma : ℝ) : ℝ :=
  1 - mu * (2 - mu) * eps + gamma * mu ^ 2 * eps

@[simp] theorem rcdScalarMoment_zero (mu eps gamma : ℝ) :
    rcdScalarMoment mu eps gamma 0 = 1 := by
  simp [rcdScalarMoment, rcdObservableRow, slowRight, dotProduct,
    Fin.sum_univ_succ]

theorem rcdScalarMoment_one (mu eps gamma : ℝ) :
    rcdScalarMoment mu eps gamma 1 = rcdScalarMomentOne mu eps gamma := by
  simp [rcdScalarMoment, rcdScalarMomentOne, rcdObservableRow, slowRight,
    rcdMomentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Direct two-by-two Cayley--Hamilton identity for the exact RCD moment
matrix. -/
theorem rcdMomentMatrix_cayley_hamilton (mu eps : ℝ) :
    rcdMomentMatrix mu eps * rcdMomentMatrix mu eps =
      rcdTrace mu eps • rcdMomentMatrix mu eps -
        rcdDet mu eps • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rcdMomentMatrix, rcdTrace, rcdDet, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

theorem rcdMomentMatrix_pow_recurrence (mu eps : ℝ) (t : ℕ) :
    (rcdMomentMatrix mu eps) ^ (t + 2) =
      rcdTrace mu eps • (rcdMomentMatrix mu eps) ^ (t + 1) -
        rcdDet mu eps • (rcdMomentMatrix mu eps) ^ t := by
  let M := rcdMomentMatrix mu eps
  calc
    M ^ (t + 2) = M ^ t * M ^ 2 := by rw [pow_add]
    _ = M ^ t * (rcdTrace mu eps • M -
        rcdDet mu eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [show M ^ 2 = M * M by simp [pow_two],
        rcdMomentMatrix_cayley_hamilton]
    _ = rcdTrace mu eps • M ^ (t + 1) -
        rcdDet mu eps • M ^ t := by
      simp [Matrix.mul_sub, Matrix.mul_smul, pow_succ]

theorem rcdScalarMoment_recurrence (mu eps gamma : ℝ) (t : ℕ) :
    rcdScalarMoment mu eps gamma (t + 2) =
      rcdTrace mu eps * rcdScalarMoment mu eps gamma (t + 1) -
        rcdDet mu eps * rcdScalarMoment mu eps gamma t := by
  unfold rcdScalarMoment
  rw [rcdMomentMatrix_pow_recurrence]
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Closed form of a scalar second-order recurrence with two distinct roots.
Keeping this lemma scalar avoids importing an unproved varying-eigenvector
perturbation result. -/
theorem second_order_recurrence_closed_form
    (u : ℕ → ℝ) (tr det z w : ℝ)
    (hzw : z ≠ w) (hsum : z + w = tr) (hprod : z * w = det)
    (hrec : ∀ t, u (t + 2) = tr * u (t + 1) - det * u t) :
    ∀ t,
      u t = ((u 1 - w * u 0) / (z - w)) * z ^ t +
        ((z * u 0 - u 1) / (z - w)) * w ^ t := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero =>
      have hden : z - w ≠ 0 := sub_ne_zero.mpr hzw
      simp only [pow_zero, mul_one]
      field_simp [hden]
      ring
  | one =>
      have hden : z - w ≠ 0 := sub_ne_zero.mpr hzw
      simp only [pow_one]
      field_simp [hden]
      ring
  | more t ht ht1 =>
      have hzchar : z ^ 2 = tr * z - det := by
        rw [← hsum, ← hprod]
        ring
      have hwchar : w ^ 2 = tr * w - det := by
        rw [← hsum, ← hprod]
        ring
      have hzpow : z ^ (t + 2) = tr * z ^ (t + 1) - det * z ^ t := by
        calc
          z ^ (t + 2) = z ^ t * z ^ 2 := by rw [pow_add]
          _ = z ^ t * (tr * z - det) := by rw [hzchar]
          _ = tr * z ^ (t + 1) - det * z ^ t := by
            rw [pow_succ]
            ring
      have hwpow : w ^ (t + 2) = tr * w ^ (t + 1) - det * w ^ t := by
        calc
          w ^ (t + 2) = w ^ t * w ^ 2 := by rw [pow_add]
          _ = w ^ t * (tr * w - det) := by rw [hwchar]
          _ = tr * w ^ (t + 1) - det * w ^ t := by
            rw [pow_succ]
            ring
      rw [hrec t, ht, ht1, hzpow, hwpow]
      ring

def rcdSlowModeCoefficient (mu eps gamma : ℝ) : ℝ :=
  (rcdScalarMomentOne mu eps gamma - rcdFastEigenvalue mu eps) /
    (rcdSlowEigenvalue mu eps - rcdFastEigenvalue mu eps)

def rcdFastModeCoefficient (mu eps gamma : ℝ) : ℝ :=
  (rcdSlowEigenvalue mu eps - rcdScalarMomentOne mu eps gamma) /
    (rcdSlowEigenvalue mu eps - rcdFastEigenvalue mu eps)

theorem rcdScalarMoment_two_mode
    {mu eps gamma : ℝ} (hdisc : 0 ≤ rcdDiscriminant mu eps)
    (hdiff : Real.sqrt (rcdDiscriminant mu eps) ≠ 0) (t : ℕ) :
    rcdScalarMoment mu eps gamma t =
      rcdSlowModeCoefficient mu eps gamma * rcdSlowEigenvalue mu eps ^ t +
        rcdFastModeCoefficient mu eps gamma * rcdFastEigenvalue mu eps ^ t := by
  have hzw : rcdSlowEigenvalue mu eps ≠ rcdFastEigenvalue mu eps := by
    intro h
    apply hdiff
    rw [← rcd_eigenvalue_diff mu eps, h, sub_self]
  have hclosed := second_order_recurrence_closed_form
    (rcdScalarMoment mu eps gamma) (rcdTrace mu eps) (rcdDet mu eps)
    (rcdSlowEigenvalue mu eps) (rcdFastEigenvalue mu eps) hzw
    (rcd_eigenvalue_sum mu eps) (rcd_eigenvalue_product hdisc)
    (rcdScalarMoment_recurrence mu eps gamma) t
  rw [rcdScalarMoment_zero, rcdScalarMoment_one] at hclosed
  simpa [rcdSlowModeCoefficient, rcdFastModeCoefficient] using hclosed

theorem rcdSlowEigenvalue_continuousAt (mu : ℝ) :
    ContinuousAt (rcdSlowEigenvalue mu) 0 := by
  unfold rcdSlowEigenvalue rcdDiscriminant rcdTrace rcdDet
  fun_prop

theorem rcdSlowModeCoefficient_continuousAt
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    ContinuousAt (rcdSlowModeCoefficient mu · gamma) 0 := by
  have hden :
      rcdSlowEigenvalue mu 0 - rcdFastEigenvalue mu 0 ≠ 0 := by
    rw [rcdSlowEigenvalue_zero hmu.le hmu1.le,
      rcdFastEigenvalue_zero hmu.le hmu1.le]
    nlinarith [sq_nonneg (1 - mu)]
  have hone : ContinuousAt (rcdScalarMomentOne mu · gamma) 0 := by
    unfold rcdScalarMomentOne
    fun_prop
  unfold rcdSlowModeCoefficient
  exact (hone.sub (rcdFastEigenvalue_continuousAt mu)).div
    ((rcdSlowEigenvalue_continuousAt mu).sub
      (rcdFastEigenvalue_continuousAt mu)) hden

theorem rcdFastModeCoefficient_continuousAt
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    ContinuousAt (rcdFastModeCoefficient mu · gamma) 0 := by
  have hden :
      rcdSlowEigenvalue mu 0 - rcdFastEigenvalue mu 0 ≠ 0 := by
    rw [rcdSlowEigenvalue_zero hmu.le hmu1.le,
      rcdFastEigenvalue_zero hmu.le hmu1.le]
    nlinarith [sq_nonneg (1 - mu)]
  have hone : ContinuousAt (rcdScalarMomentOne mu · gamma) 0 := by
    unfold rcdScalarMomentOne
    fun_prop
  unfold rcdFastModeCoefficient
  exact ((rcdSlowEigenvalue_continuousAt mu).sub hone).div
    ((rcdSlowEigenvalue_continuousAt mu).sub
      (rcdFastEigenvalue_continuousAt mu)) hden

@[simp] theorem rcdSlowModeCoefficient_zero
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    rcdSlowModeCoefficient mu 0 gamma = 1 := by
  have hden : 1 - mu ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (1 - mu)]
  rw [rcdSlowModeCoefficient, rcdSlowEigenvalue_zero hmu.le hmu1.le,
    rcdFastEigenvalue_zero hmu.le hmu1.le]
  simp [rcdScalarMomentOne, hden]

@[simp] theorem rcdFastModeCoefficient_zero
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    rcdFastModeCoefficient mu 0 gamma = 0 := by
  rw [rcdFastModeCoefficient, rcdSlowEigenvalue_zero hmu.le hmu1.le,
    rcdFastEigenvalue_zero hmu.le hmu1.le]
  simp [rcdScalarMomentOne]

theorem rcd_slow_coefficient_at_inv_tendsto
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ => rcdSlowModeCoefficient mu (1 / (n : ℝ)) gamma)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (rcdSlowModeCoefficient_continuousAt
    (gamma := gamma) hmu hmu1).tendsto.comp hinv
  rwa [rcdSlowModeCoefficient_zero hmu hmu1] at h

theorem rcd_fast_coefficient_at_inv_tendsto
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ => rcdFastModeCoefficient mu (1 / (n : ℝ)) gamma)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (rcdFastModeCoefficient_continuousAt
    (gamma := gamma) hmu hmu1).tendsto.comp hinv
  rwa [rcdFastModeCoefficient_zero hmu hmu1] at h

/-- Full fixed-epoch RCD observable limit, including the varying mode
coefficients.  Any fixed output row whose first coordinate is one has the
same limit; the normalized function-value row is a special case below. -/
theorem rcdScalarMoment_nK_tendsto
    {mu gamma : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : K ≠ 0) :
    Tendsto
      (fun n : ℕ =>
        rcdScalarMoment mu (1 / (n : ℝ)) gamma (n * K))
      atTop (𝓝 (Real.exp (-2 * mu * K / (1 + mu)))) := by
  have hslowTerm := (rcd_slow_coefficient_at_inv_tendsto
    (gamma := gamma) hmu hmu1).mul
      (rcd_slow_power_nK_tendsto hmu hmu1 K)
  have hfastTerm := (rcd_fast_coefficient_at_inv_tendsto
    (gamma := gamma) hmu hmu1).mul
      (rcd_fast_power_nK_tendsto_zero hmu hmu1 hK)
  have hsum := hslowTerm.add hfastTerm
  simp only [one_mul, zero_mul, add_zero] at hsum
  refine hsum.congr' ?_
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hslowRoot :
      Tendsto (fun n : ℕ => rcdSlowEigenvalue mu (1 / (n : ℝ)))
        atTop (𝓝 1) := by
    have h := (rcdSlowEigenvalue_continuousAt mu).tendsto.comp hinv
    rwa [rcdSlowEigenvalue_zero hmu.le hmu1.le] at h
  have hrootDiff := hslowRoot.sub (rcd_fast_at_inv_tendsto hmu hmu1)
  have hlimne : 1 - mu ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (1 - mu)]
  have heventDiff : ∀ᶠ n : ℕ in atTop,
      rcdSlowEigenvalue mu (1 / (n : ℝ)) -
        rcdFastEigenvalue mu (1 / (n : ℝ)) ≠ 0 :=
    hrootDiff.eventually_ne hlimne
  filter_upwards [eventually_ge_atTop 2, heventDiff] with n hn hdiff
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hn))
  have heps0 : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have heps2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hsqrtne : Real.sqrt (rcdDiscriminant mu (1 / (n : ℝ))) ≠ 0 := by
    rwa [← rcd_eigenvalue_diff mu (1 / (n : ℝ))]
  exact (rcdScalarMoment_two_mode
    (rcdDiscriminant_nonneg heps0 heps2) hsqrtne (n * K)).symm

def rcdEnergyGamma (mu : ℝ) : ℝ := (1 - mu) / mu

def rcdFunctionValueRatioMoment (mu eps : ℝ) (t : ℕ) : ℝ :=
  rcdScalarMoment mu eps (rcdEnergyGamma mu) t

theorem rcdFunctionValueRatioMoment_nK_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : K ≠ 0) :
    Tendsto
      (fun n : ℕ =>
        rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K))
      atTop (𝓝 (Real.exp (-2 * mu * K / (1 + mu)))) := by
  exact rcdScalarMoment_nK_tendsto hmu hmu1 hK

theorem rcdFunctionValueRatioMoment_nK_tendsto_all
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    Tendsto
      (fun n : ℕ =>
        rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) (n * K))
      atTop (𝓝 (Real.exp (-2 * mu * K / (1 + mu)))) := by
  by_cases hK : K = 0
  · subst K
    simp [rcdFunctionValueRatioMoment]
  · exact rcdFunctionValueRatioMoment_nK_tendsto hmu hmu1 hK

/-! ## Identification with the exact finite RCD function-value expectation -/

theorem finiteMarkovAverage_add
    {iota X : Type*} [Fintype iota]
    (step : iota → X → X) (F G : X → ℝ) :
    ∀ t x, finiteMarkovAverage step t (fun y => F y + G y) x =
      finiteMarkovAverage step t F x + finiteMarkovAverage step t G x := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      simp only [finiteMarkovAverage_succ, ih]
      exact finiteUniformAverage_add _ _

theorem rcdEquiQ_energy
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (mu : ℝ) (x : iota → ℝ) :
    energy (rcdEquiQ mu) x =
      mu * normSq x + (1 - mu) * (vecSum x) ^ 2 := by
  unfold energy normSq vecSum dotProduct
  simp_rw [rcdEquiQ_mulVec]
  unfold vecSum
  simp_rw [show ∀ i,
      x i * (mu * x i + (1 - mu) * (∑ j, x j)) =
        mu * x i ^ 2 + (1 - mu) * (∑ j, x j) * x i by
    intro i
    ring]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem rcdExpectedEnergy_eq_moments
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (mu : ℝ) (t : ℕ) (x : iota → ℝ) :
    rcdExpectedEnergy (rcdEquiQ mu) t x =
      mu * rcdFiniteMoments mu t x 0 +
        (1 - mu) * rcdFiniteMoments mu t x 1 := by
  unfold rcdExpectedEnergy rcdFiniteMoments
  rw [show energy (rcdEquiQ mu) =
      (fun y => mu * normSq y + (1 - mu) * (vecSum y) ^ 2) by
    funext y
    exact rcdEquiQ_energy mu y]
  rw [finiteMarkovAverage_add,
    finiteMarkovAverage_mul, finiteMarkovAverage_mul]
  simp [rcdMomentVector]

theorem rcdMomentVector_of_norm_sum
    {iota : Type*} [Fintype iota] (x : iota → ℝ)
    (hnorm : normSq x = 1) (hsum : vecSum x = 0) :
    rcdMomentVector x = slowRight := by
  funext k
  fin_cases k <;> simp [rcdMomentVector, slowRight, hnorm, hsum]

theorem rcd_function_ratio_eq_scalarMoment
    {iota : Type*} [Fintype iota] [DecidableEq iota] [Nonempty iota]
    {mu : ℝ} (hmu : mu ≠ 0) (t : ℕ) (x : iota → ℝ)
    (hnorm : normSq x = 1) (hsum : vecSum x = 0) :
    rcdExpectedEnergy (rcdEquiQ mu) t x /
        energy (rcdEquiQ mu) x =
      rcdFunctionValueRatioMoment mu (1 / Fintype.card iota) t := by
  rw [rcdExpectedEnergy_eq_moments, rcdEquiQ_energy,
    rcdFiniteMoments_eq_matrix_pow, rcdMomentVector_of_norm_sum x hnorm hsum]
  simp [hnorm, hsum]
  let v := (rcdMomentMatrix mu (1 / Fintype.card iota)) ^ t *ᵥ slowRight
  have halg :
      (mu * v 0 + (1 - mu) * v 1) / mu =
        rcdObservableRow ((1 - mu) / mu) ⬝ᵥ v := by
    simp [rcdObservableRow, dotProduct, Fin.sum_univ_succ]
    field_simp [hmu]
  simpa [rcdFunctionValueRatioMoment, rcdScalarMoment,
    rcdEnergyGamma, v] using halg

/-! A concrete deterministic initialization in `1⊥`. -/

theorem vecSum_basisVec
    {iota : Type*} [Fintype iota] [DecidableEq iota] (i : iota) :
    vecSum (basisVec i) = 1 := by
  simp [vecSum, basisVec]

theorem vecSum_smul
    {iota : Type*} [Fintype iota] (c : ℝ) (x : iota → ℝ) :
    vecSum (c • x) = c * vecSum x := by
  simp [vecSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

theorem normSq_smul
    {iota : Type*} [Fintype iota] (c : ℝ) (x : iota → ℝ) :
    normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.mul_sum]

theorem normSq_basisVec_sub
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {i j : iota} (hij : i ≠ j) :
    normSq (basisVec i - basisVec j) = 2 := by
  classical
  have hii : ∑ k, (basisVec i k) ^ 2 = 1 := by
    simp [basisVec]
  have hjj : ∑ k, (basisVec j k) ^ 2 = 1 := by
    simp [basisVec]
  have hij0 : ∑ k, basisVec i k * basisVec j k = 0 := by
    change basisVec i ⬝ᵥ basisVec j = 0
    rw [basisVec_dot]
    simp [basisVec, hij]
  have hcross2 : ∑ k, (2 * basisVec i k) * basisVec j k = 0 := by
    calc
      ∑ k, (2 * basisVec i k) * basisVec j k =
          2 * (∑ k, basisVec i k * basisVec j k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hij0]; ring
  unfold normSq
  simp_rw [Pi.sub_apply, sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hii, hjj, hcross2]
  norm_num

def rcdFirstIndex {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

def rcdSecondIndex {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

theorem rcdFirstIndex_ne_secondIndex {n : ℕ} (hn : 2 ≤ n) :
    rcdFirstIndex hn ≠ rcdSecondIndex hn := by
  intro h
  have := congrArg Fin.val h
  norm_num [rcdFirstIndex, rcdSecondIndex] at this

def rcdDeterministicInit {n : ℕ} (hn : 2 ≤ n) : Fin n → ℝ :=
  (1 / Real.sqrt 2) •
    (basisVec (rcdFirstIndex hn) - basisVec (rcdSecondIndex hn))

theorem rcdDeterministicInit_vecSum {n : ℕ} (hn : 2 ≤ n) :
    vecSum (rcdDeterministicInit hn) = 0 := by
  rw [rcdDeterministicInit, vecSum_smul]
  have hsub : vecSum
      (basisVec (rcdFirstIndex hn) - basisVec (rcdSecondIndex hn)) =
      vecSum (basisVec (rcdFirstIndex hn)) -
        vecSum (basisVec (rcdSecondIndex hn)) := by
    unfold vecSum
    simp_rw [Pi.sub_apply]
    rw [Finset.sum_sub_distrib]
  rw [hsub, vecSum_basisVec, vecSum_basisVec]
  ring

theorem rcdDeterministicInit_normSq {n : ℕ} (hn : 2 ≤ n) :
    normSq (rcdDeterministicInit hn) = 1 := by
  rw [rcdDeterministicInit, normSq_smul,
    normSq_basisVec_sub (rcdFirstIndex_ne_secondIndex hn)]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt0]
  nlinarith

/-- The deterministic unit vector above has exactly the scalar moment ratio
used in the asymptotic lower construction. -/
theorem rcd_deterministic_function_ratio_eq
    {n : ℕ} (hn : 2 ≤ n) {mu : ℝ} (hmu : mu ≠ 0) (t : ℕ) :
    rcdExpectedEnergy (rcdEquiQ mu) t (rcdDeterministicInit hn) /
        energy (rcdEquiQ mu) (rcdDeterministicInit hn) =
      rcdFunctionValueRatioMoment mu (1 / (n : ℝ)) t := by
  letI : Nonempty (Fin n) := ⟨rcdFirstIndex hn⟩
  simpa using rcd_function_ratio_eq_scalarMoment hmu t
    (rcdDeterministicInit hn) (rcdDeterministicInit_normSq hn)
      (rcdDeterministicInit_vecSum hn)

/-- Every strict lower threshold below the limiting RCD factor is attained,
eventually in dimension, by the explicit deterministic initialization. -/
theorem rcd_eventually_deterministic_ratio_gt
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : K ≠ 0) {R : ℝ}
    (hR : R < Real.exp (-2 * mu * K / (1 + mu))) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      R < rcdExpectedEnergy (rcdEquiQ mu) (n * K)
          (rcdDeterministicInit hn) /
        energy (rcdEquiQ mu) (rcdDeterministicInit hn) := by
  have hev := (rcdFunctionValueRatioMoment_nK_tendsto hmu hmu1 hK).eventually
    (Ioi_mem_nhds hR)
  filter_upwards [hev] with n hnlim
  intro hn
  rw [rcd_deterministic_function_ratio_eq hn hmu.ne' (n * K)]
  exact hnlim

/-! ## Euclidean covariance lower-growth chain -/

/-- Coefficients of `u_k` and `v_k` in the first component of the exact
exchangeable covariance recursion. -/
def equiEuclideanA (mu : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * equiA mu n - equiB mu n) /
    ((n : ℝ) * ((n : ℝ) - 1))

def equiEuclideanB (mu : ℝ) (n : ℕ) : ℝ :=
  (equiB mu n - equiA mu n) / ((n : ℝ) - 1)

theorem equiCovarianceMap_fst (mu : ℝ) (n : ℕ) (u v : ℝ) :
    (equiCovarianceMap mu n (u, v)).1 =
      equiEuclideanA mu n * u + equiEuclideanB mu n * v := by
  rfl

theorem equiCovarianceMap_one_one_fst
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) :
    (equiCovarianceMap mu n (1, 1)).1 = equiB mu n / (n : ℝ) := by
  rw [equiCovarianceMap_fst]
  unfold equiEuclideanA equiEuclideanB
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn1cast : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hn0, hn1]
  ring

theorem equiCovarianceMap_fst_lower
    {mu eta u v : ℝ} {n : ℕ}
    (hetaA : eta ≤ equiEuclideanA mu n)
    (hB : 0 ≤ equiEuclideanB mu n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    eta * u ≤ (equiCovarianceMap mu n (u, v)).1 := by
  rw [equiCovarianceMap_fst]
  calc
    eta * u ≤ equiEuclideanA mu n * u :=
      mul_le_mul_of_nonneg_right hetaA hu
    _ ≤ equiEuclideanA mu n * u + equiEuclideanB mu n * v :=
      le_add_of_nonneg_right (mul_nonneg hB hv)

/-- Version of the scalar geometric induction retaining the dimension factor
created by the all-ones first epoch. -/
theorem geometric_lower_induction_scaled
    (u : ℕ → ℝ) (n eta : ℝ)
    (heta : 0 ≤ eta) (hu1 : n * eta ≤ u 1)
    (hstep : ∀ k, eta * u k ≤ u (k + 1)) :
    ∀ K ≥ 1, n * eta ^ K ≤ u K := by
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
          n * eta ^ (K + 1) = eta * (n * eta ^ K) := by
            rw [pow_succ]
            ring
          _ ≤ eta * u K := mul_le_mul_of_nonneg_left ih' heta
          _ ≤ u (K + 1) := hstep K

/-- Once the eventual first-row coefficient inequalities are available, the
exact covariance recursion forces `u_K ≥ n*eta^K`. -/
theorem euclidean_covariance_scaled_lower
    (u v : ℕ → ℝ) (mu eta : ℝ) (n : ℕ)
    (heta : 0 ≤ eta)
    (hetaA : eta ≤ equiEuclideanA mu n)
    (hB : 0 ≤ equiEuclideanB mu n)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hu1 : (n : ℝ) * eta ≤ u 1)
    (hrec : ∀ k, (u (k + 1), v (k + 1)) =
      equiCovarianceMap mu n (u k, v k)) :
    ∀ K ≥ 1, (n : ℝ) * eta ^ K ≤ u K := by
  apply geometric_lower_induction_scaled u (n : ℝ) eta heta hu1
  intro k
  calc
    eta * u k ≤ (equiCovarianceMap mu n (u k, v k)).1 :=
      equiCovarianceMap_fst_lower hetaA hB (hu k) (hv k)
    _ = u (k + 1) := by rw [← hrec k]

/-! ## Pathwise envelope and second-to-first conversion -/

def equiTrajectoryNormRatio {n : ℕ} (mu : ℝ)
    (order : List (Fin n)) : ℝ :=
  Real.sqrt
    (equiNormSq (equiSweep mu order (equiOnes : Fin n → ℝ)) / (n : ℝ))

theorem equiOnes_normSq (n : ℕ) :
    equiNormSq (equiOnes : Fin n → ℝ) = (n : ℝ) := by
  simp [equiNormSq, equiOnes]

theorem equiTrajectoryNormRatio_nonneg
    {n : ℕ} (mu : ℝ) (order : List (Fin n)) :
    0 ≤ equiTrajectoryNormRatio mu order := Real.sqrt_nonneg _

theorem equiTrajectoryNormRatio_le_energy_envelope
    {n : ℕ} (hn : 1 ≤ n) {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (order : List (Fin n)) :
    equiTrajectoryNormRatio mu order ≤
      Real.sqrt ((mu + (1 - mu) * (n : ℝ)) / mu) := by
  unfold equiTrajectoryNormRatio
  apply Real.sqrt_le_sqrt
  have hb := equiSweep_normSq_bound (n := n) hmu hmu1 order
    (equiOnes : Fin n → ℝ)
  rw [equiOnes_normSq] at hb
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_le_iff₀ hnR]
  simpa [mul_assoc] using hb

theorem equiEnergyEnvelope_le_sqrt_n_div_mu
    {n : ℕ} (hn : 1 ≤ n) {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1) :
    Real.sqrt ((mu + (1 - mu) * (n : ℝ)) / mu) ≤
      Real.sqrt (n : ℝ) / mu := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : mu + (1 - mu) * (n : ℝ) ≤ (n : ℝ) := by
    nlinarith
  have hquot : (mu + (1 - mu) * (n : ℝ)) / mu ≤
      (n : ℝ) / mu := div_le_div_of_nonneg_right hnum hmu.le
  have hsqrtmu_pos : 0 < Real.sqrt mu := Real.sqrt_pos.2 hmu
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by positivity)
  have hsqrtmu_le_one : Real.sqrt mu ≤ 1 := by
    have h := Real.sqrt_le_sqrt hmu1
    simpa using h
  have hmu_le_sqrt : mu ≤ Real.sqrt mu := by
    have hsquare := Real.sq_sqrt hmu.le
    nlinarith [Real.sqrt_nonneg mu]
  calc
    Real.sqrt ((mu + (1 - mu) * (n : ℝ)) / mu) ≤
        Real.sqrt ((n : ℝ) / mu) := Real.sqrt_le_sqrt hquot
    _ = Real.sqrt (n : ℝ) / Real.sqrt mu := by
      rw [Real.sqrt_div (by positivity)]
    _ ≤ Real.sqrt (n : ℝ) / mu :=
      (div_le_div_iff_of_pos_left hsqrtn_pos hsqrtmu_pos hmu).2 hmu_le_sqrt

theorem equiTrajectoryNormRatio_le_sqrt_n_div_mu
    {n : ℕ} (hn : 1 ≤ n) {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (order : List (Fin n)) :
    equiTrajectoryNormRatio mu order ≤ Real.sqrt (n : ℝ) / mu :=
  (equiTrajectoryNormRatio_le_energy_envelope hn hmu hmu1 order).trans
    (equiEnergyEnvelope_le_sqrt_n_div_mu hn hmu hmu1)

/-- Finite-sample form of the Euclidean conversion after the covariance
lower bound supplies `u_K ≥ n*eta^K`. -/
theorem euclidean_first_average_sqrt_lower
    {Omega : Type*} [Fintype Omega] [Nonempty Omega]
    (Z : Omega → ℝ) {n K : ℕ} (hn : 1 ≤ n)
    {mu eta uK : ℝ} (hmu : 0 < mu)
    (hZ0 : ∀ omega, 0 ≤ Z omega)
    (hZupper : ∀ omega, Z omega ≤ Real.sqrt (n : ℝ) / mu)
    (hsecond : (∑ omega, (Z omega) ^ 2) / (Fintype.card Omega : ℝ) = uK)
    (huK : (n : ℝ) * eta ^ K ≤ uK) :
    mu * eta ^ K * Real.sqrt (n : ℝ) ≤
      (∑ omega, Z omega) / (Fintype.card Omega : ℝ) := by
  have hM : 0 < Real.sqrt (n : ℝ) / mu := by positivity
  have hconvert := bounded_second_average_to_first Z
    (Real.sqrt (n : ℝ) / mu) hM hZ0 hZupper
  rw [hsecond] at hconvert
  have hlower :
      ((n : ℝ) * eta ^ K) / (Real.sqrt (n : ℝ) / mu) ≤
        (∑ omega, Z omega) / (Fintype.card Omega : ℝ) :=
    (div_le_div_of_nonneg_right huK hM.le).trans hconvert
  have hsqrt0 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hsquare : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hid :
      ((n : ℝ) * eta ^ K) / (Real.sqrt (n : ℝ) / mu) =
        mu * eta ^ K * Real.sqrt (n : ℝ) := by
    field_simp [hmu.ne', hsqrt0]
    rw [hsquare]
    ring
  rw [← hid]
  exact hlower

/-- Final quantifier step: a positive `sqrt(n)` lower bound rules out every
dimension-free finite-epoch Euclidean guarantee, even when the family is
only defined for dimensions at least two. -/
theorem no_dimension_free_euclidean_from_sqrt_lower
    (F : ℕ → ℕ → ℝ) {mu eta : ℝ}
    (hmu : 0 < mu) (heta : 0 < eta) {K : ℕ}
    (hF : ∀ n : ℕ, 2 ≤ n →
      mu * eta ^ K * Real.sqrt (n : ℝ) ≤ F n K)
    (target : ℝ) :
    ∃ n, 2 ≤ n ∧ target < F n K := by
  have ha : 0 < mu * eta ^ K := mul_pos hmu (pow_pos heta K)
  obtain ⟨m, hm⟩ := sqrt_dimension_unbounded ha (target := target)
  let n := m + 2
  have hmn : m ≤ n := by simp [n]
  have hsqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hmn
  have hscale : mu * eta ^ K * Real.sqrt (m : ℝ) ≤
      mu * eta ^ K * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt ha.le
  refine ⟨n, by simp [n], ?_⟩
  exact hm.trans_le (hscale.trans (hF n (by simp [n])))

/-! ## Reduction of the coefficient asymptotics to the two statistic limits -/

def equiAOverN (mu : ℝ) (n : ℕ) : ℝ := equiA mu n / (n : ℝ)

def equiBOverNSq (mu : ℝ) (n : ℕ) : ℝ :=
  equiB mu n / (n : ℝ) ^ 2

/-- `a_n → rho` follows algebraically from `A_n/n → 2rho` and
`B_n/n² → rho`. -/
theorem equiEuclideanA_tendsto_of_statistics
    {mu rho0 : ℝ}
    (hA : Tendsto (equiAOverN mu) atTop (𝓝 (2 * rho0)))
    (hB : Tendsto (equiBOverNSq mu) atTop (𝓝 rho0)) :
    Tendsto (equiEuclideanA mu) atTop (𝓝 rho0) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv)
  have hquot := (hA.sub hB).div hden one_ne_zero
  have hquot' : Tendsto
      (fun n : ℕ =>
        (equiAOverN mu n - equiBOverNSq mu n) /
          (1 - (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 rho0) := by
    change Tendsto
      (fun n : ℕ =>
        (equiAOverN mu n - equiBOverNSq mu n) /
          (1 - (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 ((2 * rho0 - rho0) / 1)) at hquot
    convert hquot using 1 <;> ring
  refine hquot'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn1cast : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    linarith
  unfold equiAOverN equiBOverNSq equiEuclideanA
  field_simp [hn0, hn1]

/-- The off-diagonal first-row coefficient satisfies `b_n/n → rho` under
the same two statistic limits. -/
theorem equiEuclideanB_over_n_tendsto_of_statistics
    {mu rho0 : ℝ}
    (hA : Tendsto (equiAOverN mu) atTop (𝓝 (2 * rho0)))
    (hB : Tendsto (equiBOverNSq mu) atTop (𝓝 rho0)) :
    Tendsto (fun n : ℕ => equiEuclideanB mu n / (n : ℝ))
      atTop (𝓝 rho0) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hA2 : Tendsto
      (fun n : ℕ => equiAOverN mu n * ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hA.mul hinv
  have hden : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv)
  have hquot := (hB.sub hA2).div hden one_ne_zero
  have hquot' : Tendsto
      (fun n : ℕ =>
        (equiBOverNSq mu n -
            equiAOverN mu n * ((1 : ℝ) / (n : ℝ))) /
          (1 - (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 rho0) := by
    change Tendsto
      (fun n : ℕ =>
        (equiBOverNSq mu n -
            equiAOverN mu n * ((1 : ℝ) / (n : ℝ))) /
          (1 - (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 ((rho0 - 0) / 1)) at hquot
    simpa using hquot
  refine hquot'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn1cast : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 1 < n by omega)
    linarith
  unfold equiAOverN equiBOverNSq equiEuclideanB
  field_simp [hn0, hn1]

/-- For every `eta < rho`, the statistic limits imply exactly the three
eventual inequalities used by the Euclidean covariance induction: the
diagonal coefficient lower bound, positivity of the off-diagonal
coefficient, and the all-ones first-epoch lower bound. -/
theorem eventually_euclidean_coefficient_bounds
    {mu rho0 eta : ℝ} (hrho : 0 < rho0) (heta : eta < rho0)
    (hA : Tendsto (equiAOverN mu) atTop (𝓝 (2 * rho0)))
    (hB : Tendsto (equiBOverNSq mu) atTop (𝓝 rho0)) :
    ∀ᶠ n : ℕ in atTop,
      eta ≤ equiEuclideanA mu n ∧
      0 ≤ equiEuclideanB mu n ∧
      (n : ℝ) * eta ≤ equiB mu n / (n : ℝ) := by
  have haLim := equiEuclideanA_tendsto_of_statistics hA hB
  have hbLim := equiEuclideanB_over_n_tendsto_of_statistics hA hB
  have hea : ∀ᶠ n : ℕ in atTop, eta < equiEuclideanA mu n :=
    haLim.eventually_const_lt heta
  have hebn : ∀ᶠ n : ℕ in atTop, 0 < equiEuclideanB mu n / (n : ℝ) :=
    hbLim.eventually_const_lt hrho
  have heinit : ∀ᶠ n : ℕ in atTop, eta < equiBOverNSq mu n :=
    hB.eventually_const_lt heta
  filter_upwards [eventually_ge_atTop 2, hea, hebn, heinit]
    with n hn ha hb hinit
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨ha.le, ?_, ?_⟩
  · have := mul_pos hb hnR
    simpa [div_mul_cancel₀ _ hnR.ne'] using this.le
  · unfold equiBOverNSq at hinit
    have hmul := mul_le_mul_of_nonneg_left hinit.le (sq_nonneg (n : ℝ))
    field_simp [hnR.ne'] at hmul ⊢
    nlinarith

/-- With the closed-form `B_n/n²` limit imported, only the normalized
Frobenius statistic `A_n/n → 2 rho_mu` remains to obtain the concrete
Euclidean coefficient bounds. -/
theorem eventually_euclidean_coefficient_bounds_of_A_limit
    {mu eta : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (heta : eta < rho mu)
    (hA : Tendsto (equiAOverN mu) atTop (𝓝 (2 * rho mu))) :
    ∀ᶠ n : ℕ in atTop,
      eta ≤ equiEuclideanA mu n ∧
      0 ≤ equiEuclideanB mu n ∧
      (n : ℝ) * eta ≤ equiB mu n / (n : ℝ) := by
  apply eventually_euclidean_coefficient_bounds (rho_pos hmu hmu1) heta hA
  change Tendsto (fun n : ℕ => equiB mu n / (n : ℝ) ^ 2)
    atTop (𝓝 (rho mu))
  exact equiB_normalized_tendsto hmu hmu1

/-- Unconditional paper-specialized coefficient bounds, obtained from the
kernel-checked `A_n/n` and `B_n/n²` limits. -/
theorem eventually_euclidean_coefficient_bounds_concrete
    {mu eta : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (heta : eta < rho mu) :
    ∀ᶠ n : ℕ in atTop,
      eta ≤ equiEuclideanA mu n ∧
      0 ≤ equiEuclideanB mu n ∧
      (n : ℝ) * eta ≤ equiB mu n / (n : ℝ) := by
  apply eventually_euclidean_coefficient_bounds_of_A_limit hmu hmu1 heta
  change Tendsto (fun n : ℕ => equiA mu n / (n : ℝ))
    atTop (𝓝 (2 * rho mu))
  simpa [rho] using equiA_normalized_tendsto hmu.le hmu1

/-- Fixed-dimension end-to-end Euclidean bridge.  The only probabilistic
input left explicit is the exact second-moment identity `hsecond`; every
other step (covariance growth, pathwise envelope, and first-moment
conversion) is discharged here. -/
theorem euclidean_fixed_dimension_sqrt_lower
    {Omega : Type*} [Fintype Omega] [Nonempty Omega]
    {n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K)
    (orders : Omega → List (Fin n))
    (u v : ℕ → ℝ) {mu eta : ℝ}
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (heta : 0 ≤ eta)
    (hetaA : eta ≤ equiEuclideanA mu n)
    (hB : 0 ≤ equiEuclideanB mu n)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hu1 : (n : ℝ) * eta ≤ u 1)
    (hrec : ∀ k, (u (k + 1), v (k + 1)) =
      equiCovarianceMap mu n (u k, v k))
    (hsecond :
      (∑ omega, (equiTrajectoryNormRatio mu (orders omega)) ^ 2) /
          (Fintype.card Omega : ℝ) = u K) :
    mu * eta ^ K * Real.sqrt (n : ℝ) ≤
      (∑ omega, equiTrajectoryNormRatio mu (orders omega)) /
        (Fintype.card Omega : ℝ) := by
  have huK : (n : ℝ) * eta ^ K ≤ u K :=
    euclidean_covariance_scaled_lower u v mu eta n heta hetaA hB hu hv
      hu1 hrec K hK
  exact euclidean_first_average_sqrt_lower
    (fun omega => equiTrajectoryNormRatio mu (orders omega))
    (Nat.one_le_iff_ne_zero.mpr (by omega)) hmu
    (fun omega => equiTrajectoryNormRatio_nonneg mu (orders omega))
    (fun omega => equiTrajectoryNormRatio_le_sqrt_n_div_mu
      (Nat.one_le_iff_ne_zero.mpr (by omega)) hmu hmu1 (orders omega))
    hsecond huK

/-! ## Recursive finite-permutation expectation for the Euclidean endpoint -/

/-- Euclidean error relative to the norm of the all-ones initialization. -/
def equiStateNormRatio {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (equiNormSq x / (n : ℝ))

/-- Exact finite expectation after `K` independent uniformly random
permutation epochs, starting from the all-ones vector. -/
def equiExpectedEuclideanRatio (mu : ℝ) (n K : ℕ) : ℝ :=
  finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
    equiStateNormRatio (equiOnes : Fin n → ℝ)

theorem equiStateNormRatio_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ equiStateNormRatio x := Real.sqrt_nonneg _

theorem equiStateNormRatio_sq {n : ℕ} (x : Fin n → ℝ) :
    (equiStateNormRatio x) ^ 2 = equiNormSq x / (n : ℝ) := by
  unfold equiStateNormRatio
  rw [Real.sq_sqrt]
  exact div_nonneg (by unfold equiNormSq; positivity) (Nat.cast_nonneg n)

theorem equiPermutationEpochStep_energy_le {n : ℕ} (mu : ℝ)
    (sigma : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    equiEnergy mu (equiPermutationEpochStep mu sigma x) ≤
      equiEnergy mu x := by
  exact equiSweep_energy_le mu ((List.finRange n).map sigma) x

/-- Pointwise comparison may be propagated through an exact recursive
finite average when the comparison is needed only on a preserved invariant. -/
theorem finiteMarkovAverage_mono_of_invariant
    {iota X : Type*} [Fintype iota] [Nonempty iota]
    (step : iota → X → X) (P : X → Prop) (F G : X → ℝ)
    (hFG : ∀ x, P x → F x ≤ G x)
    (hstep : ∀ i x, P x → P (step i x)) :
    ∀ t x, P x →
      finiteMarkovAverage step t F x ≤ finiteMarkovAverage step t G x := by
  intro t
  induction t with
  | zero =>
      intro x hx
      exact hFG x hx
  | succ t ih =>
      intro x hx
      simp only [finiteMarkovAverage_succ]
      exact finiteUniformAverage_mono fun i => ih (step i x) (hstep i x hx)

theorem finiteUniformAverage_nonneg
    {iota : Type*} [Fintype iota] (F : iota → ℝ)
    (hF : ∀ i, 0 ≤ F i) : 0 ≤ finiteUniformAverage F := by
  unfold finiteUniformAverage
  exact div_nonneg (Finset.sum_nonneg fun i _ => hF i) (Nat.cast_nonneg _)

theorem finiteMarkovAverage_nonneg
    {iota X : Type*} [Fintype iota]
    (step : iota → X → X) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∀ t x, 0 ≤ finiteMarkovAverage step t F x := by
  intro t
  induction t with
  | zero => exact hF
  | succ t ih =>
      intro x
      exact finiteUniformAverage_nonneg _ fun i => ih (step i x)

theorem finiteMarkovAverage_congr
    {iota X : Type*} [Fintype iota]
    (step : iota → X → X) {F G : X → ℝ}
    (hFG : ∀ x, F x = G x) :
    ∀ t x, finiteMarkovAverage step t F x =
      finiteMarkovAverage step t G x := by
  intro t
  induction t with
  | zero => exact hFG
  | succ t ih =>
      intro x
      simp only [finiteMarkovAverage_succ]
      congr 1
      funext i
      exact ih (step i x)

theorem finiteMarkovAverage_sum
    {iota kappa X : Type*} [Fintype iota] [Fintype kappa]
    (step : iota → X → X) (F : kappa → X → ℝ) :
    ∀ t x,
      finiteMarkovAverage step t (fun y => ∑ k, F k y) x =
        ∑ k, finiteMarkovAverage step t (F k) x := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      simp only [finiteMarkovAverage_succ, ih]
      exact (finiteUniformAverage_sum
        (fun i => fun k => finiteMarkovAverage step t (F k) (step i x))).symm

/-- Every state whose energy is no larger than that of the all-ones start
obeys the same `sqrt(n)/mu` Euclidean envelope as every RPCD trajectory. -/
theorem equiStateNormRatio_le_of_energy_le_ones
    {n : ℕ} (hn : 1 ≤ n) {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (x : Fin n → ℝ)
    (hx : equiEnergy mu x ≤
      equiEnergy mu (equiOnes : Fin n → ℝ)) :
    equiStateNormRatio x ≤ Real.sqrt (n : ℝ) / mu := by
  have hlo := equiEnergy_lower_normSq hmu1 x
  have hupp := equiEnergy_upper_normSq hmu1
    (equiOnes : Fin n → ℝ)
  rw [equiOnes_normSq] at hupp
  have hchain :
      mu * equiNormSq x ≤
        (mu + (1 - mu) * (n : ℝ)) * (n : ℝ) :=
    hlo.trans (hx.trans hupp)
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hratio :
      equiNormSq x / (n : ℝ) ≤
        (mu + (1 - mu) * (n : ℝ)) / mu := by
    apply (div_le_div_iff₀ hnR hmu).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hchain
  exact (Real.sqrt_le_sqrt hratio).trans
    (equiEnergyEnvelope_le_sqrt_n_div_mu hn hmu hmu1)

/-- Exact recursive finite expectations inherit the pathwise
`Z^2 ≤ (sqrt(n)/mu) Z` conversion. -/
theorem equiFiniteEpoch_second_le_envelope_mul_first
    {n K : ℕ} (hn : 1 ≤ n) {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1) :
    finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
        (fun x => (equiStateNormRatio x) ^ 2)
        (equiOnes : Fin n → ℝ) ≤
      (Real.sqrt (n : ℝ) / mu) * equiExpectedEuclideanRatio mu n K := by
  let P : (Fin n → ℝ) → Prop := fun x =>
    equiEnergy mu x ≤ equiEnergy mu (equiOnes : Fin n → ℝ)
  let M : ℝ := Real.sqrt (n : ℝ) / mu
  have hcomp : ∀ x, P x →
      (equiStateNormRatio x) ^ 2 ≤ M * equiStateNormRatio x := by
    intro x hx
    simpa [pow_two, M] using mul_le_mul_of_nonneg_right
      (equiStateNormRatio_le_of_energy_le_ones hn hmu hmu1 x hx)
      (equiStateNormRatio_nonneg x)
  have hinv : ∀ sigma x, P x →
      P (equiPermutationEpochStep mu sigma x) := by
    intro sigma x hx
    exact (equiPermutationEpochStep_energy_le mu sigma x).trans hx
  have hmono := finiteMarkovAverage_mono_of_invariant
    (equiPermutationEpochStep (n := n) mu) P
    (fun x => (equiStateNormRatio x) ^ 2)
    (fun x => M * equiStateNormRatio x) hcomp hinv K
    (equiOnes : Fin n → ℝ) (le_refl _)
  rw [finiteMarkovAverage_mul] at hmono
  exact hmono

/-- A lower bound on the exact recursively averaged squared Euclidean ratio
implies the desired lower bound on the true expected Euclidean ratio. -/
theorem equiExpectedEuclideanRatio_lower_of_second
    {n K : ℕ} (hn : 1 ≤ n) {mu eta : ℝ}
    (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (hsecond :
      (n : ℝ) * eta ^ K ≤
        finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          (fun x => (equiStateNormRatio x) ^ 2)
          (equiOnes : Fin n → ℝ)) :
    mu * eta ^ K * Real.sqrt (n : ℝ) ≤
      equiExpectedEuclideanRatio mu n K := by
  have hupper := equiFiniteEpoch_second_le_envelope_mul_first
    (K := K) hn hmu hmu1
  have hM : 0 < Real.sqrt (n : ℝ) / mu := by positivity
  have hlower :
      ((n : ℝ) * eta ^ K) / (Real.sqrt (n : ℝ) / mu) ≤
        equiExpectedEuclideanRatio mu n K :=
    (div_le_iff₀ hM).2 (hsecond.trans (by simpa [mul_comm] using hupper))
  have hsqrt0 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hsquare : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hid :
      ((n : ℝ) * eta ^ K) / (Real.sqrt (n : ℝ) / mu) =
        mu * eta ^ K * Real.sqrt (n : ℝ) := by
    field_simp [hmu.ne', hsqrt0]
    rw [hsquare]
    ring
  rw [← hid]
  exact hlower

/-! ## Exact covariance identification of the recursively averaged moments -/

theorem vecMulVec_equiOnes_eq_covarianceUV
    {n : ℕ} (hn : 2 ≤ n) :
    Matrix.vecMulVec (equiOnes : Fin n → ℝ) equiOnes =
      equiCovarianceUV n 1 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  unfold equiCovarianceUV equiExchangeableCovariance
  ext i j
  simp only [Matrix.vecMulVec, equiOnes, mul_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.one_apply]
  field_simp [hn1]
  ring

/-- The source-oriented covariance iterator also satisfies the usual
right-recursion identity. -/
theorem equiCovarianceIter_succ_right
    (mu : ℝ) (n k : ℕ) (z : ℝ × ℝ) :
    equiCovarianceIter mu n (k + 1) z =
      equiCovarianceMap mu n (equiCovarianceIter mu n k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [equiCovarianceIter_succ, ih]
      rfl

/-- Exact normalized squared-norm moment of the true finite RPCD process
from the all-ones initialization. -/
theorem equiPermutationExpected_normSq_div_eq_covarianceIter_fst
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ) :
    finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
        (fun y => equiNormSq y / (n : ℝ))
        (equiOnes : Fin n → ℝ) =
      (equiCovarianceIter mu n K (1, 1)).1 := by
  let z := equiCovarianceIter mu n K (1, 1)
  have houter := equiPermutationExpectedOuter_eq_covarianceIter
    (n := n) mu K (equiOnes : Fin n → ℝ)
  rw [vecMulVec_equiOnes_eq_covarianceUV hn,
    equiPermutationCovarianceIter_covarianceUV hn] at houter
  have htrace := congrArg Matrix.trace houter
  rw [trace_equiCovarianceUV hn] at htrace
  have hraw :
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          equiNormSq (equiOnes : Fin n → ℝ) =
        (n : ℝ) * z.1 := by
    calc
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          equiNormSq (equiOnes : Fin n → ℝ) =
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun y => ∑ i : Fin n, y i * y i)
            (equiOnes : Fin n → ℝ) := by
              apply finiteMarkovAverage_congr
              intro y
              simp [equiNormSq, pow_two]
      _ = ∑ i : Fin n,
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun y => y i * y i) (equiOnes : Fin n → ℝ) :=
        finiteMarkovAverage_sum _ _ K _
      _ = (n : ℝ) * z.1 := by
        simpa [Matrix.trace, Matrix.diag, equiPermutationExpectedOuter, z]
          using htrace
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show (fun y : Fin n → ℝ => equiNormSq y / (n : ℝ)) =
      fun y => ((n : ℝ)⁻¹) * equiNormSq y by
    funext y
    rw [inv_mul_eq_div]]
  rw [finiteMarkovAverage_mul, hraw]
  simp [z, hn0]

/-- Exact normalized squared-sum moment of the same finite RPCD process. -/
theorem equiPermutationExpected_vecSumSq_div_eq_covarianceIter_snd
    {n : ℕ} (hn : 2 ≤ n) (mu : ℝ) (K : ℕ) :
    finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
        (fun y => (equiVecSum y) ^ 2 / (n : ℝ) ^ 2)
        (equiOnes : Fin n → ℝ) =
      (equiCovarianceIter mu n K (1, 1)).2 := by
  let z := equiCovarianceIter mu n K (1, 1)
  have houter := equiPermutationExpectedOuter_eq_covarianceIter
    (n := n) mu K (equiOnes : Fin n → ℝ)
  rw [vecMulVec_equiOnes_eq_covarianceUV hn,
    equiPermutationCovarianceIter_covarianceUV hn] at houter
  have htotal := congrArg matrixTotal houter
  rw [matrixTotal_equiCovarianceUV hn,
    matrixTotal_eq_double_sum] at htotal
  have hsumprod (y : Fin n → ℝ) :
      (equiVecSum y) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, y i * y j := by
    unfold equiVecSum
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hraw :
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          (fun y => (equiVecSum y) ^ 2) (equiOnes : Fin n → ℝ) =
        (n : ℝ) ^ 2 * z.2 := by
    calc
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          (fun y => (equiVecSum y) ^ 2) (equiOnes : Fin n → ℝ) =
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun y => ∑ i : Fin n, ∑ j : Fin n, y i * y j)
            (equiOnes : Fin n → ℝ) := by
              apply finiteMarkovAverage_congr
              exact hsumprod
      _ = ∑ i : Fin n,
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun y => ∑ j : Fin n, y i * y j)
            (equiOnes : Fin n → ℝ) :=
        finiteMarkovAverage_sum _ _ K _
      _ = ∑ i : Fin n, ∑ j : Fin n,
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun y => y i * y j) (equiOnes : Fin n → ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact finiteMarkovAverage_sum _ _ K _
      _ = (n : ℝ) ^ 2 * z.2 := by
        simpa [equiPermutationExpectedOuter, z] using htotal
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show (fun y : Fin n → ℝ => (equiVecSum y) ^ 2 / (n : ℝ) ^ 2) =
      fun y => (((n : ℝ) ^ 2)⁻¹) * (equiVecSum y) ^ 2 by
    funext y
    rw [inv_mul_eq_div]]
  rw [finiteMarkovAverage_mul, hraw]
  simp [z, hn0]

/-- Fully instantiated fixed-dimension Euclidean lower bound for the actual
nested uniform-permutation RPCD process. -/
theorem equiExpectedEuclideanRatio_sqrt_lower_of_coefficients
    {n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K)
    {mu eta : ℝ} (hmu : 0 < mu) (hmu1 : mu ≤ 1) (heta : 0 ≤ eta)
    (hetaA : eta ≤ equiEuclideanA mu n)
    (hB : 0 ≤ equiEuclideanB mu n)
    (hinit : (n : ℝ) * eta ≤ equiB mu n / (n : ℝ)) :
    mu * eta ^ K * Real.sqrt (n : ℝ) ≤
      equiExpectedEuclideanRatio mu n K := by
  let u : ℕ → ℝ := fun k => (equiCovarianceIter mu n k (1, 1)).1
  let v : ℕ → ℝ := fun k => (equiCovarianceIter mu n k (1, 1)).2
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    change 0 ≤ (equiCovarianceIter mu n k (1, 1)).1
    rw [← equiPermutationExpected_normSq_div_eq_covarianceIter_fst hn]
    exact finiteMarkovAverage_nonneg _ _ (fun y =>
      div_nonneg (by unfold equiNormSq; positivity) (Nat.cast_nonneg n)) k _
  have hv : ∀ k, 0 ≤ v k := by
    intro k
    change 0 ≤ (equiCovarianceIter mu n k (1, 1)).2
    rw [← equiPermutationExpected_vecSumSq_div_eq_covarianceIter_snd hn]
    exact finiteMarkovAverage_nonneg _ _ (fun y =>
      div_nonneg (sq_nonneg _) (sq_nonneg (n : ℝ))) k _
  have hrec : ∀ k, (u (k + 1), v (k + 1)) =
      equiCovarianceMap mu n (u k, v k) := by
    intro k
    simpa [u, v] using equiCovarianceIter_succ_right mu n k (1, 1)
  have hu1eq : u 1 = equiB mu n / (n : ℝ) := by
    change (equiCovarianceMap mu n (1, 1)).1 = equiB mu n / (n : ℝ)
    exact equiCovarianceMap_one_one_fst hn mu
  have hu1 : (n : ℝ) * eta ≤ u 1 := hinit.trans_eq hu1eq.symm
  have huK : (n : ℝ) * eta ^ K ≤ u K :=
    euclidean_covariance_scaled_lower u v mu eta n heta hetaA hB hu hv
      hu1 hrec K hK
  have hsq :
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          (fun x => (equiStateNormRatio x) ^ 2)
          (equiOnes : Fin n → ℝ) = u K := by
    calc
      finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
          (fun x => (equiStateNormRatio x) ^ 2)
          (equiOnes : Fin n → ℝ) =
          finiteMarkovAverage (equiPermutationEpochStep (n := n) mu) K
            (fun x => equiNormSq x / (n : ℝ))
            (equiOnes : Fin n → ℝ) := by
              apply finiteMarkovAverage_congr
              exact equiStateNormRatio_sq
      _ = u K := equiPermutationExpected_normSq_div_eq_covarianceIter_fst
        hn mu K
  apply equiExpectedEuclideanRatio_lower_of_second
    (Nat.one_le_iff_ne_zero.mpr (by omega)) hmu hmu1
  exact huK.trans_eq hsq.symm

/-- For every fixed positive `eta < rho(mu)` and positive epoch count, the
true expected Euclidean ratio has the paper's eventual `sqrt(n)` lower
growth. -/
theorem eventually_equiExpectedEuclideanRatio_sqrt_lower
    {mu eta : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (heta0 : 0 < eta) (hetaR : eta < rho mu)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      mu * eta ^ K * Real.sqrt (n : ℝ) ≤
        equiExpectedEuclideanRatio mu n K := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_euclidean_coefficient_bounds_concrete hmu hmu1 hetaR]
    with n hn hcoeff
  exact equiExpectedEuclideanRatio_sqrt_lower_of_coefficients
    hn hK hmu hmu1.le heta0.le hcoeff.1 hcoeff.2.1 hcoeff.2.2

/-- Unconditional Euclidean obstruction headline: at every fixed positive
number of RPCD epochs, the expected relative Euclidean error is unbounded
over dimension on the admissible equicorrelation family. -/
theorem no_dimension_free_equiExpectedEuclideanRatio
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : 1 ≤ K) (target : ℝ) :
    ∃ n, 2 ≤ n ∧ target < equiExpectedEuclideanRatio mu n K := by
  let eta : ℝ := rho mu / 2
  have hrho : 0 < rho mu := rho_pos hmu hmu1
  have heta0 : 0 < eta := by dsimp [eta]; linarith
  have hetaR : eta < rho mu := by dsimp [eta]; linarith
  have hev := eventually_equiExpectedEuclideanRatio_sqrt_lower
    hmu hmu1 heta0 hetaR hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have ha : 0 < mu * eta ^ K := mul_pos hmu (pow_pos heta0 K)
  obtain ⟨m, hm⟩ := sqrt_dimension_unbounded ha (target := target)
  let n := m + N + 2
  have hmle : m ≤ n := by dsimp [n]; omega
  have hNle : N ≤ n := by dsimp [n]; omega
  have hsqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hmle
  have hscale : mu * eta ^ K * Real.sqrt (m : ℝ) ≤
      mu * eta ^ K * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt ha.le
  refine ⟨n, by simp [n], ?_⟩
  exact hm.trans_le (hscale.trans (hN n hNle))

/-! ## Logical worst-case lower bridge for RCD -/

/-- Any scalar that uniformly upper-bounds the deterministic equicorrelation
ratios in all dimensions must be at least the sharp RCD limiting factor. -/
theorem rcd_limit_le_of_deterministic_dimensionwise_upper
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    {K : ℕ} (hK : K ≠ 0) {R : ℝ}
    (hR : ∀ n (hn : 2 ≤ n),
      rcdExpectedEnergy (rcdEquiQ mu) (n * K) (rcdDeterministicInit hn) /
          energy (rcdEquiQ mu) (rcdDeterministicInit hn) ≤ R) :
    Real.exp (-2 * mu * K / (1 + mu)) ≤ R := by
  apply le_of_tendsto (rcdFunctionValueRatioMoment_nK_tendsto hmu hmu1 hK)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [← rcd_deterministic_function_ratio_eq hn hmu.ne' (n * K)]
  exact hR n hn

end


end MergedRpcdAudit
