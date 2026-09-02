import Mathlib
import MergedRpcdAudit.EquicorrelationFull

/-!
# Normalized equicorrelation statistics

This module proves the two closed-form normalized limits `B_n/n²` and
`D_n/n²` used by both the RPCD worst-case lower bound and the Euclidean
obstruction.  The `A_n` and `C_n` limits are proved alongside the recursive
sweep/covariance development in `RpcdLowerEndToEnd`.
-/

namespace MergedRpcdAudit

open Filter Topology

noncomputable section

/-- The normalized equicorrelation top eigenvalue converges to `1-μ`. -/
theorem equiLambda_div_tendsto (mu : ℝ) :
    Tendsto (fun n : ℕ ↦
      (mu + (1 - mu) * (n : ℝ)) / (n : ℝ)) atTop
      (𝓝 (1 - mu)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hclean : Tendsto
      (fun n : ℕ ↦ mu * ((1 : ℝ) / (n : ℝ)) + (1 - mu)) atTop
      (𝓝 (1 - mu)) := by
    convert (tendsto_const_nhds.mul hinv).add tendsto_const_nhds using 1 <;> ring
  apply Tendsto.congr' _ hclean
  filter_upwards [eventually_atTop.2 ⟨1, fun _ n1 ↦ n1⟩] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

/-- Geometric powers vanish for the paper's fixed `0<μ<1` regime. -/
theorem equiMu_pow_tendsto_zero {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ ↦ mu ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  simpa [abs_of_pos hmu] using hmu1

/-- Exact normalized row-sum statistic limit `B_n/n² → ρ_μ`. -/
theorem equiB_normalized_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ ↦ equiB mu n / (n : ℝ) ^ 2) atTop
      (𝓝 (rho mu)) := by
  have hmu_ne_one : mu ≠ 1 := ne_of_lt hmu1
  have hmu_ne_neg_one : mu ≠ -1 := by linarith
  have hr : 1 - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hmu_ne_one)
  have hp : 1 + mu ≠ 0 := by linarith
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlam := equiLambda_div_tendsto mu
  have hpow := equiMu_pow_tendsto_zero hmu hmu1
  have hone : Tendsto (fun _n : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have htwo : Tendsto (fun _n : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  have honeMinus : Tendsto (fun n : ℕ ↦ (1 : ℝ) - mu ^ n) atTop
      (𝓝 1) := by
    convert hone.sub hpow using 1 <;> ring
  have hpowSq : Tendsto (fun n : ℕ ↦ (mu ^ n) ^ 2) atTop (𝓝 0) := by
    simpa using hpow.pow 2
  have honeMinusSq : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (mu ^ n) ^ 2)
      atTop (𝓝 1) := by
    convert hone.sub hpowSq using 1 <;> ring
  let clean : ℕ → ℝ := fun n ↦
    let ell := (mu + (1 - mu) * (n : ℝ)) / (n : ℝ)
    (1 / (n : ℝ)) -
      (2 * ell * (1 - mu ^ n) * (1 / (n : ℝ))) / (1 - mu) +
      (ell ^ 2 * (1 - (mu ^ n) ^ 2)) / ((1 - mu) * (1 + mu))
  have heq : (fun n : ℕ ↦ equiB mu n / (n : ℝ) ^ 2) =ᶠ[atTop] clean := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ n1 ↦ n1⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [equiB_closed_formula mu n hmu_ne_one hmu_ne_neg_one]
    dsimp only [clean]
    have hpow2 : mu ^ (2 * n) = (mu ^ n) ^ 2 := by
      rw [Nat.mul_comm 2 n, ← pow_mul]
    rw [hpow2]
    field_simp [hn0, hr, hp]
  have hsecond : Tendsto
      (fun n : ℕ ↦
        (2 * ((mu + (1 - mu) * (n : ℝ)) / (n : ℝ)) *
          (1 - mu ^ n) * (1 / (n : ℝ))) / (1 - mu)) atTop
      (𝓝 0) := by
    have h := (((htwo.mul hlam).mul honeMinus).mul hinv).div_const (1 - mu)
    convert h using 1 <;> ring
  have hthird : Tendsto
      (fun n : ℕ ↦
        ((((mu + (1 - mu) * (n : ℝ)) / (n : ℝ)) ^ 2) *
          (1 - (mu ^ n) ^ 2)) / ((1 - mu) * (1 + mu))) atTop
      (𝓝 (rho mu)) := by
    have h := ((hlam.pow 2).mul honeMinusSq).div_const ((1 - mu) * (1 + mu))
    convert h using 1
    unfold rho
    field_simp [hr, hp]
  have hclean : Tendsto clean atTop (𝓝 (rho mu)) := by
    dsimp only [clean]
    convert (hinv.sub hsecond).add hthird using 1 <;> ring
  exact hclean.congr' heq.symm

/-- Exact normalized total-sum statistic limit `D_n/n² → 0`. -/
theorem equiD_normalized_tendsto
    {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    Tendsto (fun n : ℕ ↦ equiD mu n / (n : ℝ) ^ 2) atTop
      (𝓝 0) := by
  have hmu_ne_one : mu ≠ 1 := ne_of_lt hmu1
  have hr : 1 - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hmu_ne_one)
  have hlam := equiLambda_div_tendsto mu
  have hpow := equiMu_pow_tendsto_zero hmu hmu1
  have hone : Tendsto (fun _n : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  let inner : ℕ → ℝ := fun n ↦
    1 - (((mu + (1 - mu) * (n : ℝ)) / (n : ℝ)) *
      (1 - mu ^ n)) / (1 - mu)
  have hinner : Tendsto inner atTop (𝓝 0) := by
    have honeMinus : Tendsto (fun n : ℕ ↦ (1 : ℝ) - mu ^ n) atTop
        (𝓝 1) := by
      convert hone.sub hpow using 1 <;> ring
    have hquot : Tendsto
        (fun n : ℕ ↦ (((mu + (1 - mu) * (n : ℝ)) / (n : ℝ)) *
          (1 - mu ^ n)) / (1 - mu)) atTop (𝓝 1) := by
      have h := (hlam.mul honeMinus).div_const (1 - mu)
      convert h using 1
      field_simp [hr]
    have h := hone.sub hquot
    simpa using h
  have heq : (fun n : ℕ ↦ equiD mu n / (n : ℝ) ^ 2) =ᶠ[atTop]
      fun n ↦ (inner n) ^ 2 := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ n1 ↦ n1⟩] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [equiD_closed_formula mu n hmu_ne_one]
    dsimp only [inner]
    field_simp [hn0, hr]
  have hs := (hinner.pow 2).congr' heq.symm
  simpa using hs

end

end MergedRpcdAudit
