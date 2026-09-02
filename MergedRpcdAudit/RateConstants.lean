import Mathlib

/-!
# Scalar rate constants used in the manuscript

The companion `FactorFour` module builds on these constants to verify the
manuscript's worst-case accuracy-threshold comparison.
-/

namespace MergedRpcdAudit

noncomputable section

def rho (mu : ℝ) : ℝ := (1 - mu) / (1 + mu)
def tau (mu : ℝ) : ℝ := mu / (1 + mu)
def barRho (mu : ℝ) : ℝ := 1 - mu / (2 * (1 + mu))
def chi (mu : ℝ) : ℝ := Real.exp (-2 * mu / (1 + mu))

theorem rho_pos {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    0 < rho mu := by
  unfold rho
  positivity

theorem rho_lt_one {mu : ℝ} (hmu : 0 < mu) : rho mu < 1 := by
  unfold rho
  have hden : 0 < 1 + mu := by positivity
  rw [div_lt_one hden]
  linarith

theorem tau_pos {mu : ℝ} (hmu : 0 < mu) : 0 < tau mu := by
  unfold tau
  positivity

theorem tau_lt_one {mu : ℝ} (hmu : 0 < mu) : tau mu < 1 := by
  unfold tau
  have hden : 0 < 1 + mu := by positivity
  rw [div_lt_one hden]
  linarith

theorem barRho_pos {mu : ℝ} (hmu : 0 < mu) : 0 < barRho mu := by
  unfold barRho
  have hden : 0 < 2 * (1 + mu) := by positivity
  rw [sub_pos, div_lt_one hden]
  linarith

theorem barRho_lt_one {mu : ℝ} (hmu : 0 < mu) : barRho mu < 1 := by
  unfold barRho
  have : 0 < mu / (2 * (1 + mu)) := by positivity
  linarith

theorem rho_ge_tau_iff {mu : ℝ} (hmu : 0 ≤ mu) :
    rho mu ≥ tau mu ↔ mu ≤ 1 / 2 := by
  unfold rho tau
  have hden : 0 < 1 + mu := by positivity
  change mu / (1 + mu) ≤ (1 - mu) / (1 + mu) ↔ mu ≤ 1 / 2
  rw [div_le_div_iff_of_pos_right hden]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

theorem barRho_sub_rho {mu : ℝ} (hmu : 0 < mu) :
    barRho mu - rho mu = 3 * mu / (2 * (1 + mu)) := by
  unfold barRho rho
  have hden : 1 + mu ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem rho_lt_barRho {mu : ℝ} (hmu : 0 < mu) : rho mu < barRho mu := by
  rw [← sub_pos, barRho_sub_rho hmu]
  positivity

/-- Strict RPCD advantage for the limiting common equicorrelation family. -/
theorem rho_lt_chi {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    rho mu < chi mu := by
  have hrho : 0 < rho mu := rho_pos hmu hmu1
  apply (Real.log_lt_iff_lt_exp hrho).mp
  calc
    Real.log (rho mu) < rho mu - 1 :=
      Real.log_lt_sub_one_of_pos hrho (ne_of_lt (rho_lt_one hmu))
    _ = -2 * mu / (1 + mu) := by
      unfold rho
      have hden : 1 + mu ≠ 0 := by positivity
      field_simp [hden]
      ring

theorem one_sub_rho {mu : ℝ} (hmu : 0 < mu) :
    1 - rho mu = 2 * mu / (1 + mu) := by
  unfold rho
  have hden : 1 + mu ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem one_sub_tau {mu : ℝ} (hmu : 0 < mu) :
    1 - tau mu = 1 / (1 + mu) := by
  unfold tau
  have hden : 1 + mu ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem min_candidate_coeff {mu : ℝ} (hmu : 0 < mu) :
    min (2 * mu / (1 + mu)) (1 / (1 + mu)) =
      min (2 * mu) 1 / (1 + mu) := by
  have hden : 0 < 1 + mu := by positivity
  by_cases h : 2 * mu ≤ 1
  · rw [min_eq_left h]
    rw [min_eq_left]
    exact (div_le_div_iff_of_pos_right hden).2 h
  · have h' : 1 ≤ 2 * mu := le_of_not_ge h
    rw [min_eq_right h']
    rw [min_eq_right]
    exact (div_le_div_iff_of_pos_right hden).2 h'

theorem rpcd_neg_log_lower {mu : ℝ} (hmu : 0 < mu) :
    mu / (2 * (1 + mu)) ≤ -Real.log (barRho mu) := by
  let t : ℝ := mu / (2 * (1 + mu))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    have hden : 0 < 2 * (1 + mu) := by positivity
    rw [div_lt_one hden]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr ht1)
  change Real.log (1 - t) ≤ (1 - t) - 1 at hlog
  change t ≤ -Real.log (barRho mu)
  simpa [barRho, t] using (neg_le_neg hlog)

theorem rcd_exponential_upper_scalar {mu : ℝ} {n K : ℕ}
    (hn : 0 < n) (hmun : mu ≤ n) :
    (1 - mu / n) ^ (n * K) ≤ Real.exp (-mu * K) := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hbase : 1 - mu / n ≤ Real.exp (-mu / n) := by
    convert Real.add_one_le_exp (-mu / n) using 1 <;> ring
  have hbase0 : 0 ≤ 1 - mu / n := by
    exact sub_nonneg.mpr ((div_le_one hnpos).2 hmun)
  have hp := pow_le_pow_left₀ hbase0 hbase (n * K)
  calc
    (1 - mu / n) ^ (n * K) ≤
        (Real.exp (-mu / n)) ^ (n * K) := hp
    _ = Real.exp (-mu * K) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num [Nat.cast_mul]
      field_simp [show (n : ℝ) ≠ 0 by positivity]

end

end MergedRpcdAudit
