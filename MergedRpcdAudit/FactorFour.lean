import MergedRpcdAudit.RateConstants

/-!
# Factor-four comparison of worst-case accuracy thresholds

This module formalizes the scalar argument used in the manuscript's
RPCD--RCD comparison.  In the unit-diagonal normalization,
`kappa = 1 / mu`.  The RPCD upper threshold is bounded by four times the
RCD lower threshold, and the same comparison survives natural-number
ceilings.  The final theorem is deliberately phrased using hypotheses on two
accuracy thresholds, so it can be applied to the manuscript's worst-case quantities
without introducing a duplicate `sSup`-based definition here.
-/

namespace MergedRpcdAudit

noncomputable section

/-- The universal RPCD contraction base after substituting
`mu = 1 / kappa`. -/
def kappaRpcdBase (kappa : ℝ) : ℝ :=
  1 - 1 / (2 * (kappa + 1))

/-- The exact logarithmic RPCD upper accuracy threshold in
`kappa_CD` notation. -/
def rpcdKappaThreshold (kappa epsilon : ℝ) : ℝ :=
  Real.log (1 / epsilon) / (-Real.log (kappaRpcdBase kappa))

/-- The RCD lower accuracy threshold supplied by the equicorrelation
construction, in `kappa_CD` notation. -/
def rcdKappaLowerThreshold (kappa epsilon : ℝ) : ℝ :=
  (kappa + 1) / 2 * Real.log (1 / epsilon)

theorem kappaRpcdBase_pos {kappa : ℝ} (hkappa : 1 < kappa) :
    0 < kappaRpcdBase kappa := by
  unfold kappaRpcdBase
  have hden : 0 < 2 * (kappa + 1) := by linarith
  have ht : 1 / (2 * (kappa + 1)) < 1 := by
    rw [div_lt_one hden]
    linarith
  linarith

theorem kappaRpcdBase_lt_one {kappa : ℝ} (hkappa : 1 < kappa) :
    kappaRpcdBase kappa < 1 := by
  unfold kappaRpcdBase
  have : 0 < 1 / (2 * (kappa + 1)) := by positivity
  linarith

/-- The elementary inequality `-log(1-t) >= t` at the RPCD value
`t = 1 / (2 (kappa + 1))`. -/
theorem kappa_rpcd_neg_log_lower {kappa : ℝ} (hkappa : 1 < kappa) :
    1 / (2 * (kappa + 1)) ≤ -Real.log (kappaRpcdBase kappa) := by
  have hbase : 0 < kappaRpcdBase kappa := kappaRpcdBase_pos hkappa
  have hlog := Real.log_le_sub_one_of_pos hbase
  unfold kappaRpcdBase at hlog ⊢
  linarith

theorem log_one_div_pos {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    0 < Real.log (1 / epsilon) := by
  exact Real.log_pos (one_lt_one_div hepsilon hepsilon1)

/-- The exact RPCD logarithmic threshold is no larger than the simpler
`2 (kappa + 1) log(1/epsilon)` threshold used in the paper. -/
theorem rpcdKappaThreshold_le_simplified {kappa epsilon : ℝ}
    (hkappa : 1 < kappa) (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon < 1) :
    rpcdKappaThreshold kappa epsilon ≤
      2 * (kappa + 1) * Real.log (1 / epsilon) := by
  let ell : ℝ := Real.log (1 / epsilon)
  let t : ℝ := 1 / (2 * (kappa + 1))
  let d : ℝ := -Real.log (kappaRpcdBase kappa)
  have hell : 0 ≤ ell := (log_one_div_pos hepsilon hepsilon1).le
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htd : t ≤ d := by
    simpa [t, d] using kappa_rpcd_neg_log_lower hkappa
  have hdiv : ell / d ≤ ell / t :=
    div_le_div_of_nonneg_left hell ht htd
  calc
    rpcdKappaThreshold kappa epsilon = ell / d := by
      rfl
    _ ≤ ell / t := hdiv
    _ = 2 * (kappa + 1) * ell := by
      dsimp [t]
      have hk : kappa + 1 ≠ 0 := by linarith
      field_simp [hk]

/-- The simplified RPCD real threshold is exactly four times the RCD
lower real threshold. -/
theorem simplified_rpcd_eq_four_rcdKappaLowerThreshold
    (kappa epsilon : ℝ) :
    2 * (kappa + 1) * Real.log (1 / epsilon) =
      4 * rcdKappaLowerThreshold kappa epsilon := by
  unfold rcdKappaLowerThreshold
  ring

theorem rpcdKappaThreshold_le_four_rcdKappaLowerThreshold
    {kappa epsilon : ℝ} (hkappa : 1 < kappa)
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    rpcdKappaThreshold kappa epsilon ≤
      4 * rcdKappaLowerThreshold kappa epsilon := by
  calc
    rpcdKappaThreshold kappa epsilon ≤
        2 * (kappa + 1) * Real.log (1 / epsilon) :=
      rpcdKappaThreshold_le_simplified hkappa hepsilon hepsilon1
    _ = 4 * rcdKappaLowerThreshold kappa epsilon :=
      simplified_rpcd_eq_four_rcdKappaLowerThreshold kappa epsilon

/-- Natural ceilings preserve multiplication by four in the direction used
by the accuracy-threshold comparison: `ceil(4a) <= 4 ceil(a)` for `a >= 0`. -/
theorem natCeil_four_mul_le {a : ℝ} (_ha : 0 ≤ a) :
    ⌈4 * a⌉₊ ≤ 4 * ⌈a⌉₊ := by
  rw [Nat.ceil_le]
  have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  calc
    4 * a ≤ 4 * (⌈a⌉₊ : ℝ) := by nlinarith
    _ = ((4 * ⌈a⌉₊ : ℕ) : ℝ) := by norm_num

theorem rcdKappaLowerThreshold_nonneg {kappa epsilon : ℝ}
    (hkappa : 1 < kappa) (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon < 1) :
    0 ≤ rcdKappaLowerThreshold kappa epsilon := by
  unfold rcdKappaLowerThreshold
  have hlog : 0 < Real.log (1 / epsilon) :=
    log_one_div_pos hepsilon hepsilon1
  positivity

/-- Ceiling form of the manuscript's scalar comparison. -/
theorem ceil_rpcdKappaThreshold_le_four_ceil_rcdKappaLowerThreshold
    {kappa epsilon : ℝ} (hkappa : 1 < kappa)
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ⌈rpcdKappaThreshold kappa epsilon⌉₊ ≤
      4 * ⌈rcdKappaLowerThreshold kappa epsilon⌉₊ := by
  have hreal := rpcdKappaThreshold_le_four_rcdKappaLowerThreshold
    hkappa hepsilon hepsilon1
  have hceil :
      ⌈rpcdKappaThreshold kappa epsilon⌉₊ ≤
        ⌈4 * rcdKappaLowerThreshold kappa epsilon⌉₊ :=
    Nat.ceil_mono hreal
  exact hceil.trans
    (natCeil_four_mul_le
      (rcdKappaLowerThreshold_nonneg hkappa hepsilon hepsilon1))

/-- Manuscript-facing factor-four accuracy-threshold theorem.  If an RPCD
worst-case accuracy threshold is at most the verified RPCD upper threshold and an
RCD worst-case accuracy threshold is at least the verified RCD lower threshold, then
the former is at most four times the latter. -/
theorem factor_four_stopping_time_of_bounds
    {kappa epsilon : ℝ} {Krpcd Krcd : ℕ}
    (hkappa : 1 < kappa) (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon < 1)
    (hRpcd : Krpcd ≤ ⌈rpcdKappaThreshold kappa epsilon⌉₊)
    (hRcd : ⌈rcdKappaLowerThreshold kappa epsilon⌉₊ ≤ Krcd) :
    Krpcd ≤ 4 * Krcd := by
  calc
    Krpcd ≤ ⌈rpcdKappaThreshold kappa epsilon⌉₊ := hRpcd
    _ ≤ 4 * ⌈rcdKappaLowerThreshold kappa epsilon⌉₊ :=
      ceil_rpcdKappaThreshold_le_four_ceil_rcdKappaLowerThreshold
        hkappa hepsilon hepsilon1
    _ ≤ 4 * Krcd := Nat.mul_le_mul_left 4 hRcd

#print axioms kappa_rpcd_neg_log_lower
#print axioms ceil_rpcdKappaThreshold_le_four_ceil_rcdKappaLowerThreshold
#print axioms factor_four_stopping_time_of_bounds

end

end MergedRpcdAudit
