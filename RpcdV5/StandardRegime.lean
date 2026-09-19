import RpcdV5.WorstCase

/-!
# Unrounded complexity in the standard accuracy regime

The revised manuscript simplifies the already proved uniform complexity
bounds when the conditioning budget is bounded away from one and
`log (1 / eps) / mu >= 1`. These are explicit two-sided estimates for the
actual least worst-case stopping thresholds, not assumptions about them.
The constants are sufficient for the stated order, not claimed optimal.
-/

namespace RpcdV5

noncomputable section

/-- On `0 < mu <= mu0 < 1`, the integer additive constant is absorbed once
the unrounded target complexity is at least one. -/
theorem rpcd_complexity_standard_regime_mu0 {mu mu0 eps : ℝ}
    (hmu : 0 < mu) (hbound : mu ≤ mu0) (hmu0 : mu0 < 1)
    (heps : 0 < eps) (heps1 : eps < 1)
    (haccuracy : 1 ≤ Real.log (1 / eps) / mu) :
    (1 - mu0) / 6 * (Real.log (1 / eps) / mu) ≤
        (rpcdComplexity mu eps hmu (lt_of_le_of_lt hbound hmu0) heps : ℝ) ∧
    (rpcdComplexity mu eps hmu (lt_of_le_of_lt hbound hmu0) heps : ℝ) ≤
        4 * (Real.log (1 / eps) / mu) := by
  have h := rpcd_complexity_uniform_constants hmu hbound hmu0 heps heps1
  constructor
  · have hc : 0 ≤ (1 - mu0) / 6 := by positivity
    nlinarith [h.1]
  · linarith [h.2]

/-- The revised manuscript's RPCD simplification: for fixed `delta > 0`,
`1 + delta <= kappa = 1 / mu`, and `kappa * log (1 / eps) >= 1`,
the exact worst-case threshold has order `kappa * log (1 / eps)`.
The explicit lower constant depends only on `delta`. -/
theorem rpcd_complexity_standard_regime {mu delta eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (hdelta : 0 < delta)
    (hkappa : 1 + delta ≤ 1 / mu)
    (heps : 0 < eps) (heps1 : eps < 1)
    (haccuracy : 1 ≤ Real.log (1 / eps) / mu) :
    delta / (6 * (1 + delta)) * (Real.log (1 / eps) / mu) ≤
        (rpcdComplexity mu eps hmu hmu1 heps : ℝ) ∧
    (rpcdComplexity mu eps hmu hmu1 heps : ℝ) ≤
        4 * (Real.log (1 / eps) / mu) := by
  have hd : 0 < 1 + delta := by linarith
  have hprod : (1 + delta) * mu ≤ 1 := (le_div_iff₀ hmu).mp hkappa
  have hbound : mu ≤ 1 / (1 + delta) := by
    apply (le_div_iff₀ hd).2
    nlinarith
  have hm0 : 1 / (1 + delta) < 1 := (div_lt_one hd).2 (by linarith)
  have h := rpcd_complexity_standard_regime_mu0 hmu hbound hm0 heps heps1 haccuracy
  have hid : (1 - 1 / (1 + delta)) / 6 = delta / (6 * (1 + delta)) := by
    field_simp; ring
  simpa only [hid] using h

/-- For RCD the standard accuracy simplification has absolute constants
throughout `0 < mu < 1`; no separation from `mu = 1` is needed. -/
theorem rcd_complexity_standard_regime {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1)
    (heps : 0 < eps) (heps1 : eps < 1)
    (haccuracy : 1 ≤ Real.log (1 / eps) / mu) :
    (Real.log (1 / eps) / mu) / 6 ≤
        (rcdComplexity mu eps hmu hmu1 heps : ℝ) ∧
    (rcdComplexity mu eps hmu hmu1 heps : ℝ) ≤
        2 * (Real.log (1 / eps) / mu) := by
  have h := rcd_complexity_uniform_constants hmu hmu1 heps heps1
  constructor
  · linarith [h.1]
  · linarith [h.2]

end

end RpcdV5
