import Mathlib

/-!
# Algebraic bridge from relaxed random reshuffling to exact RPCD

This file checks the deterministic algebra used in the manuscript's comparison
with the random-reshuffling result of Liu.  In particular, the cited
zero-variance epoch estimate is supplied below as an explicit hypothesis; this
module neither imports nor claims to formalize the external paper.

The checked chain is:

* a zero-variance epoch budget implies the relaxed contraction
  `Eₕ ≤ E₀ / (1 + h * μ)`;
* the relaxed-to-exact drop comparison transfers that contraction to exact
  RPCD;
* at `h = 1 / 6`, the transferred gain is
  `μ / (11 * (6 + μ))`, whose reciprocal coefficient is
  `66 / μ + 11` (equivalently `66 * κ + 11` when `κ = 1 / μ`).
-/

namespace MergedRpcdAudit

noncomputable section

/-- Contraction gain obtained after transferring an `h`-relaxed sweep to the
exact sweep. -/
def relaxedRrTransferGain (h mu : ℝ) : ℝ :=
  h ^ 2 * mu / ((2 - h) * (1 + h * mu))

/-- The scalar form of the zero-variance random-reshuffling epoch estimate.

The hypothesis `hbudget` is the only input from the cited reshuffling theorem
after the component-energy lower bounds have been summed. -/
theorem relaxed_rr_contraction_from_epoch_budget
    {h mu E₀ Eₕ : ℝ}
    (hh : 0 ≤ h) (hmu : 0 ≤ mu)
    (hbudget : h * mu * Eₕ ≤ E₀ - Eₕ) :
    Eₕ ≤ E₀ / (1 + h * mu) := by
  have hden : 0 < 1 + h * mu := by
    nlinarith [mul_nonneg hh hmu]
  rw [le_div_iff₀ hden]
  nlinarith

/-- Aggregating the `n` component lower bounds used after Liu's epoch
inequality.  The factor `n` cancels exactly. -/
theorem aggregate_component_energy_lower_bounds
    {n : ℕ} (hn : 0 < n) {mu Eₕ : ℝ} {F : Fin n → ℝ}
    (hlower : ∀ j, mu / (2 * (n : ℝ)) * Eₕ ≤ F j) :
    mu / 2 * Eₕ ≤ ∑ j, F j := by
  have hsum := Finset.sum_le_sum (fun j (_hj : j ∈ Finset.univ) => hlower j)
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  calc
    mu / 2 * Eₕ = ∑ _j : Fin n, mu / (2 * (n : ℝ)) * Eₕ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn0]
    _ ≤ ∑ j, F j := hsum

/-- The proof-level zero-variance epoch inequality plus the component lower
bounds imply the scalar epoch budget needed for the relaxed contraction. -/
theorem epoch_budget_of_component_bounds
    {n : ℕ} (hn : 0 < n) {h mu E₀ Eₕ : ℝ} {F : Fin n → ℝ}
    (hh : 0 ≤ h)
    (hepoch : 2 * h * (∑ j, F j) ≤ E₀ - Eₕ)
    (hlower : ∀ j, mu / (2 * (n : ℝ)) * Eₕ ≤ F j) :
    h * mu * Eₕ ≤ E₀ - Eₕ := by
  have hsum := aggregate_component_energy_lower_bounds hn hlower
  have hscaled : 2 * h * (mu / 2 * Eₕ) ≤ 2 * h * (∑ j, F j) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    h * mu * Eₕ = 2 * h * (mu / 2 * Eₕ) := by ring
    _ ≤ 2 * h * (∑ j, F j) := hscaled
    _ ≤ E₀ - Eₕ := hepoch

/-- Scalar form of the displayed squared-norm expansion

`s₁ - sₕ = c * cross + c² * imageNorm`.

In the manuscript, `cross` is
`dₕᵀ (L⁻¹ + L⁻ᵀ) dₕ` and `imageNorm` is `‖L⁻¹dₕ‖²`.
The positive symmetric-part identity supplies `0 ≤ cross`, while a squared
norm supplies `0 ≤ imageNorm`. -/
theorem exact_step_norm_ge_of_expansion
    {c cross imageNorm sₕ s₁ : ℝ}
    (hc : 0 ≤ c) (hcross : 0 ≤ cross) (himageNorm : 0 ≤ imageNorm)
    (hexpansion : s₁ - sₕ = c * cross + c ^ 2 * imageNorm) :
    sₕ ≤ s₁ := by
  have hfirst : 0 ≤ c * cross := mul_nonneg hc hcross
  have hsecond : 0 ≤ c ^ 2 * imageNorm :=
    mul_nonneg (sq_nonneg c) himageNorm
  linarith

/-- The norm/drop algebra used to compare the exact and relaxed sweeps.

`sₕ` and `s₁` stand for the squared relaxed and exact step norms.  The
nontrivial norm comparison `sₕ ≤ s₁` is deliberately explicit; once it is
known, the two exact drop identities give the displayed factor. -/
theorem exact_drop_ge_relaxed_drop_fraction
    {h sₕ s₁ Dₕ D₁ : ℝ}
    (hh : 0 < h) (hh2 : h < 2)
    (hnorm : sₕ ≤ s₁)
    (hrelaxedDrop : Dₕ = (2 - h) / h * sₕ)
    (hexactDrop : D₁ = s₁) :
    h / (2 - h) * Dₕ ≤ D₁ := by
  rw [hrelaxedDrop, hexactDrop]
  have hh0 : h ≠ 0 := ne_of_gt hh
  have h2h0 : 2 - h ≠ 0 := ne_of_gt (sub_pos.mpr hh2)
  calc
    h / (2 - h) * ((2 - h) / h * sₕ) = sₕ := by
      field_simp [hh0, h2h0]
    _ ≤ s₁ := hnorm

/-- The exact drop comparison with the manuscript's norm expansion exposed
as hypotheses, rather than packaged into a bare norm inequality. -/
theorem exact_drop_ge_relaxed_drop_fraction_of_expansion
    {h c cross imageNorm sₕ s₁ Dₕ D₁ : ℝ}
    (hh : 0 < h) (hh2 : h < 2)
    (hc : 0 ≤ c) (hcross : 0 ≤ cross) (himageNorm : 0 ≤ imageNorm)
    (hexpansion : s₁ - sₕ = c * cross + c ^ 2 * imageNorm)
    (hrelaxedDrop : Dₕ = (2 - h) / h * sₕ)
    (hexactDrop : D₁ = s₁) :
    h / (2 - h) * Dₕ ≤ D₁ := by
  apply exact_drop_ge_relaxed_drop_fraction hh hh2
  · exact exact_step_norm_ge_of_expansion hc hcross himageNorm hexpansion
  · exact hrelaxedDrop
  · exact hexactDrop

/-- Transfer a relaxed contraction and a relative energy-drop comparison to
an exact-sweep contraction. -/
theorem exact_contraction_from_relaxed_rr
    {h mu E₀ Eₕ E₁ : ℝ}
    (hh : 0 < h) (hh2 : h < 2) (hmu : 0 < mu)
    (hrelaxed : Eₕ ≤ E₀ / (1 + h * mu))
    (hdrop : h / (2 - h) * (E₀ - Eₕ) ≤ E₀ - E₁) :
    E₁ ≤ (1 - relaxedRrTransferGain h mu) * E₀ := by
  have hden : 0 < 1 + h * mu := by positivity
  have hfactor : 0 ≤ h / (2 - h) := by positivity
  have hrelaxedDecrease :
      h * mu / (1 + h * mu) * E₀ ≤ E₀ - Eₕ := by
    calc
      h * mu / (1 + h * mu) * E₀ = E₀ - E₀ / (1 + h * mu) := by
        field_simp [ne_of_gt hden]
        ring
      _ ≤ E₀ - Eₕ := sub_le_sub_left hrelaxed E₀
  have hscaled := mul_le_mul_of_nonneg_left hrelaxedDecrease hfactor
  calc
    E₁ ≤ E₀ - h / (2 - h) * (E₀ - Eₕ) := by linarith
    _ ≤ E₀ - h / (2 - h) * (h * mu / (1 + h * mu) * E₀) :=
      sub_le_sub_left hscaled E₀
    _ = (1 - relaxedRrTransferGain h mu) * E₀ := by
      unfold relaxedRrTransferGain
      have hh0 : h ≠ 0 := ne_of_gt hh
      have h2h0 : 2 - h ≠ 0 := ne_of_gt (sub_pos.mpr hh2)
      field_simp [hh0, h2h0, ne_of_gt hden]

/-- End-to-end scalar transfer with the cited epoch estimate represented by
the explicit hypothesis `hbudget`. -/
theorem exact_contraction_from_epoch_budget
    {h mu E₀ Eₕ E₁ : ℝ}
    (hh : 0 < h) (hh2 : h < 2) (hmu : 0 < mu)
    (hbudget : h * mu * Eₕ ≤ E₀ - Eₕ)
    (hdrop : h / (2 - h) * (E₀ - Eₕ) ≤ E₀ - E₁) :
    E₁ ≤ (1 - relaxedRrTransferGain h mu) * E₀ := by
  apply exact_contraction_from_relaxed_rr hh hh2 hmu
  · exact relaxed_rr_contraction_from_epoch_budget (le_of_lt hh)
      (le_of_lt hmu) hbudget
  · exact hdrop

/-- At `h = 1/6`, the transferred exact-sweep gain has the manuscript's
constant `μ / (11(6+μ))`. -/
theorem relaxedRrTransferGain_one_sixth {mu : ℝ} (hmu : 0 < mu) :
    relaxedRrTransferGain (1 / 6 : ℝ) mu = mu / (11 * (6 + mu)) := by
  unfold relaxedRrTransferGain
  have h6mu : 6 + mu ≠ 0 := by linarith
  field_simp [h6mu]
  ring

/-- The exact-RPCD contraction obtained from the reshuffling bridge at
`h = 1/6`. -/
theorem exact_contraction_one_sixth_from_epoch_budget
    {mu E₀ Eₕ E₁ : ℝ}
    (hmu : 0 < mu)
    (hbudget : (1 / 6 : ℝ) * mu * Eₕ ≤ E₀ - Eₕ)
    (hdrop : (1 / 6 : ℝ) / (2 - 1 / 6) * (E₀ - Eₕ) ≤ E₀ - E₁) :
    E₁ ≤ (1 - mu / (11 * (6 + mu))) * E₀ := by
  have h := exact_contraction_from_epoch_budget
    (h := (1 / 6 : ℝ)) (mu := mu) (E₀ := E₀) (Eₕ := Eₕ) (E₁ := E₁)
    (by norm_num) (by norm_num) hmu hbudget hdrop
  rwa [relaxedRrTransferGain_one_sixth hmu] at h

/-- Reciprocal gain coefficient used in the geometric complexity estimate. -/
theorem inverse_relaxedRrTransferGain_one_sixth {mu : ℝ} (hmu : 0 < mu) :
    1 / relaxedRrTransferGain (1 / 6 : ℝ) mu = 66 / mu + 11 := by
  rw [relaxedRrTransferGain_one_sixth hmu]
  have hmu0 : mu ≠ 0 := ne_of_gt hmu
  have h6mu : 6 + mu ≠ 0 := by linarith
  field_simp [hmu0, h6mu]
  ring

/-- Rewriting the same complexity coefficient with
`κ = μ⁻¹`. -/
theorem relaxed_rr_complexity_coefficient_eq
    {mu kappa : ℝ} (hkappa : kappa = 1 / mu) :
    66 / mu + 11 = 66 * kappa + 11 := by
  rw [hkappa]
  ring

end

end MergedRpcdAudit
