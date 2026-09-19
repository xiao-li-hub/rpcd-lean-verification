import Mathlib
import RpcdV5.Lower
import RpcdV5.Rcd
import RpcdV5.Upper

/-!
# Exact stopping thresholds and uniform scalar complexity estimates

The geometric-to-ceiling conversion is proved over integer horizons, including
zero. The `accuracyIndex` definition is the least horizon whose actual ratio
is below the prescribed tolerance. The general comparison lemma is a bridge
from established upper/lower ratio bounds, not an assumed convergence theorem.
-/

namespace RpcdV5

noncomputable section

theorem geometric_accuracy_iff {q eps : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (heps : 0 < eps) (K : ℕ) :
    q ^ K ≤ eps ↔ Real.log (1 / eps) / (-Real.log q) ≤ K := by
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  rw [← Real.log_le_log_iff (pow_pos hq K) heps, Real.log_pow,
    div_le_iff₀ hlog, one_div, Real.log_inv]
  constructor <;> intro h <;> nlinarith

theorem geometric_accuracy_ceil_iff {q eps : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (heps : 0 < eps) (K : ℕ) :
    q ^ K ≤ eps ↔ ⌈Real.log (1 / eps) / (-Real.log q)⌉₊ ≤ K := by
  rw [Nat.ceil_le]
  exact geometric_accuracy_iff hq hq1 heps K

noncomputable def accuracyIndex (R : ℕ → ℝ) (eps : ℝ)
    (h : ∃ K, R K ≤ eps) : ℕ := Nat.find h

theorem accuracyIndex_spec (R : ℕ → ℝ) (eps : ℝ)
    (h : ∃ K, R K ≤ eps) : R (accuracyIndex R eps h) ≤ eps := Nat.find_spec h

theorem accuracyIndex_le (R : ℕ → ℝ) (eps : ℝ)
    (h : ∃ K, R K ≤ eps) {K : ℕ} (hK : R K ≤ eps) :
    accuracyIndex R eps h ≤ K := Nat.find_min' h hK

/-- Exact ceiling sandwich for an arbitrary already-established pair of
geometric bounds on a worst-case error curve. -/
theorem accuracyIndex_geometric_sandwich (R : ℕ → ℝ)
    {a b eps : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (heps : 0 < eps) (hlo : ∀ K, a ^ K ≤ R K) (hup : ∀ K, R K ≤ b ^ K) :
    ∃ h : ∃ K, R K ≤ eps,
      ⌈Real.log (1 / eps) / (-Real.log a)⌉₊ ≤ accuracyIndex R eps h ∧
      accuracyIndex R eps h ≤ ⌈Real.log (1 / eps) / (-Real.log b)⌉₊ := by
  let N := ⌈Real.log (1 / eps) / (-Real.log b)⌉₊
  have hN : R N ≤ eps := (hup N).trans
    ((geometric_accuracy_ceil_iff hb hb1 heps N).2 le_rfl)
  let h : ∃ K, R K ≤ eps := ⟨N, hN⟩
  refine ⟨h, ?_, accuracyIndex_le R eps h hN⟩
  apply (geometric_accuracy_ceil_iff ha ha1 heps _).1
  exact (hlo _).trans (accuracyIndex_spec R eps h)

theorem accuracyIndex_pos (R : ℕ → ℝ) {eps : ℝ}
    (heps1 : eps < 1) (hzero : R 0 = 1) (h : ∃ K, R K ≤ eps) :
    1 ≤ accuracyIndex R eps h := by
  have hs := accuracyIndex_spec R eps h
  by_contra hc
  have hz : accuracyIndex R eps h = 0 := by omega
  rw [hz, hzero] at hs
  exact (not_le_of_gt heps1) hs

/-- The beta logarithm is uniformly comparable with mu on any range
`0 < mu <= mu0 < 1`, exactly as required by the manuscript. -/
theorem sparseBeta_neg_log_le {mu mu0 : ℝ}
    (hmu : 0 < mu) (hbound : mu ≤ mu0) (hmu0 : mu0 < 1) :
    -Real.log (sparseBeta (1 - mu)) ≤ 3 * mu / (1 - mu0) := by
  have hr : 0 < 1 - mu := by linarith
  have hr0 : 0 < 1 - mu0 := by linarith
  have hb := sparseBeta_ge_cube (1 - mu)
  have hl := Real.log_le_log (pow_pos hr 3) hb
  rw [Real.log_pow] at hl
  norm_num at hl
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hi
  have hid : (1 - mu)⁻¹ - 1 = mu / (1 - mu) := by
    field_simp
    <;> ring
  rw [hid] at hi
  have hden : mu / (1 - mu) ≤ mu / (1 - mu0) :=
    div_le_div_of_nonneg_left hmu.le hr0 (by linarith)
  have hfinal : 3 * (mu / (1 - mu0)) = 3 * mu / (1 - mu0) := by ring
  rw [← hfinal]
  linarith

/-- The printed RCD ceiling lower bound follows from its explicit witness. -/
theorem rcd_lower_accuracy_ceil
    {mu eps : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps)
    (K : ℕ) (haccuracy : rcdAlpha mu ^ (3 * K) ≤ eps) :
    ⌈Real.log (1 / eps) / (3 * mu)⌉₊ ≤ K := by
  exact Nat.ceil_le.mpr (rcd_lower_accuracy_necessary hmu hmu1 heps K haccuracy)

/-- The printed RCD ceiling upper bound is a sufficient accuracy horizon. -/
theorem rcd_upper_accuracy_ceil
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps) :
    Real.exp (-mu * (⌈Real.log (1 / eps) / mu⌉₊ : ℝ)) ≤ eps := by
  exact rcd_upper_accuracy_sufficient hmu heps (Nat.le_ceil _)

theorem rpcdFactor_neg_log_lower {mu : ℝ} :
    min mu (1 / 2) ≤ -Real.log (rpcdFactor mu) := by
  have hl := Real.log_le_sub_one_of_pos (rpcdFactor_pos (μ := mu))
  dsimp [rpcdFactor] at hl ⊢
  linarith

/-- The exact logarithmic RPCD threshold is bounded by the coefficient
`max {mu^-1,2}` displayed in the manuscript. -/
theorem rpcd_log_threshold_le_max {mu eps : ℝ} (hmu : 0 < mu)
    (heps : 0 < eps) (heps1 : eps < 1) :
    Real.log (1 / eps) / (-Real.log (rpcdFactor mu)) ≤
      max (1 / mu) 2 * Real.log (1 / eps) := by
  have hL : 0 ≤ Real.log (1 / eps) :=
    (Real.log_pos ((one_lt_div heps).2 heps1)).le
  have hm : 0 < min mu (1 / 2 : ℝ) := lt_min hmu (by norm_num)
  have hd := div_le_div_of_nonneg_left hL hm (rpcdFactor_neg_log_lower (mu := mu))
  apply hd.trans_eq
  by_cases hh : mu ≤ 1 / 2
  · have hi : (2 : ℝ) ≤ 1 / mu := (le_div_iff₀ hmu).2 (by linarith)
    rw [min_eq_left hh, max_eq_left hi]
    ring
  · have hh' : (1 / 2 : ℝ) ≤ mu := le_of_lt (lt_of_not_ge hh)
    have hi : 1 / mu ≤ (2 : ℝ) := (div_le_iff₀ hmu).2 (by linarith)
    rw [min_eq_right hh', max_eq_right hi]
    ring

theorem rpcd_log_threshold_le_twice {mu eps : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (heps : 0 < eps) (heps1 : eps < 1) :
    Real.log (1 / eps) / (-Real.log (rpcdFactor mu)) ≤
      2 * (Real.log (1 / eps) / mu) := by
  have hm : max (1 / mu) 2 ≤ 2 / mu := by
    apply max_le
    · exact (div_le_div_iff_of_pos_right hmu).2 (by norm_num)
    · apply (le_div_iff₀ hmu).2
      linarith
  have hL : 0 ≤ Real.log (1 / eps) :=
    (Real.log_pos ((one_lt_div heps).2 heps1)).le
  have h := (rpcd_log_threshold_le_max hmu heps heps1).trans
    (mul_le_mul_of_nonneg_right hm hL)
  calc
    _ ≤ (2 / mu) * Real.log (1 / eps) := h
    _ = _ := by ring

theorem sparseBeta_log_threshold_lower {mu mu0 eps : ℝ}
    (hmu : 0 < mu) (hbound : mu ≤ mu0) (hmu0 : mu0 < 1)
    (heps : 0 < eps) (heps1 : eps < 1) :
    (1 - mu0) / 3 * (Real.log (1 / eps) / mu) ≤
      Real.log (1 / eps) / (-Real.log (sparseBeta (1 - mu))) := by
  have hr : 0 < 1 - mu := by linarith
  have hb0 := sparseBeta_pos (1 - mu) hr
  have hb1 := sparseBeta_lt_one (1 - mu) hr.le (by linarith)
  have hl : 0 < -Real.log (sparseBeta (1 - mu)) :=
    neg_pos.mpr (Real.log_neg hb0 hb1)
  have hL : 0 ≤ Real.log (1 / eps) :=
    (Real.log_pos ((one_lt_div heps).2 heps1)).le
  have h := div_le_div_of_nonneg_left hL hl
    (sparseBeta_neg_log_le hmu hbound hmu0)
  calc
    _ = Real.log (1 / eps) / (3 * mu / (1 - mu0)) := by
      field_simp
      <;> ring
    _ ≤ _ := h

end

end RpcdV5
