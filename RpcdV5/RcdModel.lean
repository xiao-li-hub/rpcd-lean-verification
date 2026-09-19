import RpcdV5.Rcd
import RpcdV5.Moreau

/-! # Connecting the RCD benchmark to the common analytic model -/

namespace RpcdV5

open MergedRpcdAudit

noncomputable section

theorem Model.gradient_zero_at_minimum
    {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n} {mu : ℝ}
    (h : Model f g mu) (hmin : ∀ y, f 0 ≤ f y) : g 0 = 0 := by
  ext i
  have hd := h.descent 0 i
  have hm := hmin (step g i 0)
  have hz : (g 0 i) ^ 2 = 0 := by nlinarith [sq_nonneg (g 0 i)]
  exact sq_eq_zero_iff.mp hz

/-- Positive objective gap and nonzero initialization are equivalent on the
normalized strongly convex class, as used by the supremum definition. -/
theorem Model.positive_iff_ne_zero
    {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n} {mu : ℝ}
    (h : Model f g mu) (hmu : 0 < mu) (hzero : f 0 = 0)
    (hmin : ∀ y, f 0 ≤ f y) (x : Space n) : 0 < f x ↔ x ≠ 0 := by
  constructor
  · intro hx he
    simpa [he, hzero] using hx
  · intro hx
    have hl := h.lower 0 x
    rw [hzero, h.gradient_zero_at_minimum hmin] at hl
    simp only [zero_add, inner_zero_left, sub_zero] at hl
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hp : 0 < mu / 2 * ‖x‖ ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hn)
    linarith

theorem rcdCoordinateStep_eq_step {n : ℕ} (g : Space n → Space n)
    (i : Fin n) (x : Space n) : rcdCoordinateStep g i x = step g i x := by
  ext j
  by_cases hj : j = i <;>
    simp [rcdCoordinateStep, step, coordAdd, hj, sub_eq_add_neg]

/-- The gradient field is certified by `Model.gradient`, in addition to the
first-order strong-convexity and coordinate-smoothness inequalities. -/
theorem Model.rcd_epoch_upper
    {n : ℕ} {f : Space n → ℝ} {g : Space n → Space n} {mu : ℝ}
    (h : Model f g mu) (hn : 0 < n) (hmu : 0 < mu) (hmun : mu ≤ n)
    (hmin : ∀ y, f 0 ≤ f y) (K : ℕ) (x : Space n) :
    finiteMarkovAverage (step g) (n * K) (fun y => f y - f 0) x ≤
      Real.exp (-mu * K) * (f x - f 0) := by
  have hs : ∀ x i t, f (x + t • EuclideanSpace.single i 1) ≤
      f x + t * g x i + t ^ 2 / 2 := by
    intro x i t
    have heq : t • EuclideanSpace.single i 1 = EuclideanSpace.single i t := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    simpa [coordAdd, heq, div_eq_mul_inv, mul_comm] using h.upper x i t
  have hstep : rcdCoordinateStep g = step g := by
    funext i x
    exact rcdCoordinateStep_eq_step g i x
  simpa only [hstep] using
    rcd_general_epoch_upper hn f g hmu hmun h.lower hs hmin K x

end

end RpcdV5
