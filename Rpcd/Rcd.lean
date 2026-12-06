import Mathlib
import MergedRpcdAudit.RcdFull
import MergedRpcdAudit.RateConstants

/-!
# The RCD benchmark for general strongly convex functions

The analytic hypotheses below are precisely the normalized first-order
strong-convexity and coordinate-smoothness inequalities. `g` is the gradient
appearing in both inequalities; no contraction or gradient-dominance estimate
is assumed. Expectations enumerate the complete tree of independent uniform
coordinate choices using `finiteMarkovAverage`.
-/

namespace Rpcd

open BigOperators MergedRpcdAudit

noncomputable section

abbrev RcdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def rcdCoordinateStep {n : ℕ} (g : RcdSpace n → RcdSpace n)
    (i : Fin n) (x : RcdSpace n) : RcdSpace n :=
  x - g x i • EuclideanSpace.single i 1

/-- Gradient domination, proved directly from the strong-convexity model
at the minimizer; this also verifies the square-completion step in the RCD argument. -/
theorem gradient_gap_from_first_order
    {n : ℕ} (f : RcdSpace n → ℝ) (g : RcdSpace n → RcdSpace n)
    {mu : ℝ} (hmu : 0 < mu)
    (hsc : ∀ x y, f x + inner ℝ (g x) (y - x) +
      mu / 2 * ‖y - x‖ ^ 2 ≤ f y) (x : RcdSpace n) :
    2 * mu * (f x - f 0) ≤ ‖g x‖ ^ 2 := by
  have hs := hsc x 0
  simp only [zero_sub, inner_neg_right, norm_neg] at hs
  have hc := real_inner_le_norm (g x) x
  have ha := mul_le_mul_of_nonneg_left hs hmu.le
  have hb := mul_le_mul_of_nonneg_left hc hmu.le
  nlinarith [sq_nonneg (‖g x‖ - mu * ‖x‖)]

/-- The actual large coordinate-gradient step satisfies the descent bound. -/
theorem rcd_coordinate_descent
    {n : ℕ} (f : RcdSpace n → ℝ) (g : RcdSpace n → RcdSpace n)
    (hsmooth : ∀ x i t, f (x + t • EuclideanSpace.single i 1) ≤
      f x + t * g x i + t ^ 2 / 2) (i : Fin n) (x : RcdSpace n) :
    f (rcdCoordinateStep g i x) ≤ f x - (g x i) ^ 2 / 2 := by
  have h := hsmooth x i (-g x i)
  have heq : x + (-g x i) • EuclideanSpace.single i 1 =
      rcdCoordinateStep g i x := by
    simp [rcdCoordinateStep, sub_eq_add_neg, neg_smul]
  rw [heq] at h
  nlinarith

/-- The classical RCD one-step inequality on the full normalized class. -/
theorem rcd_general_one_step
    {n : ℕ} (hn : 0 < n)
    (f : RcdSpace n → ℝ) (g : RcdSpace n → RcdSpace n)
    {mu : ℝ} (hmu : 0 < mu)
    (hsc : ∀ x y, f x + inner ℝ (g x) (y - x) +
      mu / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsmooth : ∀ x i t, f (x + t • EuclideanSpace.single i 1) ≤
      f x + t * g x i + t ^ 2 / 2) (x : RcdSpace n) :
    finiteUniformAverage (fun i => f (rcdCoordinateStep g i x) - f 0) ≤
      (1 - mu / n) * (f x - f 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i : Fin n, (f (rcdCoordinateStep g i x) - f 0)) ≤
      n * (f x - f 0) - ‖g x‖ ^ 2 / 2 := by
    calc
      _ ≤ ∑ i : Fin n, ((f x - f 0) - (g x i) ^ 2 / 2) := by
        exact Finset.sum_le_sum fun i _ => by
          linarith [rcd_coordinate_descent f g hsmooth i x]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        simp [EuclideanSpace.real_norm_sq_eq]
        ring
  have hg := gradient_gap_from_first_order f g hmu hsc x
  unfold finiteUniformAverage
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hnR).2
  have hid : (1 - mu / n) * (f x - f 0) * n =
      n * (f x - f 0) - mu * (f x - f 0) := by
    field_simp
  rw [hid]
  linarith

/-- Independent uniform sampling yields the actual finite-horizon bound,
with no assumption of a one-step contraction. -/
theorem rcd_general_geometric
    {n : ℕ} (hn : 0 < n)
    (f : RcdSpace n → ℝ) (g : RcdSpace n → RcdSpace n)
    {mu : ℝ} (hmu : 0 < mu) (hmun : mu ≤ n)
    (hsc : ∀ x y, f x + inner ℝ (g x) (y - x) +
      mu / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsmooth : ∀ x i t, f (x + t • EuclideanSpace.single i 1) ≤
      f x + t * g x i + t ^ 2 / 2) (t : ℕ) (x : RcdSpace n) :
    finiteMarkovAverage (rcdCoordinateStep g) t (fun y => f y - f 0) x ≤
      (1 - mu / n) ^ t * (f x - f 0) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact finiteMarkovAverage_geometric (rcdCoordinateStep g)
    (fun y => f y - f 0) (1 - mu / n)
    (sub_nonneg.mpr ((div_le_one hnR).2 hmun))
    (rcd_general_one_step hn f g hmu hsc hsmooth) t x

/-- The dimension-free RCD upper benchmark after `n*K` updates. -/
theorem rcd_general_epoch_upper
    {n : ℕ} (hn : 0 < n)
    (f : RcdSpace n → ℝ) (g : RcdSpace n → RcdSpace n)
    {mu : ℝ} (hmu : 0 < mu) (hmun : mu ≤ n)
    (hsc : ∀ x y, f x + inner ℝ (g x) (y - x) +
      mu / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsmooth : ∀ x i t, f (x + t • EuclideanSpace.single i 1) ≤
      f x + t * g x i + t ^ 2 / 2)
    (hmin : ∀ y, f 0 ≤ f y) (K : ℕ) (x : RcdSpace n) :
    finiteMarkovAverage (rcdCoordinateStep g) (n * K)
      (fun y => f y - f 0) x ≤ Real.exp (-mu * K) * (f x - f 0) := by
  exact (rcd_general_geometric hn f g hmu hmun hsc hsmooth (n * K) x).trans
    (mul_le_mul_of_nonneg_right (rcd_exponential_upper_scalar hn hmun)
      (sub_nonneg.mpr (hmin x)))

def rcdAlpha (mu : ℝ) : ℝ := 1 - mu * (2 - mu) / 3

theorem rcdAlpha_eq (mu : ℝ) :
    rcdAlpha mu = (2 + (1 - mu) ^ 2) / 3 := by
  unfold rcdAlpha
  ring

theorem rcdAlpha_bounds {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    2 / 3 ≤ rcdAlpha mu ∧ rcdAlpha mu < 1 := by
  rw [rcdAlpha_eq]
  constructor
  · nlinarith [sq_nonneg (1 - mu)]
  · nlinarith [mul_pos hmu (show 0 < 2 - mu by linarith)]

/-- Uniform logarithmic estimate for the explicit three-dimensional witness. -/
theorem rcdAlpha_neg_log_le {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    -Real.log (rcdAlpha mu) ≤ mu := by
  have hb := rcdAlpha_bounds hmu hmu1
  have ha : 0 < rcdAlpha mu := by linarith [hb.1]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hl
  apply hl.trans
  rw [sub_le_iff_le_add]
  rw [inv_eq_one_div]
  apply (div_le_iff₀ ha).2
  rw [rcdAlpha]
  have hp : 0 ≤ mu * (1 - mu + mu ^ 2) :=
    mul_nonneg hmu.le (by nlinarith [sq_nonneg mu])
  nlinarith

/-- Any horizon making the explicit lower witness small must satisfy the
paper's lower complexity inequality, before integer ceiling. -/
theorem rcd_lower_accuracy_necessary
    {mu eps : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (_heps : 0 < eps) (K : ℕ)
    (haccuracy : rcdAlpha mu ^ (3 * K) ≤ eps) :
    Real.log (1 / eps) / (3 * mu) ≤ K := by
  have ha : 0 < rcdAlpha mu := by
    have hb := (rcdAlpha_bounds hmu hmu1).1
    linarith
  have hp : 0 < rcdAlpha mu ^ (3 * K) := pow_pos ha _
  have hl := Real.log_le_log hp haccuracy
  rw [Real.log_pow] at hl
  have hc := mul_le_mul_of_nonneg_left (rcdAlpha_neg_log_le hmu hmu1)
    (show (0 : ℝ) ≤ 3 * K by positivity)
  rw [div_le_iff₀ (show (0 : ℝ) < 3 * mu by positivity)]
  rw [one_div, Real.log_inv]
  push_cast at hl
  nlinarith

/-- The matching upper accuracy threshold, before integer ceiling. -/
theorem rcd_upper_accuracy_sufficient
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps)
    {K : ℕ} (hK : Real.log (1 / eps) / mu ≤ K) :
    Real.exp (-mu * K) ≤ eps := by
  have hk := (div_le_iff₀ hmu).1 hK
  rw [one_div, Real.log_inv] at hk
  rw [← Real.exp_log heps]
  apply Real.exp_le_exp.mpr
  nlinarith

end

end Rpcd
