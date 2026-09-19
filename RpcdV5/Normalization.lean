import RpcdV5.Moreau

/-! Exact positive-diagonal normalization, including the gradient and update map. -/

open scoped BigOperators RealInnerProductSpace

namespace RpcdV5

noncomputable section

def diagLinear {n} (a : Fin n → ℝ) : Space n →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun i => a i * x i)
  map_add' x y := by ext i; simp; ring
  map_smul' t x := by ext i; simp; ring

def diagMap {n} (a : Fin n → ℝ) : Space n →L[ℝ] Space n :=
  (diagLinear a).toContinuousLinearMap

@[simp] theorem diagMap_apply {n} (a : Fin n → ℝ) (x : Space n) (i : Fin n) :
    diagMap a x i = a i * x i := rfl

theorem diagMap_inner {n} (a : Fin n → ℝ) (x y : Space n) :
    ⟪diagMap a x, y⟫ = ⟪x, diagMap a y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

def inverseScale {n} (L : Fin n → ℝ) (i : Fin n) : ℝ := (Real.sqrt (L i))⁻¹

def toOriginal {n} (L : Fin n → ℝ) (xstar z : Space n) : Space n :=
  xstar + diagMap (inverseScale L) z

def normalize {n} (L : Fin n → ℝ) (xstar x : Space n) : Space n :=
  diagMap (fun i => Real.sqrt (L i)) (x - xstar)

def normalizedFunction {n} (f : Space n → ℝ) (L : Fin n → ℝ)
    (xstar : Space n) (z : Space n) : ℝ := f (toOriginal L xstar z) - f xstar

def normalizedGradient {n} (g : Space n → Space n) (L : Fin n → ℝ)
    (xstar : Space n) (z : Space n) : Space n :=
  diagMap (inverseScale L) (g (toOriginal L xstar z))

structure WeightedModel {n} (f : Space n → ℝ) (g : Space n → Space n)
    (μ : ℝ) (L : Fin n → ℝ) : Prop where
  gradient : ∀ x, HasGradientAt f (g x) x
  lower : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * (∑ i, L i * (y i - x i)^2) ≤ f y
  upper : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + L i / 2 * t^2

theorem inverseScale_identity {n} (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) (i : Fin n) :
    L i * (inverseScale L i)^2 = 1 := by
  have hs : Real.sqrt (L i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hL i))
  unfold inverseScale
  rw [inv_pow, Real.sq_sqrt (le_of_lt (hL i))]
  exact mul_inv_cancel₀ (ne_of_gt (hL i))

theorem normalized_gradient {n} {f : Space n → ℝ} {g : Space n → Space n}
    (hg : ∀ x, HasGradientAt f (g x) x) (L : Fin n → ℝ) (xstar z : Space n) :
    HasGradientAt (normalizedFunction f L xstar) (normalizedGradient g L xstar z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((diagMap (inverseScale L)).hasFDerivAt (x := z)).const_add xstar
  have hc := (hg (toOriginal L xstar z)).hasFDerivAt.comp z hd
  have hh := hc.sub_const (f xstar)
  convert! hh using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  exact diagMap_inner (inverseScale L) (g (toOriginal L xstar z)) v

theorem toOriginal_sub {n} (L : Fin n → ℝ) (xstar z w : Space n) :
    toOriginal L xstar w - toOriginal L xstar z = diagMap (inverseScale L) (w - z) := by
  unfold toOriginal
  rw [map_sub]
  abel

theorem weighted_difference_identity {n} (L : Fin n → ℝ) (hL : ∀ i, 0 < L i)
    (xstar z w : Space n) :
    (∑ i, L i * (toOriginal L xstar w i - toOriginal L xstar z i)^2) = ‖w - z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  have hi := inverseScale_identity L hL i
  simp only [toOriginal, PiLp.add_apply, diagMap_apply, PiLp.sub_apply]
  nlinarith [congrArg (fun r : ℝ => r * (w i - z i)^2) hi]

theorem toOriginal_coordAdd {n} (L : Fin n → ℝ) (xstar z : Space n) (i : Fin n) (t : ℝ) :
    toOriginal L xstar (coordAdd z i t) = coordAdd (toOriginal L xstar z) i (inverseScale L i * t) := by
  ext j
  by_cases hji : j = i
  · subst j; simp [toOriginal, coordAdd]; ring
  · simp [toOriginal, coordAdd, hji]

theorem WeightedModel.normalized {n} {f : Space n → ℝ} {g : Space n → Space n}
    {μ : ℝ} {L : Fin n → ℝ} (h : WeightedModel f g μ L) (hL : ∀ i, 0 < L i)
    (xstar : Space n) : Model (normalizedFunction f L xstar) (normalizedGradient g L xstar) μ := by
  refine ⟨normalized_gradient h.gradient L xstar, ?_, ?_⟩
  · intro z w
    have hl := h.lower (toOriginal L xstar z) (toOriginal L xstar w)
    rw [toOriginal_sub, weighted_difference_identity L hL xstar z w] at hl
    rw [← diagMap_inner] at hl
    unfold normalizedFunction normalizedGradient
    linarith
  · intro z i t
    have hu := h.upper (toOriginal L xstar z) i (inverseScale L i * t)
    have hi := inverseScale_identity L hL i
    unfold normalizedFunction normalizedGradient
    rw [toOriginal_coordAdd]
    simp only [diagMap_apply]
    nlinarith [congrArg (fun r : ℝ => r*t^2) hi]

@[simp] theorem toOriginal_normalize {n} (L : Fin n → ℝ) (hL : ∀ i, 0 < L i)
    (xstar x : Space n) : toOriginal L xstar (normalize L xstar x) = x := by
  ext i
  have hs : Real.sqrt (L i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hL i))
  simp [toOriginal, normalize, inverseScale, hs]

@[simp] theorem normalize_toOriginal {n} (L : Fin n → ℝ) (hL : ∀ i, 0 < L i)
    (xstar z : Space n) : normalize L xstar (toOriginal L xstar z) = z := by
  ext i
  have hs : Real.sqrt (L i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hL i))
  simp [toOriginal, normalize, inverseScale, hs]

theorem normalized_function_gap {n} (f : Space n → ℝ) (L : Fin n → ℝ)
    (hL : ∀ i, 0 < L i) (xstar x : Space n) :
    normalizedFunction f L xstar (normalize L xstar x) = f x - f xstar := by
  simp [normalizedFunction, toOriginal_normalize L hL]

@[simp] theorem normalized_function_zero {n} (f : Space n → ℝ) (L : Fin n → ℝ)
    (xstar : Space n) : normalizedFunction f L xstar 0 = 0 := by
  simp [normalizedFunction, toOriginal]

theorem normalized_minimum {n} {f : Space n → ℝ} (L : Fin n → ℝ)
    (xstar : Space n) (hmin : ∀ x, f xstar ≤ f x) (z : Space n) :
    0 ≤ normalizedFunction f L xstar z :=
  sub_nonneg.mpr (hmin (toOriginal L xstar z))

theorem normalized_gradient_pairing {n} (g : Space n → Space n) (L : Fin n → ℝ)
    (hL : ∀ i, 0 < L i) (xstar x y : Space n) :
    ⟪normalizedGradient g L xstar (normalize L xstar x),
        normalize L xstar y - normalize L xstar x⟫ = ⟪g x, y - x⟫ := by
  have hv : diagMap (inverseScale L) (normalize L xstar y - normalize L xstar x) = y - x := by
    simpa only [toOriginal_normalize L hL] using
      (toOriginal_sub L xstar (normalize L xstar x) (normalize L xstar y)).symm
  simp only [normalizedGradient, toOriginal_normalize L hL, diagMap_inner, hv]

/-- Every admissible strong-convexity parameter is preserved, hence also its largest value. -/
theorem strong_parameter_iff {n} (f : Space n → ℝ) (g : Space n → Space n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) (xstar : Space n) (μ : ℝ) :
    (∀ z w, normalizedFunction f L xstar z +
      ⟪normalizedGradient g L xstar z, w-z⟫ + μ/2 * ‖w-z‖^2 ≤ normalizedFunction f L xstar w) ↔
    (∀ x y, f x + ⟪g x, y-x⟫ + μ/2 * (∑ i, L i * (y i-x i)^2) ≤ f y) := by
  constructor
  · intro hn x y
    have hh := hn (normalize L xstar x) (normalize L xstar y)
    have hw := weighted_difference_identity L hL xstar (normalize L xstar x) (normalize L xstar y)
    simp only [toOriginal_normalize L hL] at hw
    rw [normalized_function_gap f L hL, normalized_function_gap f L hL,
      normalized_gradient_pairing g L hL, ← hw] at hh
    linarith
  · intro ho z w
    have hh := ho (toOriginal L xstar z) (toOriginal L xstar w)
    rw [toOriginal_sub, weighted_difference_identity L hL xstar z w, ← diagMap_inner] at hh
    unfold normalizedFunction normalizedGradient
    linarith

def weightedStep {n} (g : Space n → Space n) (L : Fin n → ℝ)
    (i : Fin n) (x : Space n) : Space n := coordAdd x i (-(g x i) / L i)

theorem update_conjugacy_original {n} (g : Space n → Space n) (L : Fin n → ℝ)
    (hL : ∀ i, 0 < L i) (xstar z : Space n) (i : Fin n) :
    toOriginal L xstar (step (normalizedGradient g L xstar) i z) =
      weightedStep g L i (toOriginal L xstar z) := by
  unfold step normalizedGradient weightedStep
  rw [toOriginal_coordAdd]
  congr 1
  simp only [diagMap_apply]
  apply (eq_div_iff (ne_of_gt (hL i))).mpr
  have hi := inverseScale_identity L hL i
  nlinarith [congrArg (fun r : ℝ => r * g (toOriginal L xstar z) i) hi]

theorem update_conjugacy {n} (g : Space n → Space n) (L : Fin n → ℝ)
    (hL : ∀ i, 0 < L i) (xstar x : Space n) (i : Fin n) :
    normalize L xstar (weightedStep g L i x) =
      step (normalizedGradient g L xstar) i (normalize L xstar x) := by
  have h := congrArg (normalize L xstar) (update_conjugacy_original g L hL xstar
    (normalize L xstar x) i)
  simpa only [normalize_toOriginal L hL, toOriginal_normalize L hL] using h.symm

end
end RpcdV5
