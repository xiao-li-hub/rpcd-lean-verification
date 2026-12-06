import Rpcd.Normalization
import Rpcd.Endpoint

/-! The maximal normalized strong-convexity modulus and its comparison
with the original Euclidean lower model. -/

open scoped BigOperators RealInnerProductSpace
namespace Rpcd
noncomputable section

/-- All Euclidean first-order strong-convexity lower bounds. -/
def euclideanParameters {n} (f : Space n → ℝ) (g : Space n → Space n) : Set ℝ :=
  {p | ∀ x y, f x + ⟪g x, y - x⟫ + p / 2 * ‖y - x‖ ^ 2 ≤ f y}

/-- The largest Euclidean parameter when the hypotheses of
`maximalParameter_isGreatest` hold. -/
def maximalParameter {n} (f : Space n → ℝ) (g : Space n → Space n) : ℝ :=
  sSup (euclideanParameters f g)

theorem maximalParameter_isGreatest {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p : ℝ} (h : Model f g p) (i : Fin n) :
    IsGreatest (euclideanParameters f g) (maximalParameter f g) := by
  have hc : IsClosed (euclideanParameters f g) := by
    have he : euclideanParameters f g =
        ⋂ x : Space n, ⋂ y : Space n,
          {s : ℝ | f x + ⟪g x, y - x⟫ + s / 2 * ‖y - x‖ ^ 2 ≤ f y} := by
      ext s
      simp [euclideanParameters]
    rw [he]
    exact isClosed_iInter (fun x ↦ isClosed_iInter
      (fun y ↦ isClosed_le (by fun_prop) continuous_const))
  refine hc.isGreatest_csSup ⟨p, h.lower⟩ ⟨1, ?_⟩
  intro q hq
  exact (show Model f g q from ⟨h.gradient, hq, h.upper⟩).parameter_le_one i

theorem le_maximalParameter_iff {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p : ℝ} (h : Model f g p) (i : Fin n) (q : ℝ) :
    q ≤ maximalParameter f g ↔ q ∈ euclideanParameters f g := by
  have hmax := maximalParameter_isGreatest h i
  constructor
  · intro hq x y
    exact le_trans (by gcongr) (hmax.1 x y)
  · exact fun hq ↦ hmax.2 hq

theorem model_at_maximalParameter {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p : ℝ} (h : Model f g p) (i : Fin n) : Model f g (maximalParameter f g) :=
  ⟨h.gradient, (maximalParameter_isGreatest h i).1, h.upper⟩

/-- Euclidean strong convexity of the original function gives a weighted
parameter for each positive common upper bound on the coordinate constants. -/
theorem weightedModel_of_euclidean {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p M : ℝ} {L : Fin n → ℝ}
    (hg : ∀ x, HasGradientAt f (g x) x) (hp : 0 < p) (hM : 0 < M)
    (hL : ∀ i, L i ≤ M) (hl : p ∈ euclideanParameters f g)
    (hu : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + L i / 2 * t ^ 2) :
    WeightedModel f g (p / M) L := by
  refine ⟨hg, ?_, hu⟩
  intro x y
  have hw : (∑ i, L i * (y i - x i) ^ 2) ≤ M * ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hL i) (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ p / M / 2 by positivity)
  have he : p / M / 2 * (M * ‖y - x‖ ^ 2) = p / 2 * ‖y - x‖ ^ 2 := by
    field_simp
  rw [he] at hh
  linarith [hl x y]

/-- Positive diagonal normalization identifies the weighted strong-convexity
modulus of the original function with the maximal Euclidean modulus after
the coordinate change. -/
theorem normalized_maximalParameter_weighted {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p : ℝ} {L : Fin n → ℝ} (h : WeightedModel f g p L)
    (hL : ∀ i, 0 < L i) (i : Fin n) (xstar : Space n) :
    IsGreatest
      {q : ℝ | ∀ x y, f x + ⟪g x, y - x⟫ +
        q / 2 * (∑ j, L j * (y j - x j) ^ 2) ≤ f y}
      (maximalParameter (normalizedFunction f L xstar) (normalizedGradient g L xstar)) := by
  have hm := maximalParameter_isGreatest (h.normalized hL xstar) i
  exact ⟨(strong_parameter_iff f g L hL xstar _).1 hm.1,
    fun q hq ↦ hm.2 ((strong_parameter_iff f g L hL xstar q).2 hq)⟩

/-- For the original Euclidean modulus p and M = max L_i, the normalized
modulus is positive, at most one, and its reciprocal is at most M/p. -/
theorem normalized_condition_comparison {n} {f : Space n → ℝ} {g : Space n → Space n}
    {p : ℝ} {L : Fin n → ℝ} (i : Fin n) (xstar : Space n)
    (hg : ∀ x, HasGradientAt f (g x) x) (hp : 0 < p) (hL : ∀ j, 0 < L j)
    (hl : p ∈ euclideanParameters f g)
    (hu : ∀ x j t, f (coordAdd x j t) ≤ f x + t * g x j + L j / 2 * t ^ 2) :
    let M := Finset.univ.sup' ⟨i, Finset.mem_univ _⟩ L
    let q := maximalParameter (normalizedFunction f L xstar) (normalizedGradient g L xstar)
    p / M ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 1 / q ≤ M / p := by
  let M := Finset.univ.sup' ⟨i, Finset.mem_univ _⟩ L
  have hb (j : Fin n) : L j ≤ M := Finset.le_sup' L (Finset.mem_univ j)
  have hM : 0 < M := (hL i).trans_le (hb i)
  have hw := weightedModel_of_euclidean hg hp hM hb hl hu
  have hn := hw.normalized hL xstar
  let q := maximalParameter (normalizedFunction f L xstar) (normalizedGradient g L xstar)
  have hlow : p / M ≤ q := (maximalParameter_isGreatest hn i).2 hn.lower
  have hq : 0 < q := (div_pos hp hM).trans_le hlow
  refine ⟨hlow, hq, (model_at_maximalParameter hn i).parameter_le_one i, ?_⟩
  apply (div_le_div_iff₀ hq hp).2
  simpa [mul_comm] using (div_le_iff₀ hM).1 hlow

end
end Rpcd
