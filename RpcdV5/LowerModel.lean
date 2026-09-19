import RpcdV5.Lower
import RpcdV5.Moreau

/-! The concrete lower example satisfies the same analytic Euclidean model
used by the general-function upper theorem. -/

namespace RpcdV5

open scoped BigOperators RealInnerProductSpace ContDiff

noncomputable section

def sparseEuclideanFunction (r : ℝ) (x : Space 3) : ℝ :=
  sparseFunction r (WithLp.ofLp x)

def sparseEuclideanGradient (r : ℝ) (x : Space 3) : Space 3 :=
  WithLp.toLp 2 (sparseGradient r (WithLp.ofLp x))

theorem sparseEuclidean_contDiff (r : ℝ) : ContDiff ℝ ∞ (sparseEuclideanFunction r) :=
  (sparseFunction_contDiff r).comp PiLp.contDiff_ofLp

theorem sparseEuclideanGradient_continuous (r : ℝ) : Continuous (sparseEuclideanGradient r) := by
  unfold sparseEuclideanGradient sparseGradient
  fun_prop

theorem sparseEuclidean_hasGradientAt (r : ℝ) (x : Space 3) :
    HasGradientAt (sparseEuclideanFunction r) (sparseEuclideanGradient r x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (sparseFunction_hasFDerivAt r (WithLp.ofLp x)).comp x
    (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 x)
  convert! h using 1
  ext v
  simp [sparseEuclideanGradient, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

theorem sparseEuclidean_model (r : ℝ) (hr : 0 ≤ r) :
    Model (sparseEuclideanFunction r) (sparseEuclideanGradient r) (1 - r) := by
  constructor
  · exact sparseEuclidean_hasGradientAt r
  · intro x y
    simpa [sparseEuclideanFunction, sparseEuclideanGradient, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, Real.inner_apply, mul_comm]
      using sparseFunction_strongConvexity r hr (WithLp.ofLp x) (WithLp.ofLp y)
  · intro x i t
    have he : WithLp.ofLp (coordAdd x i t) =
        Function.update (WithLp.ofLp x) i (x i + t) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [coordAdd]
      · simp [coordAdd, hj]
    unfold sparseEuclideanFunction
    rw [he, sparseFunction_coordinateSmoothness]
    simp [sparseEuclideanGradient]
    ring_nf
    exact le_rfl

theorem sparseEuclidean_step (r : ℝ) (x : Space 3) (i : Fin 3) :
    WithLp.ofLp (step (sparseEuclideanGradient r) i x) =
      sparseCoordinateUpdate r i (WithLp.ofLp x) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [step, coordAdd, sparseEuclideanGradient, sparseCoordinateUpdate, sub_eq_add_neg]
  · simp [step, coordAdd, sparseEuclideanGradient, sparseCoordinateUpdate, hj]

theorem sparseEuclidean_zero (r : ℝ) : sparseEuclideanFunction r 0 = 0 := by
  simp [sparseEuclideanFunction, sparseFunction]

theorem sparseEuclidean_pos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (x : Space 3) (hx : x ≠ 0) : 0 < sparseEuclideanFunction r x := by
  apply sparseFunction_pos r hr hr1
  intro he
  apply hx
  ext i
  exact congr_fun he i

theorem sparseEuclidean_minimum (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (x : Space 3) : sparseEuclideanFunction r 0 ≤ sparseEuclideanFunction r x := by
  rw [sparseEuclidean_zero]
  by_cases hx : x = 0
  · simp [hx, sparseEuclidean_zero]
  · exact (sparseEuclidean_pos r hr hr1 x hx).le

theorem sparseEuclidean_initial_pos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 < sparseEuclideanFunction r (WithLp.toLp 2 (sparseU r)) := by
  apply sparseEuclidean_pos r hr hr1
  intro he
  have h0 := congrArg (fun x : Space 3 => x 0) he
  norm_num [sparseU] at h0

end
end RpcdV5
