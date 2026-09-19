import RpcdV5.Upper
import RpcdV5.Permutation

/-! At the normalized endpoint μ = 1 every order of one full sweep is exact. -/

open scoped BigOperators RealInnerProductSpace

namespace RpcdV5
noncomputable section

theorem Model.parameter_le_one {n} {f : Space n → ℝ} {g : Space n → Space n} {μ : ℝ}
    (h : Model f g μ) (i : Fin n) : μ ≤ 1 := by
  have hl := h.lower 0 (EuclideanSpace.single i 1)
  have hu := h.upper 0 i 1
  simp [coordAdd, EuclideanSpace.inner_single_right] at hl hu
  linarith

theorem endpoint_coordinate_value {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (x : Space n) (i : Fin n) :
    f (step g i x) = f x - (g x i)^2 / 2 := by
  have hu := h.upper x i (-(g x i))
  have hl := h.lower x (step g i x)
  have hv : step g i x - x = EuclideanSpace.single i (-(g x i)) := by
    simp [step, coordAdd]
  rw [hv] at hl
  simp only [EuclideanSpace.inner_single_right, conj_trivial, PiLp.norm_single,
    Real.norm_eq_abs, sq_abs] at hl
  change f (step g i x) ≤ _ at hu
  nlinarith

theorem endpoint_lower_equality_gradient {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (x y : Space n)
    (he : f y = f x + ⟪g x, y-x⟫ + ‖y-x‖^2 / 2) :
    g y = g x + (y-x) := by
  have hall (i : Fin n) (t : ℝ) : t * (g x i + y i - x i) ≤ t * g y i := by
    have hl := h.lower x (coordAdd y i t)
    have hu := h.upper y i t
    rw [coordAdd_sub, norm_coordAdd_sq] at hl
    simp only [coordAdd, inner_add_right, EuclideanSpace.inner_single_right,
      conj_trivial, PiLp.sub_apply] at hl
    unfold coordAdd at hu
    nlinarith
  ext i
  have hp := hall i 1
  have hn := hall i (-1)
  simp only [PiLp.add_apply, PiLp.sub_apply]
  nlinarith

theorem endpoint_step_gradient {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (x : Space n) (i : Fin n) :
    g (step g i x) = g x + EuclideanSpace.single i (-(g x i)) := by
  have hv : step g i x - x = EuclideanSpace.single i (-(g x i)) := by
    simp [step, coordAdd]
  have he : f (step g i x) = f x + ⟪g x, step g i x-x⟫ + ‖step g i x-x‖^2 / 2 := by
    rw [endpoint_coordinate_value h, hv]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, PiLp.norm_single,
      Real.norm_eq_abs, sq_abs]
    ring
  simpa only [hv] using endpoint_lower_equality_gradient h x (step g i x) he

theorem endpoint_fold_gradient {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (l : List (Fin n)) (x : Space n) (j : Fin n) :
    g (l.foldl (fun y i => step g i y) x) j = if j ∈ l then 0 else g x j := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, endpoint_step_gradient h]
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst j; simp [hjl]
      · simp [hjl, hji]

theorem endpoint_stationary_eq_minimizer {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (hmin : ∀ y, f 0 ≤ f y) (x : Space n) (hx : g x = 0) : x = 0 := by
  have hl := h.lower x 0
  rw [hx] at hl
  simp only [inner_zero_left, add_zero, zero_sub, norm_neg, one_div] at hl
  have hm := hmin x
  have hn : ‖x‖^2 = 0 := by nlinarith [sq_nonneg ‖x‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem endpoint_orderedSweep_eq_zero {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (hmin : ∀ y, f 0 ≤ f y)
    (σ : Equiv.Perm (Fin n)) (x : Space n) : orderedSweep (step g) id σ x = 0 := by
  apply endpoint_stationary_eq_minimizer h hmin
  ext j
  have hj : j ∈ List.ofFn σ := by
    rw [List.mem_ofFn]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  simpa [orderedSweep, hj] using endpoint_fold_gradient h (List.ofFn σ) x j

theorem endpoint_one_epoch_expected {n} {f : Space n → ℝ} {g : Space n → Space n}
    (h : Model f g 1) (hmin : ∀ y, f 0 ≤ f y) (hzero : f 0 = 0) (x : Space n) :
    sweepAverage (step g) f Finset.univ x = 0 := by
  rw [sweepAverage_univ_permutations]
  simp [endpoint_orderedSweep_eq_zero h hmin, hzero]

end
end RpcdV5
