import RpcdV5.Upper
import MergedRpcdAudit.RpcdUpperEndToEnd

/-! # The analytic quadratic specialization and its Moreau envelope

The quadratic objective is defined on the same Euclidean space as the general
theorem, with its genuine gradient.  The resolvent formula is derived from
the actual proximal minimizer's optimality condition.
-/

namespace RpcdV5

open Matrix MergedRpcdAudit
open scoped BigOperators InnerProductSpace RealInnerProductSpace ContDiff

noncomputable section

def quadraticGradient {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Space n → Space n :=
  Q.toEuclideanLin

def quadraticFunction {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Space n) : ℝ :=
  ⟪x, quadraticGradient Q x⟫_ℝ / 2

theorem quadraticFunction_energy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Space n) : quadraticFunction Q x = energy Q (WithLp.ofLp x) / 2 := by
  simp [quadraticFunction, quadraticGradient, energy, PiLp.inner_apply,
    Matrix.toEuclideanLin_apply, dotProduct, mul_comm]

theorem quadratic_inner_symm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ = Q) (x y : Space n) :
    ⟪x, quadraticGradient Q y⟫_ℝ = ⟪quadraticGradient Q x, y⟫_ℝ := by
  simpa [quadraticGradient, Matrix.toEuclideanLin_apply, PiLp.inner_apply,
    dotProduct, mul_comm, hQ] using
    (Matrix.dotProduct_transpose_mulVec Q (WithLp.ofLp y) (WithLp.ofLp x)).symm

theorem quadratic_hasGradientAt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ = Q) (x : Space n) :
    HasGradientAt (quadraticFunction Q) (quadraticGradient Q x) x := by
  let A : Space n →L[ℝ] Space n := Q.toEuclideanLin.toContinuousLinearMap
  have h := ((hasFDerivAt_id x).inner (𝕜 := ℝ) A.hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h using 1
  · funext y
    simp [quadraticFunction, quadraticGradient, A, div_eq_mul_inv, mul_comm]
  · ext y
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul]
    change ⟪quadraticGradient Q x, y⟫_ℝ =
      1 / 2 * (⟪x, quadraticGradient Q y⟫_ℝ + ⟪y, quadraticGradient Q x⟫_ℝ)
    rw [quadratic_inner_symm Q hQ, real_inner_comm y]
    ring

theorem quadratic_expansion {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ = Q) (x y : Space n) :
    quadraticFunction Q y = quadraticFunction Q x +
      ⟪quadraticGradient Q x, y - x⟫_ℝ + quadraticFunction Q (y - x) := by
  unfold quadraticFunction
  have hs := quadratic_inner_symm Q hQ x y
  simp only [quadraticGradient, map_sub, inner_sub_left, inner_sub_right] at *
  linarith [real_inner_comm (Q.toEuclideanLin x) y,
    real_inner_comm (Q.toEuclideanLin x) x]

theorem quadraticFunction_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadraticFunction Q 0 = 0 := by
  simp [quadraticFunction]

theorem quadraticGradient_continuous {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadraticGradient Q) := Q.toEuclideanLin.continuous_of_finiteDimensional

theorem quadratic_model {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q) :
    Model (quadraticFunction Q) (quadraticGradient Q) μ := by
  constructor
  · exact quadratic_hasGradientAt Q hQ
  · intro x y
    rw [quadratic_expansion Q hQ x y, quadraticFunction_energy Q (y - x)]
    have h := hμQ (WithLp.ofLp (y - x))
    simp only [energy, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at *
    rw [EuclideanSpace.real_norm_sq_eq]
    have he : (∑ i, (y - x) i ^ 2) =
        WithLp.ofLp (y - x) ⬝ᵥ WithLp.ofLp (y - x) := by
      simp [dotProduct, pow_two]
    rw [he]
    linarith
  · intro x i t
    rw [quadratic_expansion Q hQ x (coordAdd x i t)]
    have he : coordAdd x i t - x = EuclideanSpace.single i t := by
      simp [coordAdd]
    rw [he]
    have hf : quadraticFunction Q (EuclideanSpace.single i t) = t ^ 2 / 2 := by
      rw [quadraticFunction_energy]
      simp [energy, dotProduct, Matrix.mulVec, EuclideanSpace.single, hdiag, pow_two]
    rw [hf]
    simp [EuclideanSpace.inner_single_right]
    ring_nf
    exact le_rfl

theorem quadratic_regularized_expansion {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ = Q) (τ : ℝ) (x z : Space n) :
    regularized (quadraticFunction Q) τ x z = quadraticFunction Q x -
      ⟪quadraticGradient Q x, x - z⟫_ℝ +
      (⟪x - z, quadraticGradient Q (x - z)⟫_ℝ + τ * ‖x - z‖ ^ 2) / 2 := by
  unfold regularized
  rw [quadratic_expansion Q hQ x z]
  have hn : z - x = -(x - z) := by abel
  rw [hn]
  simp only [quadraticFunction, quadraticGradient, map_neg, inner_neg_left,
    inner_neg_right, neg_neg, norm_neg]
  ring

theorem quadratic_gap_resolvent {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ τ : ℝ) (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (hp : 0 < μ + τ) (x : Space n) :
    gap (quadraticFunction Q) τ Finset.univ x =
      ((Q *ᵥ WithLp.ofLp x) ⬝ᵥ
        ((Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Q *ᵥ WithLp.ofLp x))) / 2 := by
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  have hm := quadratic_model Q μ hs hdiag hμQ
  let z := prox (quadraticFunction Q) τ Finset.univ x
  let d := x - z
  have hz : quadraticGradient Q z = τ • d := by
    ext i
    simpa [z, d] using prox_optimality hm τ ht hp Finset.univ x (Finset.mem_univ i)
  have hgrad : quadraticGradient Q d + τ • d = quadraticGradient Q x := by
    dsimp [d, quadraticGradient] at hz ⊢
    rw [map_sub, ← hz]
    abel
  have he : ⟪d, quadraticGradient Q d⟫_ℝ + τ * ‖d‖ ^ 2 =
      ⟪quadraticGradient Q x, d⟫_ℝ := by
    have hi := congrArg (fun w => ⟪d, w⟫_ℝ) hgrad
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm d (quadraticGradient Q x)] using hi
  have hgap : gap (quadraticFunction Q) τ Finset.univ x =
      ⟪quadraticGradient Q x, d⟫_ℝ / 2 := by
    unfold gap envelope
    rw [quadratic_regularized_expansion Q hs]
    change quadraticFunction Q x - (quadraticFunction Q x -
      ⟪quadraticGradient Q x, d⟫_ℝ +
      (⟪d, quadraticGradient Q d⟫_ℝ + τ * ‖d‖ ^ 2) / 2) = _
    rw [he]
    ring
  have hmat : (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp d =
      Q *ᵥ WithLp.ofLp x := by
    have hv := congrArg WithLp.ofLp hgrad
    simpa [quadraticGradient, Matrix.toEuclideanLin_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec] using hv
  have hpos : (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    hQ.add_posSemidef (Matrix.PosSemidef.one.smul ht)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hd : WithLp.ofLp d =
      (Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Q *ᵥ WithLp.ofLp x) := by
    rw [← hmat, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hgap]
  congr 1
  have hi : ⟪quadraticGradient Q x, d⟫_ℝ =
      (Q *ᵥ WithLp.ofLp x) ⬝ᵥ WithLp.ofLp d := by
    simp [quadraticGradient, Matrix.toEuclideanLin_apply, PiLp.inner_apply,
      dotProduct, mul_comm]
  rw [hi, hd]

/-- The arbitrary-regularization quadratic matrix decrease, derived from
the general random-sweep theorem and the exact quadratic resolvent gap. -/
theorem quadratic_sweep_resolvent_decrease {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (hQ : Q.PosDef) (hdiag : ∀ i, Q i i = 1)
    (hμQ : QuadraticLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) Q)
    (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ) (x : Space n) :
    ((Q *ᵥ WithLp.ofLp x) ⬝ᵥ
      ((Q + τ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Q *ᵥ WithLp.ofLp x))) / 4 ≤
      quadraticFunction Q x -
        sweepAverage (step (quadraticGradient Q)) (quadraticFunction Q) Finset.univ x := by
  have hs : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ.isHermitian
  have h := moreau_random_sweep (quadratic_model Q μ hs hdiag hμQ) τ ht ha Finset.univ x
  rw [quadratic_gap_resolvent Q μ τ hQ hdiag hμQ ht (by linarith)] at h
  norm_num [sweepDecrease, div_div] at h ⊢
  exact h

end
end RpcdV5
