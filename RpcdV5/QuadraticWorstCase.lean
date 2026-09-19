import RpcdV5.WorstCase
import RpcdV5.Quadratic

/-!
# The literal strongly convex quadratic subclass

The supremum ranges over all dimensions at least two, positive-definite
unit-diagonal matrices with the specified Rayleigh lower bound, and nonzero
initial vectors. The fixed sparse quadratic belongs to this precise class,
so the same lower and upper factors apply without any structural restriction
on the Hessian.
-/

namespace RpcdV5

open Matrix MergedRpcdAudit
open scoped BigOperators

noncomputable section

theorem quadraticFunction_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x : Space n) (hx : x ≠ 0) : 0 < quadraticFunction Q x := by
  have hx' : WithLp.ofLp x ≠ 0 := by
    intro he
    apply hx
    ext i
    exact congr_fun he i
  have hp := hQ.dotProduct_mulVec_pos hx'
  rw [quadraticFunction_energy]
  change 0 < (WithLp.ofLp x ⬝ᵥ (Q *ᵥ WithLp.ofLp x)) / 2
  simp only [star_trivial] at hp
  positivity

theorem quadraticFunction_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x : Space n) : 0 ≤ quadraticFunction Q x := by
  by_cases hx : x = 0
  · subst x
    rw [quadraticFunction_zero]
  · exact (quadraticFunction_pos Q hQ x hx).le

structure QuadraticProblem (mu : ℝ) where
  dim : ℕ
  dimension : 2 ≤ dim
  Q : Matrix (Fin dim) (Fin dim) ℝ
  posDef : Q.PosDef
  diagonal : ∀ i, Q i i = 1
  rayleigh : QuadraticLE (mu • (1 : Matrix (Fin dim) (Fin dim) ℝ)) Q
  x0 : Space dim
  nonzero : x0 ≠ 0

def QuadraticProblem.toNormalized {mu : ℝ} (P : QuadraticProblem mu) :
    NormalizedProblem mu where
  dim := P.dim
  dimension := P.dimension
  f := quadraticFunction P.Q
  g := quadraticGradient P.Q
  model := quadratic_model P.Q mu
    (by simpa [Matrix.IsHermitian] using P.posDef.isHermitian) P.diagonal P.rayleigh
  gradient_continuous := quadraticGradient_continuous P.Q
  zero := quadraticFunction_zero P.Q
  minimum := by
    intro y
    rw [quadraticFunction_zero]
    exact quadraticFunction_nonneg P.Q P.posDef y
  x0 := P.x0
  positive := quadraticFunction_pos P.Q P.posDef P.x0 P.nonzero

def QuadraticProblem.rpcdRatio {mu : ℝ} (P : QuadraticProblem mu) (K : ℕ) : ℝ :=
  rpcdExpected (quadraticFunction P.Q) (quadraticGradient P.Q) K P.x0 /
    quadraticFunction P.Q P.x0

def quadraticRpcdWorstCase (mu : ℝ) (K : ℕ) : ℝ :=
  sSup (Set.range (fun P : QuadraticProblem mu => P.rpcdRatio K))

theorem QuadraticProblem.rpcdRatio_upper {mu : ℝ} (P : QuadraticProblem mu)
    (hmu : 0 < mu) (K : ℕ) : P.rpcdRatio K ≤ rpcdFactor mu ^ K :=
  P.toNormalized.rpcdRatio_upper hmu K

theorem sparseQ_symmetric (r : ℝ) : (sparseQ r)ᵀ = sparseQ r := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sparseQ]

theorem sparseQ_diagonal (r : ℝ) (i : Fin 3) : sparseQ r i i = 1 := by
  fin_cases i <;> norm_num [sparseQ]

theorem sparseQ_posDef (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : (sparseQ r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa [Matrix.IsHermitian] using sparseQ_symmetric r)
  intro x hx
  have hp := sparseFunction_pos r hr hr1 x hx
  rw [sparseFunction_matrix] at hp
  simp only [star_trivial, dotProduct]
  linarith

theorem sparseQ_rayleigh (r : ℝ) (hr : 0 ≤ r) :
    QuadraticLE ((1 - r) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (sparseQ r) := by
  intro x
  have h := sparseFunction_strongConvexity r hr 0 x
  have hg : sparseGradient r 0 = 0 := by
    ext i
    fin_cases i <;> simp [sparseGradient]
  simp only [sparseFunction_zero, hg, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, sub_zero] at h
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have he : sparseFunction r x = (x ⬝ᵥ (sparseQ r *ᵥ x)) / 2 :=
    sparseFunction_matrix r x
  have hs : (∑ i, x i ^ 2) = x ⬝ᵥ x := by simp [dotProduct, pow_two]
  rw [hs, he] at h
  linarith

theorem sparse_quadratic_function (r : ℝ) :
    quadraticFunction (sparseQ r) = sparseEuclideanFunction r := by
  funext x
  rw [quadraticFunction_energy]
  exact (sparseFunction_matrix r (WithLp.ofLp x)).symm

theorem sparse_quadratic_gradient (r : ℝ) :
    quadraticGradient (sparseQ r) = sparseEuclideanGradient r := by
  funext x
  ext i
  have h := congr_fun (sparseGradient_matrix r (WithLp.ofLp x)) i
  simpa [quadraticGradient, sparseEuclideanGradient, Matrix.toEuclideanLin_apply] using h.symm

def sparseQuadraticProblem (mu : ℝ) (hmu : 0 < mu) (hmu1 : mu < 1) :
    QuadraticProblem mu where
  dim := 3
  dimension := by norm_num
  Q := sparseQ (1 - mu)
  posDef := sparseQ_posDef (1 - mu) (by linarith) (by linarith)
  diagonal := sparseQ_diagonal (1 - mu)
  rayleigh := by
    convert sparseQ_rayleigh (1 - mu) (by linarith) using 1 <;> ring
  x0 := WithLp.toLp 2 (sparseU (1 - mu))
  nonzero := by
    intro he
    have hz := congrArg (fun x : Space 3 => x 0) he
    norm_num [sparseU] at hz

theorem sparseQuadraticProblem_ratio {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (K : ℕ) : (sparseQuadraticProblem mu hmu hmu1).rpcdRatio K =
      sparseBeta (1 - mu) ^ K := by
  change rpcdExpected (quadraticFunction (sparseQ (1 - mu)))
    (quadraticGradient (sparseQ (1 - mu))) K (WithLp.toLp 2 (sparseU (1 - mu))) /
    quadraticFunction (sparseQ (1 - mu)) (WithLp.toLp 2 (sparseU (1 - mu))) = _
  rw [sparse_quadratic_function, sparse_quadratic_gradient]
  exact sparse_rpcd_expected_ratio (1 - mu) (by linarith) (by linarith) K

theorem quadraticRpcdRatio_bddAbove {mu : ℝ} (hmu : 0 < mu) (K : ℕ) :
    BddAbove (Set.range (fun P : QuadraticProblem mu => P.rpcdRatio K)) := by
  refine ⟨rpcdFactor mu ^ K, ?_⟩
  rintro _ ⟨P, rfl⟩
  exact P.rpcdRatio_upper hmu K

/-- The exact sandwich for the literal quadratic-subclass supremum. -/
theorem quadraticRpcdWorstCase_bounds {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (K : ℕ) : sparseBeta (1 - mu) ^ K ≤ quadraticRpcdWorstCase mu K ∧
      quadraticRpcdWorstCase mu K ≤ rpcdFactor mu ^ K := by
  constructor
  · rw [← sparseQuadraticProblem_ratio hmu hmu1 K]
    exact le_csSup (quadraticRpcdRatio_bddAbove hmu K)
      (Set.mem_range_self (sparseQuadraticProblem mu hmu hmu1))
  · apply csSup_le
      (Set.range_nonempty_iff_nonempty.mpr ⟨sparseQuadraticProblem mu hmu hmu1⟩)
    rintro _ ⟨P, rfl⟩
    exact P.rpcdRatio_upper hmu K

/-- Exact least-horizon ceiling bounds hold on the quadratic subclass too. -/
theorem quadraticRpcd_complexity_bounds {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    ∃ h : ∃ K, quadraticRpcdWorstCase mu K ≤ eps,
      ⌈Real.log (1 / eps) / (-Real.log (sparseBeta (1 - mu)))⌉₊ ≤
        accuracyIndex (quadraticRpcdWorstCase mu) eps h ∧
      accuracyIndex (quadraticRpcdWorstCase mu) eps h ≤
        ⌈Real.log (1 / eps) / (-Real.log (rpcdFactor mu))⌉₊ := by
  exact accuracyIndex_geometric_sandwich (quadraticRpcdWorstCase mu)
    (sparseBeta_pos (1 - mu) (by linarith))
    (sparseBeta_lt_one (1 - mu) (by linarith) (by linarith))
    rpcdFactor_pos (rpcdFactor_lt_one hmu) heps
    (fun K => (quadraticRpcdWorstCase_bounds hmu hmu1 K).1)
    (fun K => (quadraticRpcdWorstCase_bounds hmu hmu1 K).2)

end

end RpcdV5
