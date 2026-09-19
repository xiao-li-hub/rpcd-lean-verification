import RpcdV5.Upper
import RpcdV5.RcdModel
import RpcdV5.LowerModel
import RpcdV5.LowerSampling
import RpcdV5.Complexity

/-!
# Actual dimension-free worst-case ratios

This file takes suprema over concrete objectives, gradients, dimensions, and
initializations. Positive initial function value is equivalent to the
manuscript's nonzero initialization for normalized strongly convex functions.
The class includes a continuous gradient, so it is the stated C1 class.
-/

namespace RpcdV5

open MergedRpcdAudit

noncomputable section

structure NormalizedProblem (mu : ℝ) where
  dim : ℕ
  dimension : 2 ≤ dim
  f : Space dim → ℝ
  g : Space dim → Space dim
  model : Model f g mu
  gradient_continuous : Continuous g
  zero : f 0 = 0
  minimum : ∀ y, f 0 ≤ f y
  x0 : Space dim
  positive : 0 < f x0

theorem NormalizedProblem.contDiff {mu : ℝ} (P : NormalizedProblem mu) :
    ContDiff ℝ 1 P.f := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun x => InnerProductSpace.toDual ℝ (Space P.dim) (P.g x), ?_, ?_⟩
  · exact (InnerProductSpace.toDual ℝ (Space P.dim)).continuous.comp P.gradient_continuous
  · intro x
    exact (hasGradientAt_iff_hasFDerivAt).mp (P.model.gradient x)

def NormalizedProblem.rpcdRatio {mu : ℝ} (P : NormalizedProblem mu) (K : ℕ) : ℝ :=
  rpcdExpected P.f P.g K P.x0 / P.f P.x0

def NormalizedProblem.rcdRatio {mu : ℝ} (P : NormalizedProblem mu) (K : ℕ) : ℝ :=
  finiteMarkovAverage (step P.g) (P.dim * K) P.f P.x0 / P.f P.x0

def rpcdWorstCase (mu : ℝ) (K : ℕ) : ℝ :=
  sSup (Set.range (fun P : NormalizedProblem mu => P.rpcdRatio K))

def rcdWorstCase (mu : ℝ) (K : ℕ) : ℝ :=
  sSup (Set.range (fun P : NormalizedProblem mu => P.rcdRatio K))

theorem NormalizedProblem.rpcdRatio_upper {mu : ℝ} (P : NormalizedProblem mu)
    (hmu : 0 < mu) (K : ℕ) : P.rpcdRatio K ≤ rpcdFactor mu ^ K := by
  unfold NormalizedProblem.rpcdRatio
  exact (div_le_iff₀ P.positive).2
    (rpcd_expected_upper P.model hmu P.zero K P.x0)

theorem NormalizedProblem.rcdRatio_upper {mu : ℝ} (P : NormalizedProblem mu)
    (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    P.rcdRatio K ≤ Real.exp (-mu * K) := by
  have hdim := P.dimension
  have hn : 0 < P.dim := by omega
  have hnR : (1 : ℝ) ≤ P.dim := by exact_mod_cast (show 1 ≤ P.dim by omega)
  have h := P.model.rcd_epoch_upper hn hmu (by linarith) P.minimum K P.x0
  simp only [P.zero, sub_zero] at h
  exact (div_le_iff₀ P.positive).2 h

def sparseProblem (mu : ℝ) (hmu : 0 < mu) (hmu1 : mu < 1) : NormalizedProblem mu where
  dim := 3
  dimension := by norm_num
  f := sparseEuclideanFunction (1 - mu)
  g := sparseEuclideanGradient (1 - mu)
  model := by
    convert sparseEuclidean_model (1 - mu) (by linarith) using 1 <;> ring
  gradient_continuous := sparseEuclideanGradient_continuous (1 - mu)
  zero := sparseEuclidean_zero (1 - mu)
  minimum := by
    intro y
    rw [sparseEuclidean_zero]
    by_cases hy : y = 0
    · subst y
      rw [sparseEuclidean_zero]
    · exact (sparseEuclidean_pos (1 - mu) (by linarith) (by linarith) y hy).le
  x0 := WithLp.toLp 2 (sparseU (1 - mu))
  positive := by
    apply sparseEuclidean_pos (1 - mu) (by linarith) (by linarith)
    intro he
    have hz := congrArg (fun x : Space 3 => x 0) he
    norm_num [sparseU] at hz

theorem rpcdRatio_bddAbove {mu : ℝ} (hmu : 0 < mu) (K : ℕ) :
    BddAbove (Set.range (fun P : NormalizedProblem mu => P.rpcdRatio K)) := by
  refine ⟨rpcdFactor mu ^ K, ?_⟩
  rintro _ ⟨P, rfl⟩
  exact P.rpcdRatio_upper hmu K

theorem rcdRatio_bddAbove {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    BddAbove (Set.range (fun P : NormalizedProblem mu => P.rcdRatio K)) := by
  refine ⟨Real.exp (-mu * K), ?_⟩
  rintro _ ⟨P, rfl⟩
  exact P.rcdRatio_upper hmu hmu1 K

theorem rpcdWorstCase_upper {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    rpcdWorstCase mu K ≤ rpcdFactor mu ^ K := by
  apply csSup_le
    (Set.range_nonempty_iff_nonempty.mpr ⟨sparseProblem mu hmu hmu1⟩)
  rintro _ ⟨P, rfl⟩
  exact P.rpcdRatio_upper hmu K

theorem rcdWorstCase_upper {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    rcdWorstCase mu K ≤ Real.exp (-mu * K) := by
  apply csSup_le
    (Set.range_nonempty_iff_nonempty.mpr ⟨sparseProblem mu hmu hmu1⟩)
  rintro _ ⟨P, rfl⟩
  exact P.rcdRatio_upper hmu hmu1 K

theorem NormalizedProblem.rpcdRatio_le_worstCase {mu : ℝ} (P : NormalizedProblem mu)
    (hmu : 0 < mu) (K : ℕ) : P.rpcdRatio K ≤ rpcdWorstCase mu K :=
  le_csSup (rpcdRatio_bddAbove hmu K) (Set.mem_range_self P)

theorem NormalizedProblem.rcdRatio_le_worstCase {mu : ℝ} (P : NormalizedProblem mu)
    (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) : P.rcdRatio K ≤ rcdWorstCase mu K :=
  le_csSup (rcdRatio_bddAbove hmu hmu1 K) (Set.mem_range_self P)

theorem rpcdWorstCase_zero {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    rpcdWorstCase mu 0 = 1 := by
  let P := sparseProblem mu hmu hmu1
  have hv : P.rpcdRatio 0 = 1 := by
    simp [NormalizedProblem.rpcdRatio, rpcdExpected, epochAverage, ne_of_gt P.positive]
  have hl := P.rpcdRatio_le_worstCase hmu 0
  have hu := rpcdWorstCase_upper hmu hmu1 0
  rw [hv] at hl
  simpa using le_antisymm hu hl

theorem rpcdWorstCase_attains_accuracy {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    ∃ K, rpcdWorstCase mu K ≤ eps := by
  refine ⟨⌈Real.log (1 / eps) / (-Real.log (rpcdFactor mu))⌉₊, ?_⟩
  apply (rpcdWorstCase_upper hmu hmu1 _).trans
  exact (geometric_accuracy_ceil_iff rpcdFactor_pos (rpcdFactor_lt_one hmu) heps _).2 le_rfl

def rpcdComplexity (mu eps : ℝ) (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) : ℕ :=
  accuracyIndex (rpcdWorstCase mu) eps (rpcdWorstCase_attains_accuracy hmu hmu1 heps)

theorem rpcd_complexity_upper {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    rpcdComplexity mu eps hmu hmu1 heps ≤
      ⌈Real.log (1 / eps) / (-Real.log (rpcdFactor mu))⌉₊ := by
  apply accuracyIndex_le
  apply (rpcdWorstCase_upper hmu hmu1 _).trans
  exact (geometric_accuracy_ceil_iff rpcdFactor_pos (rpcdFactor_lt_one hmu) heps _).2 le_rfl

theorem rpcd_complexity_upper_max {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) (heps1 : eps < 1) :
    rpcdComplexity mu eps hmu hmu1 heps ≤
      ⌈max (1 / mu) 2 * Real.log (1 / eps)⌉₊ :=
  (rpcd_complexity_upper hmu hmu1 heps).trans
    (Nat.ceil_le_ceil (rpcd_log_threshold_le_max hmu heps heps1))

theorem sparseProblem_rpcdRatio_exact {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (K : ℕ) : (sparseProblem mu hmu hmu1).rpcdRatio K = sparseBeta (1 - mu) ^ K := by
  exact sparse_rpcd_expected_ratio (1 - mu) (by linarith) (by linarith) K

theorem rpcdWorstCase_lower {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    sparseBeta (1 - mu) ^ K ≤ rpcdWorstCase mu K := by
  rw [← sparseProblem_rpcdRatio_exact hmu hmu1 K]
  exact (sparseProblem mu hmu hmu1).rpcdRatio_le_worstCase hmu K

/-- Both exact geometric ceiling bounds for the actual RPCD worst-case
accuracy threshold, matching the main complexity corollary. -/
theorem rpcd_benchmark_complexity {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    ⌈Real.log (1 / eps) / (-Real.log (sparseBeta (1 - mu)))⌉₊ ≤
      rpcdComplexity mu eps hmu hmu1 heps ∧
    rpcdComplexity mu eps hmu hmu1 heps ≤
      ⌈Real.log (1 / eps) / (-Real.log (rpcdFactor mu))⌉₊ := by
  refine ⟨?_, rpcd_complexity_upper hmu hmu1 heps⟩
  apply (geometric_accuracy_ceil_iff
    (sparseBeta_pos (1 - mu) (by linarith))
    (sparseBeta_lt_one (1 - mu) (by linarith) (by linarith)) heps _).1
  exact (rpcdWorstCase_lower hmu hmu1 _).trans
    (accuracyIndex_spec (rpcdWorstCase mu) eps
      (rpcdWorstCase_attains_accuracy hmu hmu1 heps))

/-- Explicit constants for the uniform RPCD complexity order, valid on
every `0 < mu <= mu0 < 1`, including tolerances close to one. -/
theorem rpcd_complexity_uniform_constants {mu mu0 eps : ℝ}
    (hmu : 0 < mu) (hbound : mu ≤ mu0) (hmu0 : mu0 < 1)
    (heps : 0 < eps) (heps1 : eps < 1) :
    (1 - mu0) / 6 * (1 + Real.log (1 / eps) / mu) ≤
        (rpcdComplexity mu eps hmu (lt_of_le_of_lt hbound hmu0) heps : ℝ) ∧
    (rpcdComplexity mu eps hmu (lt_of_le_of_lt hbound hmu0) heps : ℝ) ≤
        2 * (1 + Real.log (1 / eps) / mu) := by
  have hmu1 : mu < 1 := lt_of_le_of_lt hbound hmu0
  have hc := rpcd_benchmark_complexity hmu hmu1 heps
  have h1 : 1 ≤ rpcdComplexity mu eps hmu hmu1 heps :=
    accuracyIndex_pos (rpcdWorstCase mu) heps1 (rpcdWorstCase_zero hmu hmu1) _
  have h1R : (1 : ℝ) ≤ rpcdComplexity mu eps hmu hmu1 heps := by exact_mod_cast h1
  have hL : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).2 heps1)
  have hl : (1 - mu0) / 3 * (Real.log (1 / eps) / mu) ≤
      (rpcdComplexity mu eps hmu hmu1 heps : ℝ) :=
    (sparseBeta_log_threshold_lower hmu hbound hmu0 heps heps1).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast hc.1))
  constructor
  · have hm0 : 0 < mu0 := lt_of_lt_of_le hmu hbound
    have ha : (1 - mu0) / 3 ≤
        (rpcdComplexity mu eps hmu hmu1 heps : ℝ) := by linarith
    nlinarith
  · have hu : (rpcdComplexity mu eps hmu hmu1 heps : ℝ) ≤
        (⌈Real.log (1 / eps) / (-Real.log (rpcdFactor mu))⌉₊ : ℝ) := by exact_mod_cast hc.2
    have hlog : 0 < -Real.log (rpcdFactor mu) :=
      neg_pos.mpr (Real.log_neg rpcdFactor_pos (rpcdFactor_lt_one hmu))
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ Real.log (1 / eps) / (-Real.log (rpcdFactor mu)) by positivity)
    have ht := rpcd_log_threshold_le_twice hmu hmu1 heps heps1
    linarith

theorem sparse_rcd_markov_eq (r : ℝ) (t : ℕ) (x : Space 3) :
    finiteMarkovAverage (step (sparseEuclideanGradient r)) t
      (sparseEuclideanFunction r) x = sparseRcdExpectedEnergy r t (WithLp.ofLp x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [finiteMarkovAverage_succ, finiteUniformAverage, Fintype.card_fin,
      sparseRcdExpectedEnergy, ih, sparseEuclidean_step]
    norm_num

theorem sparseProblem_rcdRatio_exact {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1)
    (K : ℕ) : (sparseProblem mu hmu hmu1).rcdRatio K = rcdAlpha mu ^ (3 * K) := by
  change finiteMarkovAverage (step (sparseEuclideanGradient (1 - mu))) (3 * K)
    (sparseEuclideanFunction (1 - mu)) (WithLp.toLp 2 (sparseU (1 - mu))) /
    sparseEuclideanFunction (1 - mu) (WithLp.toLp 2 (sparseU (1 - mu))) = _
  rw [sparse_rcd_markov_eq]
  exact sparseRcdExpectedRatio_exact mu hmu hmu1 K

/-- The explicit fixed-dimensional witness bounds the literal supremum. -/
theorem rcdWorstCase_lower {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) (K : ℕ) :
    rcdAlpha mu ^ (3 * K) ≤ rcdWorstCase mu K := by
  rw [← sparseProblem_rcdRatio_exact hmu hmu1 K]
  exact (sparseProblem mu hmu hmu1).rcdRatio_le_worstCase hmu hmu1 K

theorem rcdWorstCase_zero {mu : ℝ} (hmu : 0 < mu) (hmu1 : mu < 1) :
    rcdWorstCase mu 0 = 1 := by
  have hu := rcdWorstCase_upper hmu hmu1 0
  have hl := rcdWorstCase_lower hmu hmu1 0
  simp only [Nat.mul_zero, pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero] at hu hl
  exact le_antisymm hu hl

theorem rcdWorstCase_attains_accuracy {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    ∃ K, rcdWorstCase mu K ≤ eps := by
  refine ⟨⌈Real.log (1 / eps) / mu⌉₊, ?_⟩
  exact (rcdWorstCase_upper hmu hmu1 _).trans (rcd_upper_accuracy_ceil hmu heps)

def rcdComplexity (mu eps : ℝ) (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) : ℕ :=
  accuracyIndex (rcdWorstCase mu) eps (rcdWorstCase_attains_accuracy hmu hmu1 heps)

/-- The manuscript's full RCD benchmark, including actual worst-case suprema
and the least integer accuracy threshold. -/
theorem rcd_benchmark_complexity {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) :
    ⌈Real.log (1 / eps) / (3 * mu)⌉₊ ≤ rcdComplexity mu eps hmu hmu1 heps ∧
    rcdComplexity mu eps hmu hmu1 heps ≤ ⌈Real.log (1 / eps) / mu⌉₊ := by
  constructor
  · apply rcd_lower_accuracy_ceil hmu hmu1 heps
    exact (rcdWorstCase_lower hmu hmu1 _).trans
      (accuracyIndex_spec (rcdWorstCase mu) eps
        (rcdWorstCase_attains_accuracy hmu hmu1 heps))
  · apply accuracyIndex_le
    exact (rcdWorstCase_upper hmu hmu1 _).trans (rcd_upper_accuracy_ceil hmu heps)

/-- Explicit universal constants behind the RCD `Theta(1+mu^-1 log(1/eps))`
statement, with all integer-rounding effects retained. -/
theorem rcd_complexity_uniform_constants {mu eps : ℝ}
    (hmu : 0 < mu) (hmu1 : mu < 1) (heps : 0 < eps) (heps1 : eps < 1) :
    (1 + Real.log (1 / eps) / mu) / 6 ≤
        (rcdComplexity mu eps hmu hmu1 heps : ℝ) ∧
    (rcdComplexity mu eps hmu hmu1 heps : ℝ) ≤
        1 + Real.log (1 / eps) / mu := by
  have hc := rcd_benchmark_complexity hmu hmu1 heps
  have h1 : 1 ≤ rcdComplexity mu eps hmu hmu1 heps :=
    accuracyIndex_pos (rcdWorstCase mu) heps1 (rcdWorstCase_zero hmu hmu1) _
  have h1R : (1 : ℝ) ≤ rcdComplexity mu eps hmu hmu1 heps := by exact_mod_cast h1
  have hL : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).2 heps1)
  have hl : Real.log (1 / eps) / (3 * mu) ≤
      (rcdComplexity mu eps hmu hmu1 heps : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc.1)
  have hid : Real.log (1 / eps) / mu = 3 * (Real.log (1 / eps) / (3 * mu)) := by ring
  constructor
  · rw [hid]
    nlinarith
  · have hu : (rcdComplexity mu eps hmu hmu1 heps : ℝ) ≤
        (⌈Real.log (1 / eps) / mu⌉₊ : ℝ) := by exact_mod_cast hc.2
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (1 / eps) / mu by positivity)
    linarith

end

end RpcdV5
