import Mathlib
import MergedRpcdAudit.RcdFull

/-!
# Generic finite-average and dimension-limit bridges

These lemmas isolate the logical steps used repeatedly in the manuscript:
selecting a deterministic initialization from a finite average, passing a
dimensionwise lower bound through a convergent family, and selecting a
strictly positive comparison witness from a positive averaged difference.
-/

namespace MergedRpcdAudit

open Filter Topology BigOperators

noncomputable section

/-- A uniform average over a nonempty finite type is no larger than at least
one of its summands.  This is the exact deterministic-selection step needed
after replacing the spherical initialization by a finite isotropic family. -/
theorem finiteUniformAverage_le_some
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, finiteUniformAverage f ≤ f i := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max f
  refine ⟨i, ?_⟩
  unfold finiteUniformAverage
  have hcard : (0 : ℝ) < Fintype.card ι := by positivity
  rw [div_le_iff₀ hcard]
  calc
    ∑ j, f j ≤ ∑ _j : ι, f i :=
      Finset.sum_le_sum fun j _ ↦ hi j
    _ = f i * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- If a finite uniform average is positive, one deterministic summand is
strictly positive. -/
theorem exists_pos_of_finiteUniformAverage_pos
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (havg : 0 < finiteUniformAverage f) :
    ∃ i, 0 < f i := by
  obtain ⟨i, hi⟩ := finiteUniformAverage_le_some f
  exact ⟨i, lt_of_lt_of_le havg hi⟩

/-- A common upper bound on every member of a convergent dimension family
also bounds its limit. -/
theorem limit_le_of_dimensionwise_le
    {f : ℕ → ℝ} {a R : ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (hR : ∀ n, f n ≤ R) :
    a ≤ R := by
  exact le_of_tendsto hf (Eventually.of_forall hR)

/-- A strictly positive limit is eventually positive. -/
theorem eventually_pos_of_tendsto_pos
    {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < f n :=
  hf.eventually_const_lt ha

/-- The fixed-horizon version of the standard `(1-a/n)^n` passage.  It is
stated in terms of the exact first-order limit, which is the natural output
of the explicit two-by-two eigenvalue calculation. -/
theorem fixed_horizon_pow_limit
    (zeta : ℕ → ℝ) (a : ℝ) (K : ℕ)
    (hfirst : Tendsto (fun n : ℕ ↦ (n : ℝ) * (zeta n - 1)) atTop (𝓝 (-a))) :
    Tendsto (fun n ↦ zeta n ^ (n * K)) atTop
      (𝓝 (Real.exp (-a * K))) := by
  have hbase : Tendsto (fun n ↦ zeta n ^ n) atTop
      (𝓝 (Real.exp (-a))) := by
    have h := Real.tendsto_one_add_pow_exp_of_tendsto
      (g := fun n ↦ zeta n - 1) hfirst
    simpa using h
  have hpow := Filter.Tendsto.pow hbase K
  convert hpow using 1
  · funext n
    rw [← pow_mul]
  · rw [← Real.exp_nat_mul]
    congr 1
    ring

end

end MergedRpcdAudit
