import Mathlib
import MergedRpcdAudit.RcdAlgebra
import MergedRpcdAudit.RcdPerturbation

/-!
# End-to-end finite RCD audit

This module closes as much as possible of the finite, with-replacement RCD
argument used in the paper.  Expectations are represented by exact uniform
finite sums, without adding a probability-space postulate.
-/

namespace MergedRpcdAudit

open Matrix BigOperators Filter Topology

noncomputable section

/-! ## Exact finite averages and independent-update iteration -/

/-- Uniform average over a nonempty finite type.  This is the only notion of
expectation needed below. -/
def finiteUniformAverage {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

/-- Exact finite expectation after `t` independent, uniformly sampled
updates.  The recursion enumerates the full finite update tree. -/
def finiteMarkovAverage {ι X : Type*} [Fintype ι]
    (step : ι → X → X) : ℕ → (X → ℝ) → X → ℝ
  | 0, F, x => F x
  | t + 1, F, x =>
      finiteUniformAverage (fun i => finiteMarkovAverage step t F (step i x))

@[simp] theorem finiteMarkovAverage_zero
    {ι X : Type*} [Fintype ι] (step : ι → X → X)
    (F : X → ℝ) (x : X) :
    finiteMarkovAverage step 0 F x = F x := rfl

@[simp] theorem finiteMarkovAverage_succ
    {ι X : Type*} [Fintype ι] (step : ι → X → X)
    (t : ℕ) (F : X → ℝ) (x : X) :
    finiteMarkovAverage step (t + 1) F x =
      finiteUniformAverage (fun i => finiteMarkovAverage step t F (step i x)) := rfl

theorem finiteUniformAverage_mono
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : ι → ℝ} (hfg : ∀ i, f i ≤ g i) :
    finiteUniformAverage f ≤ finiteUniformAverage g := by
  unfold finiteUniformAverage
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  exact (div_le_div_iff_of_pos_right hn).2
    (Finset.sum_le_sum fun i _ => hfg i)

theorem finiteUniformAverage_const
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    finiteUniformAverage (fun _ : ι => c) = c := by
  unfold finiteUniformAverage
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [hn]

theorem finiteUniformAverage_add
    {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    finiteUniformAverage (fun i => f i + g i) =
      finiteUniformAverage f + finiteUniformAverage g := by
  simp [finiteUniformAverage, Finset.sum_add_distrib]
  ring

theorem finiteUniformAverage_mul
    {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    finiteUniformAverage (fun i => c * f i) =
      c * finiteUniformAverage f := by
  simp [finiteUniformAverage, ← Finset.mul_sum]
  ring

theorem finiteMarkovAverage_mono
    {ι X : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → X → X) {F G : X → ℝ}
    (hFG : ∀ x, F x ≤ G x) :
    ∀ t x, finiteMarkovAverage step t F x ≤
      finiteMarkovAverage step t G x := by
  intro t
  induction t with
  | zero => exact hFG
  | succ t ih =>
      intro x
      exact finiteUniformAverage_mono fun i => ih (step i x)

theorem finiteMarkovAverage_mul
    {ι X : Type*} [Fintype ι]
    (step : ι → X → X) (c : ℝ) (F : X → ℝ) :
    ∀ t x, finiteMarkovAverage step t (fun y => c * F y) x =
      c * finiteMarkovAverage step t F x := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      simp only [finiteMarkovAverage_succ, ih]
      exact finiteUniformAverage_mul c _

/-- Iteration of a pointwise one-step contraction through the exact finite
with-replacement process. -/
theorem finiteMarkovAverage_geometric
    {ι X : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → X → X) (F : X → ℝ) (q : ℝ)
    (hq : 0 ≤ q)
    (hstep : ∀ x,
      finiteUniformAverage (fun i => F (step i x)) ≤ q * F x) :
    ∀ t x, finiteMarkovAverage step t F x ≤ q ^ t * F x := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
      intro x
      calc
        finiteMarkovAverage step (t + 1) F x =
            finiteUniformAverage
              (fun i => finiteMarkovAverage step t F (step i x)) := rfl
        _ ≤ finiteUniformAverage (fun i => q ^ t * F (step i x)) :=
          finiteUniformAverage_mono fun i => ih (step i x)
        _ = q ^ t * finiteUniformAverage (fun i => F (step i x)) :=
          finiteUniformAverage_mul _ _
        _ ≤ q ^ t * (q * F x) :=
          mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hq t)
        _ = q ^ (t + 1) * F x := by rw [pow_succ]; ring

/-! ## The spectral lower bound `Q² ⪰ μQ` -/

theorem normSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ normSq x := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : x i ^ 2 = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_hj : j ∈ Finset.univ) => sq_nonneg (x j))).mp h
      exact hzero i (Finset.mem_univ i)
    exact (sq_eq_zero_iff).mp hi
  · rintro rfl
    simp [normSq]

theorem energy_sq_le_normSq_mul_normSq
    {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    energy Q x ^ 2 ≤ normSq x * normSq (Q *ᵥ x) := by
  simpa [energy, normSq, dotProduct] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (Q *ᵥ x))

theorem energy_matrix_sq_eq_normSq
    {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) (hQ : Qᵀ = Q) :
    energy (Q * Q) x = normSq (Q *ᵥ x) := by
  unfold energy normSq
  rw [← Matrix.mulVec_mulVec]
  have h := Matrix.dotProduct_transpose_mulVec Q (Q *ᵥ x) x
  simpa [hQ, dotProduct_comm, dotProduct, pow_two] using h.symm

/-- A Rayleigh lower bound `Q ⪰ μI`, symmetry, and `μ>0` imply the exact
quadratic-form inequality `Q² ⪰ μQ` used by the RCD upper bound. -/
theorem matrix_sq_ge_mu_matrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (mu : ℝ)
    (hQ : Qᵀ = Q) (hmu : 0 < mu)
    (hRayleigh : QuadraticLE (mu • (1 : Matrix ι ι ℝ)) Q) :
    QuadraticLE (mu • Q) (Q * Q) := by
  intro x
  have hlow : mu * normSq x ≤ energy Q x := by
    have h := hRayleigh x
    calc
      mu * normSq x =
          x ⬝ᵥ ((mu • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
        simp only [normSq, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, dotProduct]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [Pi.smul_apply, smul_eq_mul, pow_two]
        ring
      _ ≤ x ⬝ᵥ (Q *ᵥ x) := h
      _ = energy Q x := rfl
  have henergy : 0 ≤ energy Q x :=
    le_trans (mul_nonneg hmu.le (normSq_nonneg x)) hlow
  by_cases hx : normSq x = 0
  · have hx0 : x = 0 := (normSq_eq_zero_iff x).mp hx
    subst x
    simp [energy]
  · have hxpos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hx)
    have hmul : mu * normSq x * energy Q x ≤
        normSq x * normSq (Q *ᵥ x) := by
      calc
        mu * normSq x * energy Q x ≤ energy Q x ^ 2 := by
          nlinarith
        _ ≤ normSq x * normSq (Q *ᵥ x) :=
          energy_sq_le_normSq_mul_normSq Q x
    have hcancel : mu * energy Q x ≤ normSq (Q *ᵥ x) := by
      nlinarith [hmul]
    rw [show x ⬝ᵥ ((mu • Q) *ᵥ x) = mu * energy Q x by
      simp [energy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]]
    change mu * energy Q x ≤ energy (Q * Q) x
    rw [energy_matrix_sq_eq_normSq Q x hQ]
    exact hcancel

/-! ## RCD energy upper bound through the full finite process -/

def rcdExpectedEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (t : ℕ) (x : ι → ℝ) : ℝ :=
  finiteMarkovAverage (rcdUpdate Q) t (energy Q) x

theorem rcd_one_step_finite_average
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    finiteUniformAverage (fun i => energy Q (rcdUpdate Q i x)) =
      energy Q x - normSq (Q *ᵥ x) / Fintype.card ι := by
  unfold finiteUniformAverage
  rw [rcd_uniform_average_energy Q x hQ hdiag]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hn]

theorem rcd_one_step_contraction_from_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (mu : ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1)
    (hQsq : QuadraticLE (mu • Q) (Q * Q)) :
    ∀ x,
      finiteUniformAverage (fun i => energy Q (rcdUpdate Q i x)) ≤
        (1 - mu / Fintype.card ι) * energy Q x := by
  intro x
  have hloss : mu * energy Q x ≤ normSq (Q *ᵥ x) := by
    have h := hQsq x
    rw [show x ⬝ᵥ ((mu • Q) *ᵥ x) = mu * energy Q x by
      simp [energy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]] at h
    change mu * energy Q x ≤ energy (Q * Q) x at h
    rwa [energy_matrix_sq_eq_normSq Q x hQ] at h
  rw [rcd_one_step_finite_average Q x hQ hdiag]
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  have hdiv := div_le_div_of_nonneg_right hloss hn.le
  calc
    energy Q x - normSq (Q *ᵥ x) / Fintype.card ι ≤
        energy Q x - (mu * energy Q x) / Fintype.card ι :=
      sub_le_sub_left hdiv _
    _ = (1 - mu / Fintype.card ι) * energy Q x := by ring

theorem rcd_expected_energy_geometric
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (mu : ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1)
    (hmun : mu ≤ Fintype.card ι)
    (hQsq : QuadraticLE (mu • Q) (Q * Q)) :
    ∀ t x, rcdExpectedEnergy Q t x ≤
      (1 - mu / Fintype.card ι) ^ t * energy Q x := by
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  have hq : 0 ≤ 1 - mu / Fintype.card ι := by
    exact sub_nonneg.mpr ((div_le_one hn).2 hmun)
  exact finiteMarkovAverage_geometric (rcdUpdate Q) (energy Q)
    (1 - mu / Fintype.card ι) hq
    (rcd_one_step_contraction_from_sq Q mu hQ hdiag hQsq)

/-- End-to-end RCD upper bound after the work-equivalent `nK` updates,
derived only from unit diagonal, symmetry, and `Q ⪰ μI`. -/
theorem rcd_expected_energy_nK_upper
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) (mu : ℝ) (K : ℕ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1)
    (hmu : 0 < mu) (hmun : mu ≤ Fintype.card ι)
    (hRayleigh : QuadraticLE (mu • (1 : Matrix ι ι ℝ)) Q) :
    ∀ x, rcdExpectedEnergy Q (Fintype.card ι * K) x ≤
      Real.exp (-mu * K) * energy Q x := by
  intro x
  have hQsq := matrix_sq_ge_mu_matrix Q mu hQ hmu hRayleigh
  have hgeom := rcd_expected_energy_geometric Q mu hQ hdiag hmun hQsq
    (Fintype.card ι * K) x
  have hscalar :
      (1 - mu / Fintype.card ι) ^ (Fintype.card ι * K) ≤
        Real.exp (-mu * K) := by
    exact rcd_exponential_upper_scalar (n := Fintype.card ι) (K := K)
      (Fintype.card_pos) hmun
  have henergy : 0 ≤ energy Q x := by
    have h := hRayleigh x
    have hleft : 0 ≤ x ⬝ᵥ ((mu • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      change 0 ≤ mu * (x ⬝ᵥ x)
      exact mul_nonneg hmu.le (by
        simpa using dotProduct_star_self_nonneg x)
    exact le_trans hleft h
  exact hgeom.trans (mul_le_mul_of_nonneg_right hscalar henergy)

/-! ## Exact equicorrelation moment recursion -/

/-- Local equicorrelation matrix used by the RCD lower construction. -/
def rcdEquiQ {ι : Type*} [DecidableEq ι] (mu : ℝ) : Matrix ι ι ℝ :=
  fun i j => mu * (if i = j then 1 else 0) + (1 - mu)

theorem rcdEquiQ_symmetric
    {ι : Type*} [DecidableEq ι] (mu : ℝ) :
    (rcdEquiQ (ι := ι) mu)ᵀ = rcdEquiQ mu := by
  ext i j
  simp only [Matrix.transpose_apply, rcdEquiQ]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

@[simp] theorem rcdEquiQ_diag
    {ι : Type*} [DecidableEq ι] (mu : ℝ) (i : ι) :
    rcdEquiQ mu i i = 1 := by
  simp [rcdEquiQ]

theorem rcdEquiQ_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (x : ι → ℝ) (i : ι) :
    (rcdEquiQ mu *ᵥ x) i = mu * x i + (1 - mu) * vecSum x := by
  classical
  simp only [Matrix.mulVec, dotProduct, rcdEquiQ, vecSum]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp [← Finset.mul_sum]

theorem vecSum_update
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (y : ℝ) :
    vecSum (Function.update x i y) = vecSum x - x i + y := by
  unfold vecSum
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  ring

theorem normSq_update
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (y : ℝ) :
    normSq (Function.update x i y) = normSq x - (x i) ^ 2 + y ^ 2 := by
  have hfun :
      (fun j => (Function.update x i y j) ^ 2) =
        Function.update (fun j => (x j) ^ 2) i (y ^ 2) := by
    funext j
    by_cases hji : j = i <;> simp [hji]
  unfold normSq
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2)
    (Finset.mem_univ i)]
  ring

theorem rcdEqui_update_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (i : ι) (x : ι → ℝ) :
    rcdUpdate (rcdEquiQ mu) i x =
      Function.update x i (-(1 - mu) * (vecSum x - x i)) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [rcdUpdate, basisVec, rcdEquiQ_mulVec]
    ring
  · simp [rcdUpdate, basisVec, hji]

theorem rcdEqui_update_normSq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (i : ι) (x : ι → ℝ) :
    normSq (rcdUpdate (rcdEquiQ mu) i x) =
      normSq x - (x i) ^ 2 +
        (1 - mu) ^ 2 * (vecSum x - x i) ^ 2 := by
  rw [rcdEqui_update_eq, normSq_update]
  ring

theorem rcdEqui_update_vecSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (i : ι) (x : ι → ℝ) :
    vecSum (rcdUpdate (rcdEquiQ mu) i x) =
      mu * (vecSum x - x i) := by
  rw [rcdEqui_update_eq, vecSum_update]
  ring

def rcdMomentVector {ι : Type*} [Fintype ι]
    (x : ι → ℝ) : Fin 2 → ℝ :=
  ![normSq x, (vecSum x) ^ 2]

theorem rcdEqui_one_step_moments
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : ℝ) (x : ι → ℝ) :
    (fun k => finiteUniformAverage
      (fun i => rcdMomentVector (rcdUpdate (rcdEquiQ mu) i x) k)) =
      rcdMomentMatrix mu (1 / Fintype.card ι) *ᵥ rcdMomentVector x := by
  funext k
  fin_cases k
  · change finiteUniformAverage
        (fun i => normSq (rcdUpdate (rcdEquiQ mu) i x)) =
        (rcdMomentMatrix mu (1 / Fintype.card ι) *ᵥ rcdMomentVector x) 0
    rw [show finiteUniformAverage
        (fun i => normSq (rcdUpdate (rcdEquiQ mu) i x)) =
        finiteUniformAverage
          (fun i => normSq x - (x i) ^ 2 +
            (1 - mu) ^ 2 * (vecSum x - x i) ^ 2) by
      congr 1
      funext i
      exact rcdEqui_update_normSq mu i x]
    unfold finiteUniformAverage
    rw [equicorrelation_norm_moment_sum mu x]
    simp [rcdMomentMatrix, rcdMomentVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  · change finiteUniformAverage
        (fun i => (vecSum (rcdUpdate (rcdEquiQ mu) i x)) ^ 2) =
        (rcdMomentMatrix mu (1 / Fintype.card ι) *ᵥ rcdMomentVector x) 1
    rw [show finiteUniformAverage
        (fun i => (vecSum (rcdUpdate (rcdEquiQ mu) i x)) ^ 2) =
        finiteUniformAverage
          (fun i => (mu * (vecSum x - x i)) ^ 2) by
      congr 1
      funext i
      rw [rcdEqui_update_vecSum]]
    unfold finiteUniformAverage
    rw [equicorrelation_sum_moment_sum mu x]
    simp [rcdMomentMatrix, rcdMomentVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp [hn]

theorem finiteUniformAverage_mulVec
    {ι m : Type*} [Fintype ι] [Fintype m]
    (A : Matrix m m ℝ) (v : ι → m → ℝ) (k : m) :
    finiteUniformAverage (fun i => (A *ᵥ v i) k) =
      (A *ᵥ fun j => finiteUniformAverage (fun i => v i j)) k := by
  classical
  change (∑ i, ∑ j, A k j * v i j) / Fintype.card ι =
    ∑ j, A k j * ((∑ i, v i j) / Fintype.card ι)
  conv_lhs =>
    rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

def rcdFiniteMoments
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : ℝ) (t : ℕ) (x : ι → ℝ) : Fin 2 → ℝ :=
  fun k => finiteMarkovAverage (rcdUpdate (rcdEquiQ mu)) t
    (fun y => rcdMomentVector y k) x

/-- The exact moment recursion after every finite number of independent RCD
updates. -/
theorem rcdFiniteMoments_eq_matrix_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : ℝ) : ∀ t (x : ι → ℝ),
    rcdFiniteMoments mu t x =
      (rcdMomentMatrix mu (1 / Fintype.card ι)) ^ t *ᵥ
        rcdMomentVector x := by
  intro t
  induction t with
  | zero =>
      intro x
      funext k
      simp [rcdFiniteMoments]
  | succ t ih =>
      intro x
      let M := rcdMomentMatrix mu (1 / Fintype.card ι)
      funext k
      change finiteUniformAverage
        (fun i => rcdFiniteMoments mu t
          (rcdUpdate (rcdEquiQ mu) i x) k) = _
      simp_rw [ih]
      rw [finiteUniformAverage_mulVec]
      rw [show (fun j => finiteUniformAverage
          (fun i => rcdMomentVector
            (rcdUpdate (rcdEquiQ mu) i x) j)) =
          M *ᵥ rcdMomentVector x by
        exact rcdEqui_one_step_moments mu x]
      rw [Matrix.mulVec_mulVec, pow_succ]

/-! ## Explicit eigenvalues and the slow first-order expansion -/

def rcdTrace (mu eps : ℝ) : ℝ :=
  1 + mu ^ 2 - mu * (2 + mu) * eps

def rcdDet (mu eps : ℝ) : ℝ :=
  mu ^ 2 * (1 - 2 * eps) * (1 - eps)

def rcdDiscriminant (mu eps : ℝ) : ℝ :=
  rcdTrace mu eps ^ 2 - 4 * rcdDet mu eps

def rcdSlowEigenvalue (mu eps : ℝ) : ℝ :=
  (rcdTrace mu eps + Real.sqrt (rcdDiscriminant mu eps)) / 2

def rcdFastEigenvalue (mu eps : ℝ) : ℝ :=
  (rcdTrace mu eps - Real.sqrt (rcdDiscriminant mu eps)) / 2

theorem rcdMomentMatrix_trace (mu eps : ℝ) :
    rcdMomentMatrix mu eps 0 0 + rcdMomentMatrix mu eps 1 1 =
      rcdTrace mu eps := by
  simp [rcdMomentMatrix, rcdTrace]
  ring

theorem rcdMomentMatrix_det (mu eps : ℝ) :
    rcdMomentMatrix mu eps 0 0 * rcdMomentMatrix mu eps 1 1 -
      rcdMomentMatrix mu eps 0 1 * rcdMomentMatrix mu eps 1 0 =
      rcdDet mu eps := by
  simp [rcdMomentMatrix, rcdDet]
  ring

theorem rcdDiscriminant_alt (mu eps : ℝ) :
    rcdDiscriminant mu eps =
      (rcdMomentMatrix mu eps 0 0 - rcdMomentMatrix mu eps 1 1) ^ 2 +
        4 * rcdMomentMatrix mu eps 0 1 * rcdMomentMatrix mu eps 1 0 := by
  rw [rcdDiscriminant, ← rcdMomentMatrix_trace,
    ← rcdMomentMatrix_det]
  ring

theorem rcdDiscriminant_nonneg
    {mu eps : ℝ} (heps0 : 0 ≤ eps) (heps2 : eps ≤ 1 / 2) :
    0 ≤ rcdDiscriminant mu eps := by
  rw [rcdDiscriminant_alt]
  have hb : 0 ≤ rcdMomentMatrix mu eps 0 1 := by
    change 0 ≤ (1 - mu) ^ 2 * (1 - 2 * eps)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hc : 0 ≤ rcdMomentMatrix mu eps 1 0 := by
    change 0 ≤ mu ^ 2 * eps
    exact mul_nonneg (sq_nonneg _) heps0
  positivity

theorem rcd_eigenvalue_sum (mu eps : ℝ) :
    rcdSlowEigenvalue mu eps + rcdFastEigenvalue mu eps =
      rcdTrace mu eps := by
  simp [rcdSlowEigenvalue, rcdFastEigenvalue]
  ring

theorem rcd_eigenvalue_diff (mu eps : ℝ) :
    rcdSlowEigenvalue mu eps - rcdFastEigenvalue mu eps =
      Real.sqrt (rcdDiscriminant mu eps) := by
  simp [rcdSlowEigenvalue, rcdFastEigenvalue]
  ring

theorem rcd_eigenvalue_product
    {mu eps : ℝ} (hdisc : 0 ≤ rcdDiscriminant mu eps) :
    rcdSlowEigenvalue mu eps * rcdFastEigenvalue mu eps =
      rcdDet mu eps := by
  unfold rcdSlowEigenvalue rcdFastEigenvalue
  field_simp
  calc
    (rcdTrace mu eps + √(rcdDiscriminant mu eps)) *
        (rcdTrace mu eps - √(rcdDiscriminant mu eps)) =
        rcdTrace mu eps ^ 2 - √(rcdDiscriminant mu eps) ^ 2 := by ring
    _ = rcdTrace mu eps ^ 2 - rcdDiscriminant mu eps := by
      rw [Real.sq_sqrt hdisc]
    _ = rcdDet mu eps * 4 := by
      rw [rcdDiscriminant]
      ring
    _ = 2 ^ 2 * rcdDet mu eps := by ring

theorem rcd_slow_characteristic
    {mu eps : ℝ} (hdisc : 0 ≤ rcdDiscriminant mu eps) :
    rcdSlowEigenvalue mu eps ^ 2 -
        rcdTrace mu eps * rcdSlowEigenvalue mu eps + rcdDet mu eps = 0 := by
  have hsum := rcd_eigenvalue_sum mu eps
  have hprod := rcd_eigenvalue_product hdisc
  rw [← hsum, ← hprod]
  ring

theorem rcd_fast_characteristic
    {mu eps : ℝ} (hdisc : 0 ≤ rcdDiscriminant mu eps) :
    rcdFastEigenvalue mu eps ^ 2 -
        rcdTrace mu eps * rcdFastEigenvalue mu eps + rcdDet mu eps = 0 := by
  have hsum := rcd_eigenvalue_sum mu eps
  have hprod := rcd_eigenvalue_product hdisc
  rw [← hsum, ← hprod]
  ring

theorem rcdDiscriminant_zero (mu : ℝ) :
    rcdDiscriminant mu 0 = (1 - mu ^ 2) ^ 2 := by
  simp [rcdDiscriminant, rcdTrace, rcdDet]
  ring

theorem rcdSlowEigenvalue_zero
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    rcdSlowEigenvalue mu 0 = 1 := by
  have hsq : Real.sqrt ((1 - mu ^ 2) ^ 2) = 1 - mu ^ 2 := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    have hfac : 0 ≤ (1 - mu) * (1 + mu) :=
      mul_nonneg (sub_nonneg.mpr hmu1) (by linarith)
    nlinarith
  simp [rcdSlowEigenvalue, rcdTrace, rcdDiscriminant_zero, hsq]

theorem rcdFastEigenvalue_zero
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    rcdFastEigenvalue mu 0 = mu ^ 2 := by
  have hsq : Real.sqrt ((1 - mu ^ 2) ^ 2) = 1 - mu ^ 2 := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    have hfac : 0 ≤ (1 - mu) * (1 + mu) :=
      mul_nonneg (sub_nonneg.mpr hmu1) (by linarith)
    nlinarith
  simp [rcdFastEigenvalue, rcdTrace, rcdDiscriminant_zero, hsq]

/-!
The imported theorem `slow_eigenvalue_first_order_coefficient` checks the
normalized perturbation coefficient `-2μ/(1+μ)`.  Turning that local datum
into the full `nK` spectral limit additionally requires a real-analysis
simple-eigenvalue perturbation theorem (or an explicit square-root derivative
argument) together with convergence of the varying spectral projections.
Those analytic steps are deliberately not asserted here.
-/

end

end MergedRpcdAudit
