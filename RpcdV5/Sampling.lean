import Mathlib

/-!
# Finite random sweeps and independent epochs

The sampling rule chooses a uniform element of the remaining finite set,
updates it, and removes it. All expectations are finite sums.
-/

namespace RpcdV5

open Finset BigOperators

noncomputable section

variable {ι X : Type*} [DecidableEq ι]

/-- Expected terminal observable under uniform sampling without replacement. -/
def sweepAverage (step : ι → X → X) (φ : X → ℝ) (S : Finset ι) (x : X) : ℝ :=
  if h : S.Nonempty then
    (S.card : ℝ)⁻¹ * ∑ i : S, sweepAverage step φ (S.erase i) (step i x)
  else φ x
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

@[simp] theorem sweepAverage_empty (step : ι → X → X) (φ : X → ℝ) (x : X) :
    sweepAverage step φ ∅ x = φ x := by
  rw [sweepAverage]
  simp

theorem sweepAverage_nonempty (step : ι → X → X) (φ : X → ℝ)
    (S : Finset ι) (hS : S.Nonempty) (x : X) :
    sweepAverage step φ S x =
      (S.card : ℝ)⁻¹ * ∑ i : S, sweepAverage step φ (S.erase i) (step i x) := by
  rw [sweepAverage, dif_pos hS]

theorem sweepAverage_mono (step : ι → X → X) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) (S : Finset ι) (x : X) :
    sweepAverage step φ S x ≤ sweepAverage step ψ S x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · rw [sweepAverage_nonempty step φ S hS,
        sweepAverage_nonempty step ψ S hS]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      exact ih (S.erase i) (Finset.erase_ssubset i.property) _
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simpa using h x

theorem sweepAverage_const (step : ι → X → X) (c : ℝ)
    (S : Finset ι) (x : X) : sweepAverage step (fun _ ↦ c) S x = c := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · rw [sweepAverage_nonempty step _ S hS]
      simp_rw [fun i : S ↦ ih (S.erase i) (Finset.erase_ssubset i.property)]
      have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
      simp [Fintype.card_coe, hcard]
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp

theorem sweepAverage_smul (step : ι → X → X) (c : ℝ) (φ : X → ℝ)
    (S : Finset ι) (x : X) :
    sweepAverage step (fun y ↦ c * φ y) S x = c * sweepAverage step φ S x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · rw [sweepAverage_nonempty step _ S hS,
        sweepAverage_nonempty step φ S hS]
      simp_rw [fun i : S ↦ ih (S.erase i) (Finset.erase_ssubset i.property)]
      rw [← Finset.mul_sum]
      ring
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp

theorem sweepAverage_singleton (step : ι → X → X) (φ : X → ℝ) (i : ι) (x : X) :
    sweepAverage step φ {i} x = φ (step i x) := by
  rw [sweepAverage_nonempty step φ {i} (by simp)]
  simp [Finset.sum_coe_sort]

theorem sweepAverage_pair (step : ι → X → X) (φ : X → ℝ)
    (a b : ι) (hab : a ≠ b) (x : X) :
    sweepAverage step φ {a, b} x =
      (φ (step b (step a x)) + φ (step a (step b x))) / 2 := by
  rw [sweepAverage_nonempty step φ {a,b} (by simp)]
  rw [Finset.sum_coe_sort {a,b}
    (fun i : ι ↦ sweepAverage step φ (({a,b} : Finset ι).erase i) (step i x))]
  simp [Finset.erase_insert_of_ne, hab, Ne.symm hab, sweepAverage_singleton]
  ring

theorem sweepAverage_triple (step : ι → X → X) (φ : X → ℝ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : X) :
    sweepAverage step φ {a,b,c} x =
      (φ (step c (step b (step a x))) + φ (step b (step c (step a x))) +
       φ (step c (step a (step b x))) + φ (step a (step c (step b x))) +
       φ (step b (step a (step c x))) + φ (step a (step b (step c x)))) / 6 := by
  rw [sweepAverage_nonempty step φ {a,b,c} (by simp)]
  rw [Finset.sum_coe_sort {a,b,c}
    (fun i : ι ↦ sweepAverage step φ (({a,b,c} : Finset ι).erase i) (step i x))]
  simp [Finset.erase_insert_of_ne, hab, hac, hbc, Ne.symm hab, Ne.symm hac,
    Ne.symm hbc, sweepAverage_pair]
  ring

/-- Expected objective decrease of one random sweep. -/
def sweepDecrease (step : ι → X → X) (f : X → ℝ) (S : Finset ι) (x : X) : ℝ :=
  f x - sweepAverage step f S x

/-- Probability of a complete order under the same uniform-remaining-coordinate rule. -/
def orderProbability (S : Finset ι) : List ι → ℝ
  | [] => if S = ∅ then 1 else 0
  | i :: l => if i ∈ S then (S.card : ℝ)⁻¹ * orderProbability (S.erase i) l else 0

/-- A valid complete sample updates every element of `S` exactly once. -/
def ValidOrder (S : Finset ι) : List ι → Prop
  | [] => S = ∅
  | i :: l => i ∈ S ∧ ValidOrder (S.erase i) l

theorem validOrder_spec {S : Finset ι} {l : List ι} (h : ValidOrder S l) :
    l.Nodup ∧ l.toFinset = S := by
  induction l generalizing S with
  | nil =>
    change S = ∅ at h
    subst S
    simp
  | cons i l ih =>
    rcases h with ⟨hi, ht⟩
    rcases ih ht with ⟨hnd, he⟩
    have hin : i ∉ l := by
      intro him
      have := List.mem_toFinset.mpr him
      rw [he] at this
      exact (Finset.mem_erase.mp this).1 rfl
    constructor
    · exact List.nodup_cons.mpr ⟨hin, hnd⟩
    · simpa [List.toFinset_cons, he] using Finset.insert_erase hi

theorem validOrder_of_spec {S : Finset ι} {l : List ι}
    (hnd : l.Nodup) (he : l.toFinset = S) : ValidOrder S l := by
  induction l generalizing S with
  | nil => simpa [ValidOrder] using he.symm
  | cons i l ih =>
    have hin : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    constructor
    · rw [← he]; simp
    · apply ih (List.nodup_cons.mp hnd).2
      rw [← he, List.toFinset_cons, Finset.erase_insert hin]

/-- Every complete permutation has probability exactly `1 / |S|!`.
Together with `validOrder_spec`, this identifies the sampler as uniform RPCD. -/
theorem orderProbability_uniform {S : Finset ι} {l : List ι} (h : ValidOrder S l) :
    orderProbability S l = ((S.card.factorial : ℕ) : ℝ)⁻¹ := by
  induction l generalizing S with
  | nil =>
    change S = ∅ at h
    subst S
    simp [orderProbability]
  | cons i l ih =>
    rcases h with ⟨hi, ht⟩
    rw [orderProbability, if_pos hi, ih ht]
    have hc := Finset.card_erase_add_one hi
    conv_rhs => rw [← hc, Nat.factorial_succ]
    simp only [Nat.cast_mul, mul_inv_rev, Nat.cast_add, Nat.cast_one]
    have hcr : ((S.erase i).card : ℝ) + 1 = S.card := by exact_mod_cast hc
    rw [hcr]
    ring

theorem orderProbability_zero_of_invalid {S : Finset ι} {l : List ι}
    (h : ¬ ValidOrder S l) : orderProbability S l = 0 := by
  induction l generalizing S with
  | nil => simpa [ValidOrder, orderProbability] using h
  | cons i l ih =>
    by_cases hi : i ∈ S
    · have ht : ¬ ValidOrder (S.erase i) l := fun ht ↦ h ⟨hi, ht⟩
      simp [orderProbability, hi, ih ht]
    · simp [orderProbability, hi]

/-- General comparison principle (Proposition 4.2 in the manuscript).
The transfer and balance conditions are the proposition's stated hypotheses. -/
theorem random_sweep_comparison (step : ι → X → X) (f : X → ℝ)
    (G : Finset ι → X → ℝ) (η : Finset ι → X → ι → ℝ) (a : ℝ)
    (ha : 0 < a) (hempty : ∀ x, G ∅ x = 0)
    (htransfer : ∀ (S : Finset ι) x (i : S),
      G S x - a * (f x - f (step i x)) + η S x i ≤ G (S.erase i) (step i x))
    (hbalance : ∀ (S : Finset ι) x, 0 ≤ ∑ i : S, η S x i)
    (S : Finset ι) (x : X) :
    G S x / a ≤ sweepDecrease step f S x := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      have hterm (i : S) :
          G S x / a + η S x i / a ≤
            f x - sweepAverage step f (S.erase i) (step i x) := by
        have hi := ih (S.erase i) (Finset.erase_ssubset i.property) (step i x)
        have ht := htransfer S x i
        dsimp [sweepDecrease] at hi
        have hmul := (div_le_iff₀ ha).mp hi
        rw [← add_div]
        apply (div_le_iff₀ ha).mpr
        nlinarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm i)
      have hbal := div_nonneg (hbalance S x) ha.le
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, ← Finset.sum_div] at hsum
      unfold sweepDecrease
      rw [sweepAverage_nonempty step f S hS]
      have ht : (S.card : ℝ) * (G S x / a) ≤
          (S.card : ℝ) * f x - ∑ i : S, sweepAverage step f (S.erase i) (step i x) := by
        linarith
      calc
        G S x / a = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (G S x / a)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard), one_mul]
        _ ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * f x -
              ∑ i : S, sweepAverage step f (S.erase i) (step i x)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard), one_mul]
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp [sweepDecrease, hempty]

/-- Nested finite expectation over independently resampled epochs. -/
def epochAverage (step : ι → X → X) (S : Finset ι) (φ : X → ℝ) : ℕ → X → ℝ
  | 0, x => φ x
  | K + 1, x => sweepAverage step (epochAverage step S φ K) S x

theorem epochAverage_geometric (step : ι → X → X) (S : Finset ι)
    (φ : X → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hone : ∀ x, sweepAverage step φ S x ≤ q * φ x) :
    ∀ K x, epochAverage step S φ K x ≤ q ^ K * φ x := by
  intro K
  induction K with
  | zero => intro x; simp [epochAverage]
  | succ K ih =>
    intro x
    calc
      epochAverage step S φ (K + 1) x =
          sweepAverage step (epochAverage step S φ K) S x := rfl
      _ ≤ sweepAverage step (fun y ↦ q ^ K * φ y) S x :=
        sweepAverage_mono step ih S x
      _ = q ^ K * sweepAverage step φ S x := sweepAverage_smul step _ _ _ _
      _ ≤ q ^ K * (q * φ x) := mul_le_mul_of_nonneg_left (hone x) (pow_nonneg hq K)
      _ = q ^ (K + 1) * φ x := by rw [pow_succ]; ring

end
end RpcdV5
