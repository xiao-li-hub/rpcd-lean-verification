import Mathlib
import MergedRpcdAudit.UpperBoundAlgebra

/-!
# Exact RCD energy and two-moment algebra
-/

namespace MergedRpcdAudit

open Matrix BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basisVec (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

theorem basisVec_dot (i : ι) (x : ι → ℝ) :
    basisVec i ⬝ᵥ x = x i := by
  classical
  simp [basisVec, dotProduct]

theorem basisVec_quadratic (Q : Matrix ι ι ℝ) (i : ι) :
    basisVec i ⬝ᵥ (Q *ᵥ basisVec i) = Q i i := by
  classical
  simp [basisVec, dotProduct, Matrix.mulVec]

theorem rank_one_energy_drop
    (Q : Matrix ι ι ℝ) (x e : ι → ℝ)
    (hQ : Qᵀ = Q) (he : e ⬝ᵥ (Q *ᵥ e) = 1) :
    let g := e ⬝ᵥ (Q *ᵥ x)
    energy Q (x - g • e) = energy Q x - g ^ 2 := by
  let g := e ⬝ᵥ (Q *ᵥ x)
  have hcross : e ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ e) := by
    simpa [hQ] using Matrix.dotProduct_transpose_mulVec Q e x
  change energy Q (x - g • e) = energy Q x - g ^ 2
  unfold energy
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul]
  dsimp [g] at hcross ⊢
  rw [he, hcross]
  ring

def rcdUpdate (Q : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) : ι → ℝ :=
  x - (Q *ᵥ x) i • basisVec i

theorem rcd_energy_drop
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι)
    (hQ : Qᵀ = Q) (hdiag : Q i i = 1) :
    energy Q (rcdUpdate Q i x) =
      energy Q x - ((Q *ᵥ x) i) ^ 2 := by
  have he : basisVec i ⬝ᵥ (Q *ᵥ basisVec i) = 1 := by
    rw [basisVec_quadratic, hdiag]
  have h := rank_one_energy_drop Q x (basisVec i) hQ he
  simpa [rcdUpdate, basisVec_dot] using h

def vecSum (z : ι → ℝ) : ℝ := ∑ i, z i
def normSq (z : ι → ℝ) : ℝ := ∑ i, (z i) ^ 2

theorem sum_omit_component_sq (z : ι → ℝ) :
    ∑ i, (vecSum z - z i) ^ 2 =
      ((Fintype.card ι : ℝ) - 2) * (vecSum z) ^ 2 + normSq z := by
  classical
  let s := vecSum z
  calc
    ∑ i, (vecSum z - z i) ^ 2 =
        ∑ i, (s ^ 2 - 2 * s * z i + (z i) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [s]
          ring
    _ = (Fintype.card ι : ℝ) * s ^ 2 -
          2 * s * (∑ i, z i) + ∑ i, (z i) ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum]
    _ = ((Fintype.card ι : ℝ) - 2) * (vecSum z) ^ 2 + normSq z := by
          simp only [s, vecSum, normSq]
          ring

theorem equicorrelation_norm_moment_sum
    (mu : ℝ) (z : ι → ℝ) :
    let r := 1 - mu
    ∑ i, (normSq z - (z i) ^ 2 + r ^ 2 * (vecSum z - z i) ^ 2) =
      ((Fintype.card ι : ℝ) - mu * (2 - mu)) * normSq z +
        r ^ 2 * ((Fintype.card ι : ℝ) - 2) * (vecSum z) ^ 2 := by
  classical
  dsimp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_omit_component_sq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, normSq]
  ring

theorem equicorrelation_sum_moment_sum
    (mu : ℝ) (z : ι → ℝ) :
    ∑ i, (mu * (vecSum z - z i)) ^ 2 =
      mu ^ 2 * normSq z +
        mu ^ 2 * ((Fintype.card ι : ℝ) - 2) * (vecSum z) ^ 2 := by
  classical
  calc
    ∑ i, (mu * (vecSum z - z i)) ^ 2 =
        mu ^ 2 * ∑ i, (vecSum z - z i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      rw [sum_omit_component_sq]
      ring

/-- Kernel-checked RCD one-step expectation identity, expressed as an exact
finite uniform average. -/
theorem rcd_uniform_average_energy
    (Q : Matrix ι ι ℝ) (x : ι → ℝ)
    (hQ : Qᵀ = Q) (hdiag : ∀ i, Q i i = 1) :
    ∑ i, energy Q (rcdUpdate Q i x) =
      (Fintype.card ι : ℝ) * energy Q x - normSq (Q *ᵥ x) := by
  classical
  simp_rw [rcd_energy_drop Q x _ hQ (hdiag _)]
  rw [Finset.sum_sub_distrib]
  simp [normSq]

end

end MergedRpcdAudit
