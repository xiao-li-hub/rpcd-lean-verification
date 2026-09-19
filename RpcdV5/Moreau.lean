import Mathlib

/-!
# The analytic ingredient for the v5 random-sweep theorem

The objective and gradient are genuine functions on Euclidean space.  The model
records the Fréchet derivative, the coordinate upper model, and the first-order
lower model.  The latter allows a negative parameter, covering weak convexity.
The restricted proximal point is an actual attained minimum; no envelope
transfer or proximal optimality condition is assumed.
-/

open scoped BigOperators RealInnerProductSpace
open Set Filter

namespace RpcdV5

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordAdd {n : ℕ} (x : Space n) (i : Fin n) (t : ℝ) : Space n :=
  x + EuclideanSpace.single i t

def step {n : ℕ} (g : Space n → Space n) (i : Fin n) (x : Space n) : Space n :=
  coordAdd x i (-(g x i))

structure Model {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n) (μ : ℝ) : Prop where
  gradient : ∀ x, HasGradientAt f (g x) x
  lower : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y
  upper : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + (1 / 2 : ℝ) * t ^ 2

def feasible {n : ℕ} (S : Finset (Fin n)) (x : Space n) : Set (Space n) :=
  {z | ∀ i, i ∉ S → z i = x i}

def regularized {n : ℕ} (f : Space n → ℝ) (τ : ℝ) (x z : Space n) : ℝ :=
  f z + τ / 2 * ‖z - x‖ ^ 2

theorem feasible_self {n} (S : Finset (Fin n)) (x : Space n) : x ∈ feasible S x :=
  fun _ _ => rfl

theorem feasible_closed {n} (S : Finset (Fin n)) (x : Space n) : IsClosed (feasible S x) := by
  change IsClosed {z : Space n | ∀ i, i ∉ S → z i = x i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (show Continuous (fun z : Space n => z i) by fun_prop) continuous_const

theorem Model.continuous {n} {f : Space n → ℝ} {g μ} (h : Model f g μ) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.gradient x).differentiableAt.continuousAt

theorem regularized_continuous {n} {f : Space n → ℝ} (hf : Continuous f)
    (τ : ℝ) (x : Space n) : Continuous (regularized f τ x) := by
  unfold regularized
  fun_prop

theorem Model.descent {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (x : Space n) (i : Fin n) : (g x i)^2 / 2 ≤ f x - f (step g i x) := by
  have hu := h.upper x i (-(g x i))
  change f (step g i x) ≤ _ at hu
  nlinarith

theorem norm_coordAdd_sq {n} (x : Space n) (i : Fin n) (t : ℝ) :
    ‖coordAdd x i t‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
  simp [coordAdd, norm_add_sq_real, EuclideanSpace.inner_single_right, Real.norm_eq_abs]
  ring

theorem coordAdd_sub {n} (z x : Space n) (i : Fin n) (t : ℝ) :
    coordAdd z i t - x = coordAdd (z - x) i t := by
  unfold coordAdd
  abel

theorem regularized_coordAdd_upper {n} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (τ : ℝ) (x z : Space n) (i : Fin n) (t : ℝ) :
    regularized f τ x (coordAdd z i t) ≤ regularized f τ x z +
      t * (g z i + τ * (z i - x i)) + (1 + τ) / 2 * t ^ 2 := by
  have hu := h.upper z i t
  unfold regularized
  rw [coordAdd_sub, norm_coordAdd_sq]
  simp only [PiLp.sub_apply]
  nlinarith

theorem regularized_lower_at_center {n} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (τ : ℝ) (x y : Space n) :
    f x + ⟪g x, y - x⟫ + (μ + τ) / 2 * ‖y - x‖ ^ 2 ≤ regularized f τ x y := by
  have hl := h.lower x y
  unfold regularized
  linarith

theorem exists_restricted_min {n} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (τ : ℝ) (hp : 0 < μ + τ)
    (S : Finset (Fin n)) (x : Space n) :
    ∃ z ∈ feasible S x, ∀ y ∈ feasible S x,
      regularized f τ x z ≤ regularized f τ x y := by
  let R : ℝ := 2 * ‖g x‖ / (μ + τ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have outside (y : Space n) (hy : y ∉ Metric.closedBall x R) :
      regularized f τ x x ≤ regularized f τ x y := by
    have hnorm : R < ‖y - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hprod : 2 * ‖g x‖ < ‖y - x‖ * (μ + τ) := (div_lt_iff₀ hp).mp hnorm
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm (g x) (y - x))
    have hl := regularized_lower_at_center h τ x y
    have hn := norm_nonneg (y - x)
    have hm := mul_nonneg (show 0 ≤ ‖y - x‖ * (μ + τ) - 2 * ‖g x‖ by linarith) hn
    simp only [regularized, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    unfold regularized at hl
    nlinarith
  apply (regularized_continuous h.continuous τ x).continuousOn.exists_isMinOn'
    (feasible_closed S x) (feasible_self S x)
  have hc : ∀ᶠ y in cocompact (Space n), y ∉ Metric.closedBall x R :=
    (isCompact_closedBall x R).compl_mem_cocompact
  exact Filter.eventually_inf_principal.mpr (hc.mono fun y hy _ => outside y hy)

open Classical in
noncomputable def prox {n} (f : Space n → ℝ) (τ : ℝ)
    (S : Finset (Fin n)) (x : Space n) : Space n :=
  if h : ∃ z ∈ feasible S x, ∀ y ∈ feasible S x,
      regularized f τ x z ≤ regularized f τ x y then Classical.choose h else x

noncomputable def envelope {n} (f : Space n → ℝ) (τ : ℝ)
    (S : Finset (Fin n)) (x : Space n) : ℝ := regularized f τ x (prox f τ S x)

noncomputable def gap {n} (f : Space n → ℝ) (τ : ℝ)
    (S : Finset (Fin n)) (x : Space n) : ℝ := f x - envelope f τ S x

theorem prox_spec {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n) :
    prox f τ S x ∈ feasible S x ∧ ∀ y ∈ feasible S x,
      envelope f τ S x ≤ regularized f τ x y := by
  have he := exists_restricted_min h τ hp S x
  simpa [prox, envelope, dif_pos he] using Classical.choose_spec he

theorem envelope_eq_sInf {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n) :
    envelope f τ S x = sInf ((regularized f τ x) '' feasible S x) := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨prox f τ S x, (prox_spec h τ hp S x).1, rfl⟩, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  exact (prox_spec h τ hp S x).2 y hy

theorem coordAdd_feasible {n} {S : Finset (Fin n)} {x z : Space n}
    (hz : z ∈ feasible S x) {i : Fin n} (hi : i ∈ S) (t : ℝ) :
    coordAdd z i t ∈ feasible S x := by
  intro j hj
  have hji : j ≠ i := by intro hji; subst j; exact hj hi
  simpa [coordAdd, PiLp.single_apply, hji] using hz j hj

theorem restricted_min_optimality {n} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (τ : ℝ) (ht : 0 ≤ τ)
    {S : Finset (Fin n)} {x z : Space n} (hz : z ∈ feasible S x)
    (hmin : ∀ y ∈ feasible S x, regularized f τ x z ≤ regularized f τ x y)
    {i : Fin n} (hi : i ∈ S) : g z i = τ * (x i - z i) := by
  let B := g z i + τ * (z i - x i)
  have hC : 0 < 1 + τ := by linarith
  have hall (t : ℝ) : 0 ≤ t * B + (1 + τ) / 2 * t ^ 2 := by
    have hm := hmin (coordAdd z i t) (coordAdd_feasible hz hi t)
    have hu := regularized_coordAdd_upper h τ x z i t
    dsimp [B]
    linarith
  have hb := hall (-B / (1 + τ))
  have hid : (-B / (1 + τ)) * B + (1 + τ) / 2 * (-B / (1 + τ)) ^ 2 =
      -(B ^ 2) / (2 * (1 + τ)) := by field_simp; ring
  rw [hid] at hb
  have hsq : B ^ 2 ≤ 0 := by
    have hd := (le_div_iff₀ (show 0 < 2 * (1 + τ) by positivity)).mp hb
    nlinarith
  have hB : B = 0 := by nlinarith [sq_nonneg B]
  dsimp [B] at hB
  linarith

theorem prox_optimality {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n)
    {i : Fin n} (hi : i ∈ S) : g (prox f τ S x) i = τ * (x i - prox f τ S x i) :=
  restricted_min_optimality h τ ht (prox_spec h τ hp S x).1
    (prox_spec h τ hp S x).2 hi

theorem restricted_min_growth {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) {S : Finset (Fin n)} {x z : Space n}
    (hz : z ∈ feasible S x)
    (hmin : ∀ y ∈ feasible S x, regularized f τ x z ≤ regularized f τ x y)
    {y : Space n} (hy : y ∈ feasible S x) :
    regularized f τ x z + (μ + τ) / 2 * ‖y - z‖ ^ 2 ≤ regularized f τ x y := by
  have hi : ⟪g z, y - z⟫ + τ * ⟪z - x, y - z⟫ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · rw [restricted_min_optimality h τ ht hz hmin hi]
      ring
    · rw [hy i hi, hz i hi]
      ring
  have hn : ‖y - x‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * ⟪z - x, y - z⟫ + ‖y - z‖ ^ 2 := by
    convert norm_add_sq_real (z - x) (y - z) using 1
    congr 1
    abel
  have hl := h.lower z y
  unfold regularized
  rw [hn]
  nlinarith

theorem restricted_min_unique {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ)
    {S : Finset (Fin n)} {x z y : Space n}
    (hz : z ∈ feasible S x) (hy : y ∈ feasible S x)
    (hzmin : ∀ w ∈ feasible S x, regularized f τ x z ≤ regularized f τ x w)
    (hymin : ∀ w ∈ feasible S x, regularized f τ x y ≤ regularized f τ x w) : z = y := by
  have hg := restricted_min_growth h τ ht hz hzmin hy
  have hr := hymin z hz
  have hn : ‖y - z‖ ^ 2 = 0 := by
    have hn0 := sq_nonneg ‖y - z‖
    nlinarith
  have hyz : y - z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  exact (sub_eq_zero.mp hyz).symm

theorem gap_nonneg {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n) :
    0 ≤ gap f τ S x := by
  have hm := (prox_spec h τ hp S x).2 x (feasible_self S x)
  simpa [gap, regularized] using sub_nonneg.mpr hm

theorem prox_empty {n} (f : Space n → ℝ) (τ : ℝ) (x : Space n) :
    prox f τ ∅ x = x := by
  unfold prox
  split_ifs with he
  · apply PiLp.ext
    intro i
    exact (Classical.choose_spec he).1 i (by simp)
  · rfl

@[simp] theorem gap_empty {n} (f : Space n → ℝ) (τ : ℝ) (x : Space n) :
    gap f τ ∅ x = 0 := by simp [gap, envelope, prox_empty, regularized]

theorem gradient_monotonicity {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (x z : Space n) : μ * ‖x - z‖ ^ 2 ≤ ⟪g x - g z, x - z⟫ := by
  have hl1 := h.lower x z
  have hl2 := h.lower z x
  rw [norm_sub_rev z x] at hl1
  have hi : ⟪g x, z - x⟫ = -⟪g x, x - z⟫ := by
    rw [← inner_neg_right]
    congr 1
    abel
  rw [hi] at hl1
  rw [inner_sub_left]
  linarith

theorem prox_inner {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n) :
    ⟪g (prox f τ S x), x - prox f τ S x⟫ = τ * ‖x - prox f τ S x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [prox_optimality h τ ht hp S x hi]
    ring
  · rw [(prox_spec h τ hp S x).1 i hi]
    ring

theorem prox_balance {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ) (S : Finset (Fin n)) (x : Space n) :
    (μ + τ) * ‖x - prox f τ S x‖ ^ 2 ≤ ⟪g x, x - prox f τ S x⟫ := by
  have hm := gradient_monotonicity h x (prox f τ S x)
  rw [inner_sub_left, prox_inner h τ ht hp S x] at hm
  linarith

noncomputable def remainder {n} (f : Space n → ℝ) (g : Space n → Space n)
    (τ : ℝ) (S : Finset (Fin n)) (x : Space n) (i : Fin n) : ℝ :=
  (τ + 1) * (g x i * (x i - prox f τ S x i) - (x i - prox f τ S x i)^2 / 2)

theorem remainder_sum_nonneg {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (ha : (1 / 2 : ℝ) ≤ μ + τ)
    (S : Finset (Fin n)) (x : Space n) : 0 ≤ ∑ i ∈ S, remainder f g τ S x i := by
  have hp : 0 < μ + τ := by linarith
  have hsum : (∑ i ∈ S, remainder f g τ S x i) =
      (τ + 1) * (⟪g x, x - prox f τ S x⟫ - ‖x - prox f τ S x‖ ^ 2 / 2) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ = ∑ i ∈ S, (τ + 1) * ((x i - prox f τ S x i) * g x i -
          (x i - prox f τ S x i)^2 / 2) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold remainder
        ring
      _ = _ := Finset.sum_subset (Finset.subset_univ S) (by
        intro i _ hi
        rw [(prox_spec h τ hp S x).1 i hi]
        ring)
  rw [hsum]
  apply mul_nonneg (by linarith)
  have hb := prox_balance h τ ht hp S x
  have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x - prox f τ S x‖)
  linarith

theorem transfer_point_feasible {n} {S : Finset (Fin n)} {x z : Space n}
    (hz : z ∈ feasible S x) (i : Fin n) (q : ℝ) :
    coordAdd z i (x i - z i - q) ∈ feasible (S.erase i) (coordAdd x i (-q)) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simp [coordAdd]
    ring
  · have hjS : j ∉ S := by simpa [Finset.mem_erase, hji] using hj
    simpa [coordAdd, PiLp.single_apply, hji] using hz j hjS

theorem transfer_point_norm {n} (x z : Space n) (i : Fin n) (q : ℝ) :
    ‖coordAdd z i (x i - z i - q) - coordAdd x i (-q)‖ ^ 2 =
      ‖z - x‖ ^ 2 - (x i - z i)^2 := by
  have hv : coordAdd z i (x i - z i - q) - coordAdd x i (-q) =
      coordAdd (z - x) i (x i - z i) := by
    apply PiLp.ext
    intro j
    by_cases hji : j = i
    · subst j; simp [coordAdd]; ring
    · simp [coordAdd, hji]
  rw [hv, norm_coordAdd_sq]
  simp only [PiLp.sub_apply]
  ring

theorem envelope_transfer {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ)
    (S : Finset (Fin n)) (x : Space n) {i : Fin n} (hi : i ∈ S) :
    envelope f τ (S.erase i) (step g i x) ≤ envelope f τ S x +
      (τ + 1) / 2 * (x i - prox f τ S x i)^2 -
      (τ + 1) * (x i - prox f τ S x i) * g x i + (g x i)^2 / 2 := by
  let z := prox f τ S x
  let w := coordAdd z i (x i - z i - g x i)
  have hw : w ∈ feasible (S.erase i) (step g i x) :=
    transfer_point_feasible (prox_spec h τ hp S x).1 i (g x i)
  have he := (prox_spec h τ hp (S.erase i) (step g i x)).2 w hw
  have hu := h.upper z i (x i - z i - g x i)
  have ho : g z i = τ * (x i - z i) := prox_optimality h τ ht hp S x hi
  rw [ho] at hu
  have hn := transfer_point_norm x z i (g x i)
  change ‖w - step g i x‖ ^ 2 = _ at hn
  unfold regularized at he
  rw [hn] at he
  change f w ≤ _ at hu
  change _ ≤ f z + τ / 2 * ‖z - x‖ ^ 2 + _ - _ + _
  nlinarith

theorem gap_transfer {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (τ : ℝ) (ht : 0 ≤ τ) (hp : 0 < μ + τ)
    (S : Finset (Fin n)) (x : Space n) {i : Fin n} (hi : i ∈ S) :
    gap f τ S x - 2 * (f x - f (step g i x)) + remainder f g τ S x i ≤
      gap f τ (S.erase i) (step g i x) := by
  have he := envelope_transfer h τ ht hp S x hi
  have hd := h.descent x i
  unfold gap remainder
  nlinarith

theorem Model.interpolation {n} {f : Space n → ℝ} {g μ} (h : Model f g μ)
    (x y : Space n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t • (y - x)) ≤ (1 - t) * f x + t * f y -
      μ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
  let w := x + t • (y - x)
  have hx : x - w = (-t) • (y - x) := by dsimp [w]; module
  have hy : y - w = (1 - t) • (y - x) := by dsimp [w]; module
  have hlx := h.lower w x
  have hly := h.lower w y
  rw [hx, inner_smul_right, norm_smul] at hlx
  rw [hy, inner_smul_right, norm_smul] at hly
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at hlx hly
  have ha := mul_le_mul_of_nonneg_left hlx (show 0 ≤ 1 - t by linarith)
  have hb := mul_le_mul_of_nonneg_left hly ht0
  dsimp [w] at ha hb
  nlinarith

theorem full_gap_strong_convexity {n} {f : Space n → ℝ} {g μ}
    (h : Model f g μ) (hm : 0 < μ) (τ : ℝ) (ht : 0 ≤ τ)
    (x xstar : Space n) :
    μ / (μ + τ) * (f x - f xstar) ≤ gap f τ Finset.univ x := by
  have hp : 0 < μ + τ := by linarith
  let t := μ / (μ + τ)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; exact (div_le_one hp).mpr (by linarith)
  let w := x + t • (xstar - x)
  have hfeas : w ∈ feasible Finset.univ x := by intro i hi; simp at hi
  have he := (prox_spec h τ hp Finset.univ x).2 w hfeas
  have hi := h.interpolation x xstar t ht0 ht1
  have hn : ‖w - x‖ ^ 2 = t^2 * ‖xstar - x‖ ^ 2 := by
    dsimp [w]
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  unfold regularized at he
  rw [hn] at he
  have htEq : (μ + τ) * t = μ := by dsimp [t]; field_simp
  have hzero : τ * t^2 - μ * t * (1 - t) = 0 := by nlinarith [congrArg (fun a : ℝ => a*t) htEq]
  change μ / (μ + τ) * (f x - f xstar) ≤ f x - envelope f τ Finset.univ x
  change f w ≤ _ at hi
  dsimp [t] at he hi hzero
  nlinarith

end
end RpcdV5
