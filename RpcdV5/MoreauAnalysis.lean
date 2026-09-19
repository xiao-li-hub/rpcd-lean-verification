import RpcdV5.Moreau

/-! Bridges from the usual convexity definition to the first-order model. -/

open scoped BigOperators RealInnerProductSpace
open Set

namespace RpcdV5

noncomputable section

theorem convex_first_order {n} {f : Space n → ℝ} {g : Space n → Space n}
    (hg : ∀ x, HasGradientAt f (g x) x) (hc : ConvexOn ℝ Set.univ f)
    (x y : Space n) : f x + ⟪g x, y - x⟫ ≤ f y := by
  let p : ℝ → Space n := fun t => x + t • (y - x)
  have hp : HasDerivAt p (y - x) 0 := by
    simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hd : HasDerivAt (fun t => f (p t)) ⟪g x, y - x⟫ 0 := by
    have hx : HasFDerivAt f (InnerProductSpace.toDual ℝ (Space n) (g x)) (p 0) := by
      simpa [p] using (hg x).hasFDerivAt
    convert! hx.comp_hasDerivAt 0 hp using 1
  have hline : ConvexOn ℝ Set.univ (fun t => f (p t)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ r s hr hs hrs
    have hv : p (r * a + s * b) = r • p a + s • p b := by
      dsimp [p]
      calc
        x + (r * a + s * b) • (y - x) = (r + s) • x + (r * a + s * b) • (y - x) := by rw [hrs, one_smul]
        _ = _ := by module
    have hh := hc.2 (Set.mem_univ (p a)) (Set.mem_univ (p b)) hr hs hrs
    simpa only [smul_eq_mul, hv] using hh
  have hs := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num) hd
  have hs' : ⟪g x, y - x⟫ ≤ f y - f x := by simpa [slope, p] using hs
  linarith

theorem weakly_convex_first_order {n} {f : Space n → ℝ} {g : Space n → Space n}
    (hg : ∀ x, HasGradientAt f (g x) x) (γ : ℝ)
    (hc : ConvexOn ℝ Set.univ (fun x => f x + γ / 2 * ‖x‖^2))
    (x y : Space n) : f x + ⟪g x, y - x⟫ + (-γ) / 2 * ‖y - x‖^2 ≤ f y := by
  let F : Space n → ℝ := fun z => f z + γ / 2 * ‖z‖^2
  have hF : ∀ z, HasGradientAt F (g z + γ • z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hn := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_mul (γ / 2)
    have hh := (hg z).hasFDerivAt.add hn
    convert! hh using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  have hl := convex_first_order hF hc x y
  have hn := norm_sub_sq_real y x
  have hi : ⟪x, y - x⟫ = ⟪y, x⟫ - ‖x‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  dsimp [F] at hl
  rw [inner_add_left, real_inner_smul_left, hi] at hl
  nlinarith [congrArg (fun a : ℝ => γ * a) hn]

theorem model_of_weakly_convex {n} {f : Space n → ℝ} {g : Space n → Space n}
    (hg : ∀ x, HasGradientAt f (g x) x) (γ : ℝ)
    (hc : ConvexOn ℝ Set.univ (fun x => f x + γ / 2 * ‖x‖^2))
    (hu : ∀ x i t, f (coordAdd x i t) ≤ f x + t * g x i + (1 / 2 : ℝ) * t^2) :
    Model f g (-γ) :=
  ⟨hg, weakly_convex_first_order hg γ hc, hu⟩

end
end RpcdV5
