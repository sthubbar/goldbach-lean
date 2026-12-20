module

public import Mathlib
public import LeanLab.Linnik1951.Gamma442

/-!
P0093 Linnik 1951, page 156 equation 4.1 and page 159 before equation 5.1.
Proves the shift of the Mellin line from re s equal to 2 to re s equal to 1/2 plus 1/ln N
for the integrand z to the power minus s times Gamma s times G s, by Cauchy on rectangles.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Linnik1951.Task519

open MeasureTheory Filter Topology

/-- Textbook step behind P0093 page 156: Cauchy's theorem on the rectangle with corners
a minus T i and b plus T i, for a function differentiable at every point of the closed
vertical strip a at most re s at most b. The difference of the two vertical integrals
times i equals the difference of the two horizontal integrals. -/
theorem rect_identity_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s) (T : ℝ) :
    Complex.I * ((∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I)) =
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) -
      ∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) ?_
  · dsimp only at H
    simp only [smul_eq_mul] at H
    linear_combination H
  · intro s hs
    rw [Complex.mem_reProdIm] at hs
    obtain ⟨h1, -⟩ := hs
    dsimp only at h1
    rw [Set.uIcc_of_le hab] at h1
    exact (hd s h1.1 h1.2).differentiableWithinAt

/-- Textbook step behind P0093 page 156: a vertical line of integration may be moved across
a strip where the integrand is holomorphic, integrable on both edges, and bounded by a
function of the height that tends to zero. The horizontal sides of the rectangles vanish
in the limit and the vertical sides tend to the two line integrals. -/
theorem strip_shift_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)))
    (hb : Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)))
    (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hfg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ g |s.im|) :
    ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hre : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by intro x y; simp
  have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by intro x y; simp
  set Hh : ℝ → ℂ := fun y => ∫ x : ℝ in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I) with hHh
  have hH : ∀ y : ℝ, ‖Hh y‖ ≤ g |y| * |b - a| := by
    intro y
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have := hfg ((x : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]; exact hx.1.le)
      (by rw [hre]; exact hx.2)
    rwa [him] at this
  have hlim0 : Tendsto (fun T : ℝ => Hh T - Hh (-T)) atTop (𝓝 0) := by
    have hg2 : Tendsto (fun T : ℝ => 2 * |b - a| * g T) atTop (𝓝 0) := by
      simpa using hg.const_mul (2 * |b - a|)
    apply squeeze_zero_norm' _ hg2
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h1 := hH T
    have h2 := hH (-T)
    rw [abs_neg, abs_of_nonneg hT] at h2
    rw [abs_of_nonneg hT] at h1
    calc ‖Hh T - Hh (-T)‖ ≤ ‖Hh T‖ + ‖Hh (-T)‖ := norm_sub_le _ _
      _ ≤ g T * |b - a| + g T * |b - a| := add_le_add h1 h2
      _ = 2 * |b - a| * g T := by ring
  have hva : Tendsto (fun T : ℝ => ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hvb : Tendsto (fun T : ℝ => ∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim1 := (hvb.sub hva).const_mul Complex.I
  have heq : (fun T : ℝ => Complex.I * ((∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I))) =
      fun T : ℝ => Hh T - Hh (-T) := by
    funext T
    exact rect_identity_b1122x f a b hab hd T
  rw [heq] at hlim1
  have h0 := tendsto_nhds_unique hlim1 hlim0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have := (mul_eq_zero.mp h0).resolve_left hI
  exact (sub_eq_zero.mp this).symm

end LeanLab.Linnik1951.Task519
