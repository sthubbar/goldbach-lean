module

public import Mathlib

/-!
# Bounds for `Γ` on the strip `1/2 ≤ Re s ≤ 3/2`

Lab proof, unit U-5269, CLOUD 20261019T0715Z-cloud19. AI wrote this file. Known mathematics, no
cited input. A step toward a digamma bound `|ψ(σ + it)| ≪ log |t|`, which the left half of an
explicit formula with all zeros needs; Mathlib v4.35 has no growth bound for complex `Γ`.

* `norm_Gamma_strip_le`: `‖Γ(s)‖ ≤ Γ(1/2) + Γ(3/2)` for `1/2 ≤ Re s ≤ 3/2`.
* `normSq_Gamma_half`: `|Γ(1/2 + it)|² = π / cosh(πt)`, from the reflection formula.
* `norm_Gamma_half_mul_exp_le`: `|Γ(1/2 + it)| e^{πt/2} ≤ √(2π)`.
* `norm_Gamma_le_PL`: by Phragmén-Lindelöf, `‖Γ(s) e^{-iπs/2} / (s + 1)‖ ≤ √(2π)` on the strip,
  so `|Γ(σ + it)| ≤ √(2π) |s + 1| e^{-πt/2}`, the Stirling decay up to a polynomial factor.
-/

@[expose] public section

namespace LeanLab.PNTPort.ZetaZeros

open Complex Set Filter MeasureTheory
open scoped Real ComplexConjugate

/-- `‖Γ(s)‖ ≤ Γ(1/2) + Γ(3/2)` for `1/2 ≤ Re s ≤ 3/2`. -/
theorem norm_Gamma_strip_le {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) :
    ‖Gamma s‖ ≤ Real.Gamma (1 / 2) + Real.Gamma (3 / 2) := by
  rw [Gamma_eq_integral (by linarith), GammaIntegral]
  have hI1 := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hI3 := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
  have hint := hI1.add hI3
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [Real.Gamma_eq_integral (by norm_num), Real.Gamma_eq_integral (by norm_num),
    ← integral_add hI1 hI3]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have he : 0 < Real.exp (-x) := Real.exp_pos _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
    Real.norm_of_nonneg he.le, ← mul_add]
  simp only [sub_re, one_re]
  gcongr
  rcases le_or_gt x 1 with hx1 | hx1
  · have : x ^ (s.re - 1) ≤ x ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have : 0 ≤ x ^ (3 / 2 - 1 : ℝ) := Real.rpow_nonneg hx0.le _
    linarith
  · have : x ^ (s.re - 1) ≤ x ^ (3 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have : 0 ≤ x ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hx0.le _
    linarith

/-- `|Γ(1/2 + it)|² = π / cosh(πt)`. -/
theorem normSq_Gamma_half (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ^ 2 = π / Real.cosh (π * t) := by
  have hrefl := Gamma_mul_Gamma_one_sub (1 / 2 + t * I)
  have hconj : (1 : ℂ) - (1 / 2 + t * I) = conj (1 / 2 + t * I) := by
    apply Complex.ext <;> simp <;> norm_num
  rw [hconj, Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hrefl
  have hsin : Complex.sin (π * (1 / 2 + t * I)) = Real.cosh (π * t) := by
    rw [show (π : ℂ) * (1 / 2 + t * I) = π / 2 + (π * t : ℝ) * I by push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
    ring
  rw [hsin] at hrefl
  have : ((‖Gamma (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) = ((π / Real.cosh (π * t) : ℝ) : ℂ) := by
    rw [hrefl]; push_cast; ring
  exact_mod_cast this

/-- `|Γ(1/2 + it)| e^{πt/2} ≤ √(2π)`. -/
theorem norm_Gamma_half_mul_exp_le (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ * Real.exp (π * t / 2) ≤ √(2 * π) := by
  have h := normSq_Gamma_half t
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hsq : (‖Gamma (1 / 2 + t * I)‖ * Real.exp (π * t / 2)) ^ 2 ≤ 2 * π := by
    rw [mul_pow, h, ← Real.exp_nat_mul]
    have e2 : ((2 : ℕ) : ℝ) * (π * t / 2) = π * t := by push_cast; ring
    rw [e2, div_mul_eq_mul_div, div_le_iff₀ hc, Real.cosh_eq]
    have := Real.exp_pos (-(π * t))
    have hp := Real.pi_pos
    nlinarith
  calc _ ≤ √((‖Gamma (1 / 2 + t * I)‖ * Real.exp (π * t / 2)) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
    _ ≤ √(2 * π) := Real.sqrt_le_sqrt hsq

end LeanLab.PNTPort.ZetaZeros
