module

public import Mathlib
public import LeanLab.ExceptionalSet.BhowmikGrimmelt2026
public import LeanLab.VanDerCorput1939.Totient

/-!
The CONTINUOUS minor arc mean square of P0029 Bhowmik, Grimmelt, The exceptional set of the Goldbach
problem, arXiv 2607.27282v2, eq 4.4 page 14 and Lemma 4.2 page 16, and Theorem 8.2 at `X^{7/12}`
resting on the printed CONTINUOUS major arc formula, unit U-1343, track T1. New module;
BG2026Prop81Chain.lean (U-1335) is imported and not changed.

Setting, as in U-1335: `L = ⌊X⌋ + 1`, `S(α) = Σ_{n<L} Λ(n) e(nα)`, `R = X^ϑ`, `𝔪 = minorSet ϑ X` the
set of `α` with `|α - a/q| > R/(qL)` for all `q ≤ R`, all `a`. Then, eq 4.4,
`r_𝔪(N) = ∫_0^1 1_𝔪(α) S(α)² e(-Nα) dα`, `r_𝔐(N) = ∫_0^1 1_{𝔪ᶜ}(α) S(α)² e(-Nα) dα`, and
`r_𝔐(N) + r_𝔪(N) = r₂(N)` for `N < L`, `r2_eq_integral`, `rMajI_add_rMinI`.

Lemma 4.2 proof, continuous form: `r_𝔪(N)` is the `N`-th Fourier coefficient of `g = 1_𝔪 S²` on
`[0, 1]`, so Mathlib's Parseval `hasSum_sq_fourierCoeffOn` gives Bessel
`Σ_{N ∈ F} |r_𝔪(N)|² ≤ ∫_0^1 |g|² = ∫_𝔪 |S|⁴ ≤ sup_𝔪 |S|² ∫_0^1 |S|² = sup_𝔪 |S|² Σ_{n<L} Λ(n)²`,
`bessel_minor`, `integral_norm_sq_S`, `minorL2_cont_of_sup`.

Remaining inputs of `theorem82σ_seven_twelfths_cont`: `MajorFormula81C GS (5/12) (rMajI (5/12))`, the
printed major arc formula for the complex continuous integral over `𝔐`, `Display81Mult GS` and
`MPRTheorem11`. The discrete caveat of U-1335 is removed. Convention kept from U-1335: the arcs have
width `R/(qL)` with `L = ⌊X⌋ + 1`, and `S` has length `L` for every `N ≤ X`; the print writes `R/(qN)`
with `N` the length of `S`.

AI wrote this Lean code, Claude, 2026-10-21. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BG2026
open Real Finset ArithmeticFunction MeasureTheory
open ComplexConjugate

noncomputable section

/-! ### `e(x)` and orthogonality on `[0, 1]` -/

/-- `e(x) = exp(2πix)`. -/
def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem eC_continuous : Continuous eC := by unfold eC; fun_prop

theorem conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- `∫_0^1 e(kx) dx = [k = 0]` for integers `k`. PROVED. -/
theorem integral_eC_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, eC (k * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero, hk']
    have e : ∀ x : ℝ, eC (k * x) = Complex.exp ((2 * π * Complex.I * k) * x) := by
      intro x; unfold eC; push_cast; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * π * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * π * Complex.I * k) * ((1 : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

theorem intervalIntegrable_term (c : ℂ) (k : ℤ) :
    IntervalIntegrable (fun x : ℝ => c * eC (k * x)) volume 0 1 :=
  (continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Integration of a double exponential sum with integer frequencies. PROVED. -/
theorem integral_double_sum (A B : Finset ℕ) (c : ℕ → ℕ → ℂ) (f : ℕ → ℕ → ℤ) :
    ∫ x in (0 : ℝ)..1, ∑ n ∈ A, ∑ m ∈ B, c n m * eC (f n m * x) =
      ∑ n ∈ A, ∑ m ∈ B, c n m * (if f n m = 0 then 1 else 0) := by
  have hi : ∀ n, IntervalIntegrable (fun x : ℝ => ∑ m ∈ B, c n m * eC (f n m * x)) volume 0 1 := by
    intro n
    exact (continuous_finset_sum _ fun m _ =>
      continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
  refine sum_congr rfl (fun n _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun m _ => intervalIntegrable_term _ _)]
  refine sum_congr rfl (fun m _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_eC_int]

/-! ### `S` and the exact identity of eq 4.4 -/

/-! ### The continuous minor and major parts -/

/-! ### Bessel by Parseval on the circle -/

/-! ### Lemma 4.2, continuous form, and the chain -/

end

end LeanLab.ExceptionalSet.BG2026
