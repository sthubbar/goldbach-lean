module

public import Mathlib

/-!
# Challenge: Theorem 2.1 of Akeno 2026, the exponential sum estimate (2)

M. Akeno, *On the level of distribution of Goldbach primes and its applications*,
arXiv 2606.29559v1, Section 2, Theorem 2.1 on page 4, equation (2). Let `D ≤ X` and `ε > 0`,
let `w : ℝ → ℝ` be smooth and supported on `[0, 1]`, and let `α ∈ [0, 1]`, `q ≥ 1`,
`(q, a) = 1` and `|α - a/q| ≤ 1/q²`. Then
`Σ_{d∼D} Σ_{b ∈ ℤ/dℤ} |Σ_n Λ(n) e((α + b/d)n) w(n/X)|² ≪ X^{2+ε} (D/q + qD/X + D² X^{-1/3})`.

The `≪` is an explicit constant `C ≥ 0`, chosen after `ε` and `w` and uniform in `X`, `D`,
`α`, `a` and `q`. `d ∼ D` is `D < d ≤ 2D`; `n` runs over `0 ≤ n ≤ X`, which is the whole
sum since `Λ 0 = 0` and `w (n/X) = 0` for `n > X`. `X ≥ 1` and `D > 0` are implicit in the
paper. The definitions below restate those of `LeanLab/Akeno2026/Statements.lean` and
`LeanLab/Akeno2026/ExpSumPrinted.lean` word for word.
-/

@[expose] public section

namespace LeanLab.Akeno2026
open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt

attribute [local instance] Classical.propDecidable

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- The left side of (2): `Σ_{d∼D} Σ_{b ∈ ℤ/dℤ} |Σ_n Λ(n) e((α + b/d)n) w(n/X)|²`, with
`d ∼ D` meaning `D < d ≤ 2D`. Since `w` is supported on `[0,1]`, `n` runs over `0 ≤ n ≤ X`. -/
noncomputable def expSumLHS (w : ℝ → ℝ) (X D α : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, ∑ b ∈ Finset.range d,
    ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        (Λ n : ℂ) * e ((α + (b : ℝ) / d) * n) * (w ((n : ℝ) / X) : ℂ)‖ ^ 2

end LeanLab.Akeno2026

namespace LeanLab.Akeno2026
open Real
open scoped ContDiff

/-- The printed Theorem 2.1 estimate, equation (2) on page 4, with first term `D/q`. -/
def ExpSumBoundPrinted : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → Function.support w ⊆ Set.Icc 0 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X D α : ℝ, 1 ≤ X → 0 < D → D ≤ X → 0 ≤ α → α ≤ 1 →
      ∀ (a : ℤ) (q : ℕ), 1 ≤ q → Int.gcd a q = 1 → |α - a / q| ≤ 1 / (q : ℝ) ^ 2 →
        expSumLHS w X D α ≤
          C * X ^ (2 + ε) * (D / q + q * D / X + D ^ 2 * X ^ (-(1 : ℝ) / 3))

end LeanLab.Akeno2026

namespace LeanLab.Akeno2026.Decomp86
open Real Finset
open scoped ContDiff

/-- Theorem 2.1 of Akeno 2026, equation (2) on page 4, as printed. -/
theorem akeno_thm2_1_printed : ExpSumBoundPrinted := by
  sorry

end LeanLab.Akeno2026.Decomp86
