module

public import LeanLab.Perelli1996.B.Sing

/-!
P0083 A. Perelli, "Goldbach numbers represented by polynomials", Rev. Mat. Iberoamericana 12
(1996), no. 2, 477-490. Read 2026-10-18 from the open EMS Press copy, doi 10.4171/RMI/205,
pages 477 and 478, formulas from the rendered page images.
AI-written Lean code, Claude, 2026-10-18. Checked only by the Lean kernel.
Binary Goldbach is OPEN. Theorem 1 and Corollary 1 are unconditional almost-all results.

Readings: `F ∈ ℤ[x]` with `deg F = k ≥ 1` and positive leading coefficient; `N` is a large
positive real, `L = log N`. The window `N^{1/k} ≤ n ≤ N^{1/k} + H` runs over natural numbers.
`R` and `𝔖` are applied to `F(n)` read as a natural number; in the window `F(n) > 0` for large
`N`. `≪_{A,ε,F}` becomes `∃ K N₀, ∀ N ≥ N₀`, uniform in `H`.
-/

@[expose] public section

namespace LeanLab.Perelli1996
open Finset Real Polynomial
open scoped ArithmeticFunction.vonMangoldt

attribute [local instance] Classical.propDecidable

noncomputable section

/-- `R(n) = ∑_{r + s = n} Λ(r) Λ(s)`, page 477. -/
def R (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, Λ p.1 * Λ p.2

/-- `𝔖(n) = ∏_{p ∤ n} (1 - 1/(p-1)²) ∏_{p | n} (1 + 1/(p-1))`, page 477, as one product over
all primes. -/
def Sing (n : ℕ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime},
    if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2

end

end LeanLab.Perelli1996
