module

public import Mathlib

/-!
# Zeros of the Riemann zeta function from the average number of Goldbach representations

G. Bhowmik, K. Halupczok, K. Matsumoto and Y. Suzuki, *Goldbach representations in arithmetic
progressions and zeros of Dirichlet L-functions*, Mathematika 65 (2019) 57-97, arXiv 1704.06103,
Theorem 1, part (2), in the case of modulus `q = 1`.

Write `G(n) = Σ_{m₁ + m₂ = n} Λ(m₁) Λ(m₂)`. Let `1/2 ≤ θ < 1` and suppose that
`Σ_{n ≤ N} G(n) = N²/2 + O(N^{1+θ+ε})` for every `ε > 0`. Then every zero of `ζ` with positive
real part satisfies `1 - θ ≤ Re ρ ≤ θ`. The paper states the upper bound, `B ≤ θ` for the
supremum `B` of the real parts of the nontrivial zeros; the lower bound is its mirror image
under the functional equation.

For `q = 1` the paper's further assumptions hold trivially: there is only one character, so the
distinct zero conjecture is empty, and `χ(a) + χ(b) = 2` is not zero. The theorem therefore has
no hypothesis beyond the average asymptotic. The sum runs over integers `N ≥ 1`; for real
`x ≥ 1` and `N = ⌊x⌋` the two forms differ by at most `x`. The paper's statements for moduli
`q > 1` and its other theorems are not formalized. Binary Goldbach is open; nothing here claims
it. Lean names keep the namespaces of the lab where the proofs were written.

A Lean proof of the Riemann hypothesis, released by L. Alpöge on 2026-11-20 and endorsed by the
Lean FRO and Mathlib Initiative, implies the conclusion here without the average asymptotic.
This entry does not use it; it formalizes the 2019 implication from the average asymptotic to
the zero strip.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.GoldbachAverage

/-- `G(n) = ∑_{m₁ + m₂ = n} Λ(m₁) Λ(m₂)`; `Λ 0 = 0`, so the ends of the antidiagonal add 0. -/
def G (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, Λ p.1 * Λ p.2

end LeanLab.GoldbachAverage

namespace LeanLab.GoldbachAverage.Converse

/-- `Σ_{n ≤ N} G(n) = N²/2 + O(N^{1+θ+ε})` for every `ε > 0`. -/
def AvgTheta (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ n ∈ range (N + 1), G n - (N : ℝ) ^ 2 / 2| ≤ K * (N : ℝ) ^ (1 + θ + ε)

/-- Bhowmik, Halupczok, Matsumoto and Suzuki, Theorem 1 (2), for modulus one: if
`1/2 ≤ θ < 1` and `Σ_{n ≤ N} G(n) = N²/2 + O(N^{1+θ+ε})` for every `ε > 0`, then every zero of
`ζ` with `Re ρ > 0` has `1 - θ ≤ Re ρ ≤ θ`. -/
theorem zeros_in_strip_of_avgTheta {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) (H : AvgTheta θ)
    {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) : 1 - θ ≤ ρ.re ∧ ρ.re ≤ θ := by
  sorry

end LeanLab.GoldbachAverage.Converse
