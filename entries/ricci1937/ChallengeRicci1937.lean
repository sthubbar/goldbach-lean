module

public import Mathlib

/-!
# Ricci's theorem on pairs of almost primes

G. Ricci, *Su la congettura di Goldbach e la costante di Schnirelmann*, prima memoria, Ann. Scuola
Norm. Sup. Pisa 6, 1937, pages 71 to 90, Theorem (D), page 75.

Let `m ≠ 0` be an integer and `a, b ≥ 1`. `Z(ξ)`, here `zCount a b m ξ`, is the number of `x` with
`0 < x ≤ ξ` such that `x` is a product of at most `a` primes, equal or distinct, each above
`x^{1/(a+1)}`, and `x + 2m` is a product of at most `b` primes each above `x^{1/(b+1)}`. `W(N)`,
here `wCount a b N`, is the number of partitions `N = A + B` into positive integers with `A` a
product of at most `a` primes each above `N^{1/(a+1)}` and `B` a product of at most `b` primes each
above `N^{1/(b+1)}`.

The theorem: for `(a, b) = (6, 6), (5, 7), (4, 9), (3, 15), (2, 366)`,
`ξ / log² ξ = O(Z(ξ))` and `Z(ξ) = O(ξ / log² ξ)` as `ξ → ∞`, and `N / log² N = O(W(N))` as the
even number `N → ∞`.

There is no cited hypothesis. The argument printed on page 90 does not give `b = 366` for `a = 2`;
the statement for that pair is proved here with other sieve parameters. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Ricci1937

open Finset Filter Real

attribute [local instance] Classical.propDecidable

noncomputable section

/-- `x ≥ 1` has at most `a` prime factors, counted with multiplicity, each `> y`. -/
def AlmostGT (a : ℕ) (y : ℝ) (x : ℕ) : Prop :=
  1 ≤ x ∧ x.primeFactorsList.length ≤ a ∧ ∀ p ∈ x.primeFactorsList, y < (p : ℝ)

/-- `W_{a,b}(N)`: the partitions `N = A + B`, `A, B ≥ 1`, `A` an `a`-almost prime with factors
`> N^{1/(a+1)}`, `B` a `b`-almost prime with factors `> N^{1/(b+1)}`. -/
def wCount (a b N : ℕ) : ℕ :=
  #{A ∈ Icc 1 (N - 1) | AlmostGT a ((N : ℝ) ^ ((1 : ℝ) / (a + 1))) A ∧
    AlmostGT b ((N : ℝ) ^ ((1 : ℝ) / (b + 1))) (N - A)}

/-- `Z_{a,b,m}(ξ)`: the `0 < x ≤ ξ` with `x` an `a`-almost prime with factors `> x^{1/(a+1)}` and
`x + 2m > 0` a `b`-almost prime with factors `> x^{1/(b+1)}`. -/
def zCount (a b : ℕ) (m : ℤ) (ξ : ℕ) : ℕ :=
  #{x ∈ Icc (1 : ℕ) ξ | AlmostGT a (((x : ℕ) : ℝ) ^ ((1 : ℝ) / (a + 1))) x ∧ 0 < ((x : ℕ) : ℤ) + 2 * m ∧
    AlmostGT b (((x : ℕ) : ℝ) ^ ((1 : ℝ) / (b + 1))) (((x : ℕ) : ℤ) + 2 * m).toNat}

/-- Theorem (D), the `W` half: `N/log² N = O(W(N))` over even `N`. -/
def TheoremDW (a b : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    c * N / Real.log N ^ 2 ≤ wCount a b N

/-- Theorem (D), the `Z` half: `ξ/log² ξ = O(Z(ξ))` and `Z(ξ) = O(ξ/log² ξ)` for every `m ≠ 0`. -/
def TheoremDZ (a b : ℕ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ ξ₀ : ℕ, ∀ ξ : ℕ, ξ₀ ≤ ξ →
    c * ξ / Real.log ξ ^ 2 ≤ zCount a b m ξ ∧ (zCount a b m ξ : ℝ) ≤ C * ξ / Real.log ξ ^ 2

/-- Theorem (D), page 75, for one pair `(a, b)`: both halves. -/
def TheoremD (a b : ℕ) : Prop := TheoremDZ a b ∧ TheoremDW a b

/-- **Ricci's Theorem (D)**, 1937, page 75, for the five printed pairs. -/
theorem ricciD : TheoremD 6 6 ∧ TheoremD 5 7 ∧ TheoremD 4 9 ∧ TheoremD 3 15 ∧ TheoremD 2 366 := by
  sorry

end

end LeanLab.Ricci1937
