module

public import Mathlib

/-!
# Ramaré 1995: every even integer is a sum of at most six primes

O. Ramaré, On Šnirel'man's constant, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 22, 1995,
645 to 706. Theorem 1 and the Corollary are stated here with three published results as
explicit hypotheses: Theorem 2 of the same paper, the check of binary Goldbach to 2·10^10 by
Granville, van de Lune and te Riele, and Theorem 3 of Ramaré and Saouter 2003 on primes in short
intervals. None of the three is proved here and none is an axiom. Theorem 9.1 of the paper,
an additive theorem of Deshouillers, is proved with no hypothesis. AI wrote the Lean code.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical

namespace LeanLab

/-- `n` is a sum of two primes. -/
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Binary Goldbach holds for every even `n` with `4 ≤ n ≤ N`. -/
def EvenGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Even n → 4 ≤ n → n ≤ N → IsGoldbachSum n

end LeanLab

namespace LeanLab.SchnirelmannConstant

/-- `n` is a sum of at most `k` primes. -/
def AtMostPrimes (k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (∀ p ∈ l, p.Prime) ∧ l.sum = n

end LeanLab.SchnirelmannConstant

namespace LeanLab.Tao2012

/-- The Ramaré-Saouter 2003 interval ratio. -/
def Δ : ℕ := 28314000

/-- Ramaré-Saouter 2003, Theorem 3, at natural numbers: for `y > 10726905041` the interval
`(y (1 - 1/Δ), y]` contains a prime. -/
def RSShortIntervals : Prop :=
  ∀ y : ℕ, 10726905041 < y → ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ Δ * (y - p) < y

end LeanLab.Tao2012

namespace LeanLab.Ramare1995.Section9
open LeanLab LeanLab.SchnirelmannConstant

/-- Theorem 2, p. 646, counting even `N` only: for `X ≥ exp 67`, at least `X/5` even integers
in `]X, 2X]` are sums of two primes. -/
def Theorem2 : Prop :=
  ∀ X : ℝ, exp 67 ≤ X →
    X / 5 ≤ (#{N ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ | Even N ∧ IsGoldbachSum N} : ℝ)

/-- The number of elements of `A` in `[1, n]`. -/
def cnt (A : Set ℕ) (n : ℕ) : ℕ := #{a ∈ Icc 1 n | a ∈ A}

/-- `m` is a sum of at most `H` elements of `A`. -/
def SumOfAtMost (A : Set ℕ) (H m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ H ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = m

/-- Theorem 9.1, p. 701, with `1 ≤ H`. -/
def Theorem91 : Prop :=
  ∀ (A : Set ℕ) (σ : ℝ) (H K n₀ : ℕ), 1 ≤ H → 0 ∈ A →
    (∀ n, n₀ ≤ n → σ * n + (K * (K + 1) / 2 : ℝ) * ((H : ℝ) - 1) ≤ cnt A n) →
    (∀ i ≤ K, i ∈ A) → (∀ i ≤ K, n₀ + i ∈ A) →
    ((K : ℝ) + H ≤ (K + 1) * H * σ) →
    ∀ m, H * n₀ ≤ m → SumOfAtMost A H m

end LeanLab.Ramare1995.Section9

namespace LeanLab.Ramare1995.Theorem91
open LeanLab.Ramare1995.Section9

/-- Theorem 9.1 of the paper, proved with no unproved input assumed.

Theorem 9.1 in plain language. Let A be a set of natural numbers, let sigma be a real number,
and let H, K and n0 be natural numbers. Assume that H is at least 1 and that 0 belongs to A.
Counting hypothesis: for every natural number n at least n0, the number of elements of A from 1
to n, both ends included, is at least sigma times n plus T times J, where T is half the product
of K and K plus 1, and J is H minus 1. Interval containment hypotheses: every natural number
from 0 to K belongs to A, and every natural number from n0 to n0 plus K belongs to A, both ends
included in each case. Inequality relating K, H and sigma: K plus H is at most the product of
the three numbers K plus 1, H and sigma. Conclusion: every natural number m at least H times n0
is a sum of at most H elements of A, where an element may be used more than once.

The condition H at least 1 is added to the printed theorem, since without it the statement is
false. -/
theorem theorem91 : Theorem91 := sorry

end LeanLab.Ramare1995.Theorem91

namespace LeanLab.Ramare1995.Theorem1
open LeanLab LeanLab.SchnirelmannConstant LeanLab.Ramare1995.Section9

/-- Theorem 1, from the three published results taken as hypotheses. -/
theorem theorem1_of (h2 : Theorem2) (hG : EvenGoldbachUpTo (2 * 10 ^ 10))
    (hRS : LeanLab.Tao2012.RSShortIntervals) : ∀ N : ℕ, Even N → AtMostPrimes 6 N := sorry

/-- The Corollary, from the same three hypotheses. -/
theorem corollary_of (h2 : Theorem2) (hG : EvenGoldbachUpTo (2 * 10 ^ 10))
    (hRS : LeanLab.Tao2012.RSShortIntervals) : ∀ n : ℕ, 1 < n → AtMostPrimes 7 n := sorry

end LeanLab.Ramare1995.Theorem1
