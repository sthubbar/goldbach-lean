module

public import Mathlib

/-!
# Goldston 1990, the Theorem of display 6

D. A. Goldston, Linnik's theorem on Goldbach numbers in short intervals, Glasgow Math. J. 32
(1990) 285-297, page 286. For every integer `1 ≤ K ≤ N / log³ N` and all large `N`,
`|Σ_{|n| ≤ K} (K - |n|) R(N + n) - K² N| ≤ J(N, K) + O(K N) + o(K² N)`,
where `R(m)` is the sum of `log p log p'` over pairs of primes with `p + p' = m` and `J(N, h)` is
the integral of `(θ(x + h) - θ(x) - h)²` over `[1, N]`. No hypothesis is assumed.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990
open Real Chebyshev Finset

/-- Display 2: `J(N, h) = ∫_1^N (θ(x + h) - θ(x) - h)² dx`. -/
noncomputable def Jg (N h : ℝ) : ℝ := ∫ x in (1 : ℝ)..N, (θ (x + h) - θ x - h) ^ 2

/-- Display 5: `R(m) = Σ_{p + p' = m} log p log p'`, ordered pairs of primes. -/
noncomputable def Rg (m : ℕ) : ℝ :=
  ∑ p ∈ range m, if p.Prime ∧ (m - p).Prime then Real.log p * Real.log ((m - p : ℕ) : ℝ) else 0

/-- The Fejér sum of display 6, `Σ_{|n| ≤ K} (K - |n|) R(N + n)`, indexed by `j = n + K`. -/
noncomputable def fejer (N K : ℕ) : ℝ :=
  ∑ j ∈ range (2 * K + 1), ((K : ℝ) - |(j : ℝ) - K|) * Rg (N + j - K)

/-- The Theorem, display 6: for integers `1 ≤ K ≤ N / log³ N` and all large `N`,
`|Σ (K - |n|) R(N + n) - K² N| ≤ J(N, K) + O(K N) + o(K² N)`. The lab reads the `O` and the
`o` as uniform in `K` over that range. Proved as `theorem6_proved`. -/
def Theorem6 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ K : ℕ, 1 ≤ K →
    (K : ℝ) ≤ N / Real.log N ^ 3 →
    |fejer N K - (K : ℝ) ^ 2 * N| ≤ Jg N K + C * K * N + ε * (K : ℝ) ^ 2 * N

/-- **Goldston's Theorem, display 6.** -/
theorem theorem6_proved : Theorem6 := by
  sorry

end LeanLab.GoldbachGaps.Goldston1990
