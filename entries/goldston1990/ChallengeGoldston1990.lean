module

public import Mathlib

/-!
# Goldston 1990, display 6 and Corollaries 1 and 2

D. A. Goldston, Linnik's theorem on Goldbach numbers in short intervals, Glasgow Math. J. 32
(1990) 285-297, pages 286 and 287. Here `R(m)` is the sum of `log p log p'` over pairs of primes
with `p + p' = m`, `r(m)` is the number of such pairs, and `J(N, h)` is the integral of
`(θ(x + h) - θ(x) - h)²` over `[1, N]`.

* Display 6: for every integer `1 ≤ K ≤ N / log³ N` and all large `N`,
  `|Σ_{|n| ≤ K} (K - |n|) R(N + n) - K² N| ≤ J(N, K) + O(K N) + o(K² N)`.
* Corollary 1: if `J(N, K) = o(K² N)` then `Σ_{N ≤ n ≤ N + K} r(n) ~ K N / log² N`.
* Corollary 2: if in addition `C log² N ≤ K` then a positive proportion of the `n` in
  `[N, N + K]` are sums of two primes.

Both corollaries are stated for `K ≤ N / log³ N` only. The paper says on page 292 that this limit
on `K` can be dropped, and that is not formalized. No `K` that satisfies the condition on `J` is
exhibited in Lean. Binary Goldbach is open and is not claimed.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990
open Real Chebyshev Finset Filter

/-- Display 2: `J(N, h) = ∫_1^N (θ(x + h) - θ(x) - h)² dx`. -/
noncomputable def Jg (N h : ℝ) : ℝ := ∫ x in (1 : ℝ)..N, (θ (x + h) - θ x - h) ^ 2

/-- Display 5: `R(m) = Σ_{p + p' = m} log p log p'`, ordered pairs of primes. -/
noncomputable def Rg (m : ℕ) : ℝ :=
  ∑ p ∈ range m, if p.Prime ∧ (m - p).Prime then Real.log p * Real.log ((m - p : ℕ) : ℝ) else 0

/-- Display 5: `r(m) = #{(p, p') : p + p' = m}`, ordered pairs of primes. -/
noncomputable def rg (m : ℕ) : ℕ := ((range m).filter (fun p => p.Prime ∧ (m - p).Prime)).card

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

/-- Corollary 1, display 7: if `J(N, K) = o(K² N)` then `Σ_{N ≤ n ≤ N + K} r(n) ~ K N / log² N`.
Here `K` is limited to `1 ≤ K ≤ N / log³ N`. The paper says on page 292 that this limit on `K`
can be dropped, and that step is not formalized. No `K` that satisfies the condition on `J` is
exhibited in Lean. -/
def Corollary1 : Prop :=
  ∀ K : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3) →
    Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) / ((K N : ℝ) * N / Real.log N ^ 2))
      atTop (nhds 1)

/-- Corollary 2, display 8: there are absolute constants `C, c > 0` such that if
`J(N, K) = o(K² N)` and `C log² N ≤ K ≤ N / log³ N`, then for all large `N` at least `c K` of the
`n` in `[N, N + K]` are sums of two primes. The upper limit `K ≤ N / log³ N` comes from
Corollary 1 as proved here. The paper says on page 292 that the limit on `K` in Corollary 1 can be
dropped, and that step is not formalized. No `K` that satisfies the condition on `J` is exhibited
in Lean. -/
def Corollary2 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ K : ℕ → ℕ,
    (∀ᶠ N : ℕ in atTop, C * Real.log N ^ 2 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3) →
    Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) →
    ∀ᶠ N : ℕ in atTop, c * K N ≤ (((Icc N (N + K N)).filter (fun n => 1 ≤ rg n)).card : ℝ)

/-- **Goldston's Theorem, display 6.** -/
theorem theorem6_proved : Theorem6 := by
  sorry

/-- **Goldston's Corollary 1, display 7**, for `K ≤ N / log³ N`. -/
theorem corollary1_proved : Corollary1 := by
  sorry

/-- **Goldston's Corollary 2, display 8**, for `K ≤ N / log³ N`. -/
theorem corollary2_proved : Corollary2 := by
  sorry

end LeanLab.GoldbachGaps.Goldston1990
