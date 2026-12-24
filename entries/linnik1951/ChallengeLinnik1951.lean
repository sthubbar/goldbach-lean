module

public import Mathlib

/-!
# Linnik 1951: two primes and a bounded number of powers of two, under GRH

Yu. V. Linnik, Prime numbers and powers of two, Trudy Mat. Inst. Steklov 38, 1951,
pages 152 to 169. The theorem on page 154 assumes the generalized Riemann hypothesis for all
Dirichlet L-functions. Three statements are compared.

* The qualitative consequence drawn on pages 168 and 169: there is a constant `K` such that
  every sufficiently large even integer is the sum of two primes and at most `K` powers of two.
* The counting formula of page 154, in the form of page 168: for each fixed `k ≥ 3` and every
  sufficiently large even `N`, the number of representations of `N` as two primes and exactly
  `k` powers of two differs from the singular sum by at most
  `5 C N (log₂ N)^(k-2) (1 - η)^(k-2)`, the singular series is at least one at even integers
  at least two, and the singular sum is at least `c₃ N (log₂ N)^(k-2)`. The constants
  `C`, `η`, `c₃` do not depend on `k`. The page-168 estimate gives an upper
  bound for the relative error that decays geometrically in `k`; for fixed `k` it leaves open
  whether the relative error tends to zero as `N` grows.
* The error bound exactly as printed on page 154, with `(log₂ N)^(k-1)`. Page 168 prints the
  exponent `k-2`, so `k-1` appears to be a misprint. This bound is weaker than the previous one
  and follows from it. With the same constants, the two displayed error
  bounds differ by a factor `log₂ N`, and this one on its own does not show that any
  representation exists.

The constants and the thresholds are not made explicit.

The hypothesis is the generalized Riemann hypothesis, stated for zeros in the open strip
`0 < Re s < 1`, which leaves out the trivial zeros and the zeros on `Re s = 0` of the Euler
factors of imprimitive characters. Linnik 1953 and Gallagher 1975 later proved the result
without this hypothesis. Binary Goldbach, the case `K = 0`, is open and is not claimed.

Every definition below repeats the definition of the same name in the solution, with the
same `open` lines. AI wrote the Lean code.
-/

@[expose] public section

namespace LeanLab.DERZ1997

/-- The generalized Riemann hypothesis for Dirichlet L-functions: for every modulus `q ≥ 1`,
every Dirichlet character `χ` modulo `q` and every `s` with `0 < Re s < 1`, if the
L-function of `χ` vanishes at `s` then `Re s = 1/2`. For `q = 1` this is the Riemann
hypothesis. -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

end LeanLab.DERZ1997

namespace LeanLab.Linnik
open LeanLab.DERZ1997

/-- `LinnikExact K N`: `N` is the sum of two primes and exactly `K` powers of two
`2 ^ ν` with each exponent `ν ≥ 1`. -/
def LinnikExact (K N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ν : Fin K → ℕ, (∀ i, 1 ≤ ν i) ∧ N = p + q + ∑ i, 2 ^ ν i

/-- `LinnikAtMost K N`: `N` is the sum of two primes and at most `K` powers of two, each
at least `2`. -/
def LinnikAtMost (K N : ℕ) : Prop := ∃ k, k ≤ K ∧ LinnikExact k N

/-- `AllLargeEven P`: every sufficiently large even integer has property `P`. -/
def AllLargeEven (P : ℕ → Prop) : Prop := ∃ N0 : ℕ, ∀ N, Even N → N0 < N → P N

end LeanLab.Linnik

namespace LeanLab.Linnik1951

open LeanLab.Linnik LeanLab.DERZ1997
open Finset

/-- `representationCount111 k N`: the number of ordered representations `N = p + q + 2 ^ ν₁ +
... + 2 ^ νₖ` with `p`, `q` prime and every `νᵢ ≥ 1`, equation 2.1 on page 154. The bounds by
`N` lose no representation. -/
noncomputable def representationCount111 (k N : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (N + 1) × Fin (N + 1) × (Fin k → Fin (N + 1)) =>
    (t.1.val).Prime ∧ (t.2.1.val).Prime ∧ (∀ i, 1 ≤ (t.2.2 i).val) ∧
      N = t.1.val + t.2.1.val + ∑ i, 2 ^ (t.2.2 i).val).card

/-- The singular series of equation 10.6 on page 168: the product over all primes `p` of
`1 + 1/(p-1)` if `p` divides `n` and of `1 - 1/(p-1)^2` otherwise. -/
noncomputable def singularSeries111 (n : ℕ) : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) ∣ n then
    1 + 1 / (((p : ℕ) : ℝ) - 1) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2

/-- The singular sum, page 168 after equation 10.7: over the exponent tuples with every
`νᵢ ≥ 1` whose residual `n = N - 2 ^ ν₁ - ... - 2 ^ νₖ` is even and at least 2, the sum of
`singularSeries111 n * n / (log n)^2`. The subtraction is that of natural numbers, so a tuple
with `2 ^ ν₁ + ... + 2 ^ νₖ > N` has `n = 0` and is left out. -/
noncomputable def mainTerm111 (k N : ℕ) : ℝ := by
  classical
  exact ∑ ν ∈ (Finset.univ.filter fun ν : Fin k → Fin (N + 1) =>
    (∀ i, 1 ≤ (ν i).val) ∧ 2 ≤ N - ∑ i, 2 ^ (ν i).val ∧
      Even (N - ∑ i, 2 ^ (ν i).val)),
    singularSeries111 (N - ∑ i, 2 ^ (ν i).val) *
      (N - ∑ i, 2 ^ (ν i).val : ℕ) / Real.log (N - ∑ i, 2 ^ (ν i).val : ℕ) ^ 2

/-- The scale `N (log₂ N)^(k-2)` of Section 11, page 169. -/
noncomputable def scale111 (k N : ℕ) : ℝ :=
  N * (Real.log N / Real.log 2) ^ (k - 2)

/-- Linnik 1951, page 154, in its qualitative form: assuming the generalized Riemann
hypothesis for Dirichlet L-functions, there is a constant `K` such that every sufficiently
large even integer is the sum of two primes and at most `K` powers of two. -/
theorem linnik1951_decomposed_final_b1122 : GRH → ∃ K, AllLargeEven (LinnikAtMost K) :=
  sorry

/-- Linnik 1951, the counting formula of page 154 in the form of page 168, assuming GRH. -/
theorem linnik1951_theorem_printed1129 (hG : GRH) :
    ∃ C η c₃ : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ 0 < c₃ ∧
      (∀ n : ℕ, Even n → 2 ≤ n → 1 ≤ singularSeries111 n) ∧
      ∀ k : ℕ, 3 ≤ k → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
        |(representationCount111 k N : ℝ) - mainTerm111 k N| ≤
            5 * C * scale111 k N * (1 - η) ^ (k - 2) ∧
          c₃ * scale111 k N ≤ mainTerm111 k N :=
  sorry

/-- Linnik 1951, the error bound as printed on page 154, with the logarithm exponent `k - 1`,
assuming GRH. Page 168 prints `k - 2`. This bound is weaker than the one in
`linnik1951_theorem_printed1129` and on its own gives no representation. -/
theorem linnik1951_error_page154_1129 (hG : GRH) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
      ∀ k : ℕ, 3 ≤ k → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
        |(representationCount111 k N : ℝ) - mainTerm111 k N| ≤
          5 * C * ((N : ℝ) * (Real.log N / Real.log 2) ^ (k - 1)) * (1 - η) ^ (k - 2) :=
  sorry

end LeanLab.Linnik1951
