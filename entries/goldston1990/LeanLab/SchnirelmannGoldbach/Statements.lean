module

public import Mathlib
public import LeanLab.Common.Goldbach
public import LeanLab.Schnirelmann.Inequality

/-!
Definitions and roadmap statements for Schnirelmann's theorem that every integer above 1 is a sum
of a bounded number of primes, Schnirelmann 1930, along Nathanson GTM 164 Chapter 7. This entry
uses the representation count `r`, the singular product `singProd` and the sieve bound statement.
The other roadmap statements are definitions only and are not used here.
AI-written Lean code, Claude, 2026-10-16.
-/

@[expose] public section

open Finset Real
open scoped Pointwise Classical

namespace LeanLab.SchnirelmannGoldbach

/-- Goldbach sums, the set of `p + q`. -/
def G : Set ℕ := {n | IsGoldbachSum n}

/-- Number of primes `p < n` with `n - p` prime. -/
noncomputable def r (n : ℕ) : ℕ := #{p ∈ range n | p.Prime ∧ (n - p).Prime}

/-- The singular product `∏_{p ∣ n} (1 + 1/p)`. -/
noncomputable def singProd (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))

/-- S1. Selberg sieve upper bound, from S1/Final.lean. -/
def S1_sieve_upper_stmt : Prop :=
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    (r n : ℝ) ≤ C * n / (Real.log n) ^ 2 * singProd n

/-- S2. Mean square of the singular product is linear. Proved in the lab, not used here. -/
def S2_mean_square_stmt : Prop :=
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 N, singProd n ^ 2 ≤ C * N

/-- S3. Goldbach sums have positive lower density. Proved in the lab, not used here. -/
def S3_positive_lower_density_stmt : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * N ≤ #{n ∈ Icc 1 N | n ∈ G}

/-- S4. Positive Schnirelmann density. Proved in the lab, not used here. -/
def S4_schnirelmann_pos_stmt : Prop :=
    0 < schnirelmannDensity ({0, 1} ∪ G)

/-- `n` is a sum of exactly `k` primes. -/
def SumOfPrimes (k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = k ∧ (∀ p ∈ l, p.Prime) ∧ l.sum = n

/-- S6 and the main theorem. Schnirelmann 1930. PROVED in Discharged.lean, from S4, S5, S6. -/
def schnirelmann_goldbach_stmt : Prop :=
    ∃ H : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ k ≤ H, SumOfPrimes k n

end LeanLab.SchnirelmannGoldbach
