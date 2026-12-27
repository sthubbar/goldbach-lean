module

public import Mathlib

/-!
# Sums of three primes from a dense set of primes in the class 1 modulo 3

A. Alsetri, *Density ternary Goldbach for primes in a fixed residue class*, arXiv 2505.09648v3.
Let `P_{1,3}` be the set of primes `≡ 1 mod 3`. For `A ⊆ P_{1,3}` the relative lower density of `A`
is

`δ(A) = liminf_{N → ∞} |A ∩ [1, N]| / |P_{1,3} ∩ [1, N]|`,

here `lowerDensityRes A 1 3`.

The paper's result:
* `LeanLab.DensityGoldbach.Decomp408d.alsetri_1_1_decomposed`: Theorem 1.1. If `A ⊆ P_{1,3}` and
  `δ(A) > 1/2`, then every sufficiently large odd integer `n` with `n ≡ 0 mod 3` is a sum of three
  elements of `A`. The summands may be equal, as in the paper's `A + A + A`. How large `n` must be
  may depend on `A`.

Derived result of this entry, not a result of the paper; it checks that the hypotheses of
Theorem 1.1 can be met:
* `LeanLab.DensityGoldbach.Alsetri11Vacuity.hyp_satisfiable`: they hold for the set of all primes
  `≡ 1 mod 3`.

The paper also states that the threshold `1/2` is best possible; that is not claimed here. Binary
Goldbach is open; nothing here claims it. AI agents wrote the Lean code. Lean names keep the
namespaces of the lab where the proofs were written.
-/

@[expose] public section

open Finset Filter
open scoped Classical

noncomputable section
namespace LeanLab.DensityGoldbach

/-- The primes as a set. -/
def P : Set ℕ := {p | p.Prime}

/-- Relative lower density of `A` in the reduced residue class `b mod W`: the liminf over `N` of
the number of primes `n ≤ N` with `n ∈ A` and `n ≡ b mod W`, divided by the number of primes
`n ≤ N` with `n ≡ b mod W`. -/
def lowerDensityRes (A : Set ℕ) (b W : ℕ) : ℝ :=
  liminf (fun N : ℕ =>
    (#{n ∈ Icc 1 N | n ∈ A ∧ n.Prime ∧ n % W = b % W} : ℝ) /
      #{n ∈ Icc 1 N | n.Prime ∧ n % W = b % W}) atTop

/-- `n` is a sum of one element from each of `A₁, A₂, A₃`. -/
def IsSum3 (A₁ A₂ A₃ : Set ℕ) (n : ℕ) : Prop := ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, a + b + c = n

/-- Alsetri 2025, Theorem 1.1, the statement: for every set `A` of primes `≡ 1 mod 3` whose
relative lower density in that class is above `1/2`, every sufficiently large odd `n ≡ 0 mod 3` is
a sum of three elements of `A`. Since `A` lies in the class `1 mod 3`, `lowerDensityRes A 1 3` is
the paper's `liminf |A ∩ [1,N]| / |P_{1,3} ∩ [1,N]|`. -/
def Alsetri11 : Prop := ∀ A : Set ℕ, A ⊆ P → (∀ a ∈ A, a % 3 = 1) →
  1 / 2 < lowerDensityRes A 1 3 →
  ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Odd n → n % 3 = 0 → IsSum3 A A A n

end LeanLab.DensityGoldbach

namespace LeanLab.DensityGoldbach.Decomp408d

/-- **Alsetri 2025, Theorem 1.1**, with no hypothesis beyond the theorem's own. -/
theorem alsetri_1_1_decomposed : Alsetri11 := by
  sorry

end LeanLab.DensityGoldbach.Decomp408d

namespace LeanLab.DensityGoldbach.Alsetri11Vacuity

/-- Derived result of this entry, not a result of the paper: the hypotheses of `Alsetri11` hold
for the set of all primes `≡ 1 mod 3`. -/
theorem hyp_satisfiable :
    ({p | p.Prime ∧ p % 3 = 1} : Set ℕ) ⊆ P ∧
      (∀ a ∈ ({p | p.Prime ∧ p % 3 = 1} : Set ℕ), a % 3 = 1) ∧
      1 / 2 < lowerDensityRes {p | p.Prime ∧ p % 3 = 1} 1 3 := by
  sorry

end LeanLab.DensityGoldbach.Alsetri11Vacuity
