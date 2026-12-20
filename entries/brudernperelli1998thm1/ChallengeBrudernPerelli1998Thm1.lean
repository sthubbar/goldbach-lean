module

public import Mathlib

/-!
# Brüdern and Perelli 1998, Theorem 1

J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst. Fourier 48 (1998)
353-378, Theorem 1 on page 354. Let `1 < γ < 3/2` and let `E(N)` be the number of natural numbers
`n ≤ N` for which `|p₁ + p₂ - exp((log n)^γ)| < 1` has no solution in odd primes `p₁, p₂`. Then
there is a constant `c > 0` such that `E(N) ≪ N exp(-c (log N)^{3-2γ})`.

The statement has no hypothesis. The paper remarks that `c` and the implicit constant are
effective; the statement below asserts only that they exist, and the Lean proof uses Siegel's
ineffective bound, so it does not give effective constants.

Every definition below repeats the definition of the same name in the solution, with the
same `open` lines and local instances. Goldbach's problem remains open and is not claimed here.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BrudernPerelli1998
open Real Filter Topology

attribute [local instance] Classical.propDecidable

/-- `F γ x = exp((log x)^γ)`, the function `F(x) = F_γ(x)` of page 354. -/
noncomputable def F (γ x : ℝ) : ℝ := Real.exp (Real.log x ^ γ)

/-- The inequality (1) of Theorem 1, `|p₁ + p₂ - exp((log n)^γ)| < 1`, has a solution in odd
primes `p₁, p₂`. -/
def Solvable (γ : ℝ) (n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Odd p₁ ∧ Odd p₂ ∧ |((p₁ + p₂ : ℕ) : ℝ) - F γ n| < 1

/-- `Eγ γ N`, the paper's `E(N)`: the number of `n` with `1 ≤ n ≤ N` for which the inequality (1)
has no solution in odd primes. -/
noncomputable def Eγ (γ : ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => ¬ Solvable γ n)).card

/-- Theorem 1 of Brüdern and Perelli, page 354: for every `γ` with `1 < γ < 3/2` there are `c > 0`
and a real `C`, both depending on `γ` only, such that `E(N) ≤ C N exp(-c (log N)^{3-2γ})` for
every integer `N ≥ 2`. -/
def Theorem1 : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (Eγ γ N : ℝ) ≤ C * N * Real.exp (-c * Real.log N ^ (3 - 2 * γ))

end LeanLab.ExceptionalSet.BrudernPerelli1998

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- Theorem 1 of Brüdern and Perelli, page 354, with no hypothesis. -/
theorem theorem1_wire1217 : BrudernPerelli1998.Theorem1 := by sorry

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
