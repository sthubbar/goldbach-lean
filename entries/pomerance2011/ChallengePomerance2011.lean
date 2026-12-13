module

public import Mathlib

/-!
# Challenge: Pomerance's explicit Pólya–Vinogradov inequality

C. Pomerance, Remarks on the Pólya–Vinogradov inequality, Integers 11A (2011), Article A19,
Theorem 1 on page 3. For a primitive Dirichlet character χ modulo q > 1 and integers M ≤ N,

  |∑_{M ≤ a ≤ N} χ(a)| ≤ (2/π²) √q log q + (4/π²) √q log log q + (3/2) √q   if χ is even,
  |∑_{M ≤ a ≤ N} χ(a)| ≤ (1/(2π)) √q log q + (1/π) √q log log q + √q       if χ is odd.

Here χ is even when χ(-1) = 1. The interval is any closed interval of integers; when M > N the
sum is empty and the bound holds trivially. The statement uses only Mathlib definitions.
-/

@[expose] public section

open Real Finset
namespace LeanLab.HelfgottMajor.PomeranceInt682

/-- Pomerance 2011, Theorem 1: the explicit Pólya–Vinogradov bound for a primitive Dirichlet
character `χ` modulo `q > 1`, summed over any closed interval `[M, N]` of integers, with the even
constants when `χ (-1) = 1` and the odd constants otherwise. -/
theorem pomerance_theorem_1_int {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (M N : ℤ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  sorry

end LeanLab.HelfgottMajor.PomeranceInt682
