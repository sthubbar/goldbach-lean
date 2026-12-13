module

public import Mathlib

/-!
# The density of the even numbers that are not sums of two odd primes, Tchudakov 1938

N. G. Tchudakov (Chudakov), On the density of the set of even numbers which are not
representable as a sum of two odd primes, Izvestiya Akademii Nauk SSSR, Seriya
Matematicheskaya (Bulletin de l'Académie des Sciences de l'URSS, Classe des sciences
mathématiques et naturelles) 2:1, 1938, pages 25-40.

Page 25: `ν(x)` is the number of even numbers between 6 and `x` that are not a sum of two odd
primes. Inequality (1), page 26: for every `M > 0` there is `C_M > 0` with
`ν(x) < C_M x / (lg x)^M`, for `x` large, where `lg` is the natural logarithm.

The target theorem `LeanLab.Tchudakov1938.theorem1` states (1) for every natural `x ≥ 2`,
counting the even `n` with `6 ≤ n ≤ x`. This is the same statement: finitely many small `x`
are absorbed into `C_M`, and a real `x ≥ 2` reduces to `⌊x⌋` at the cost of a factor depending
only on `M`. Binary Goldbach itself is open; nothing here claims it.
-/

@[expose] public section

namespace LeanLab.Tchudakov1938
open Real Finset

attribute [local instance] Classical.propDecidable

/-- `n` is a sum of two odd primes. -/
def IsOddGoldbachSum (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = n

/-- Chudakov's `ν(x)`, p. 25: the even `n` with `6 ≤ n ≤ x` that are not a sum of two odd primes. -/
noncomputable def nu (x : ℕ) : ℕ :=
  ((Finset.Icc 6 x).filter (fun n => Even n ∧ ¬ IsOddGoldbachSum n)).card

/-- Inequality (1), p. 26: for every `M > 0` there is `C_M > 0` with `ν(x) < C_M x/(lg x)^M`.
The paper takes `x` large, `x > c₀`; the form here holds for every `x ≥ 2`, which is the same
statement after enlarging `C_M`. `lg` is the natural logarithm, p. 26 writes `lg e^{c₂/β} = c₂/β`;
another base changes only `C_M`. -/
def theorem1_stmt : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → (nu x : ℝ) < C * x / Real.log x ^ M

/-- Chudakov 1938, inequality (1), p. 26. -/
theorem theorem1 : theorem1_stmt := by
  sorry

end LeanLab.Tchudakov1938
