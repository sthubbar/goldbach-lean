module

public import Mathlib

/-!
# Deshouillers, Effinger, te Riele, Zinoviev 1997: three primes under GRH

A complete Vinogradov 3-primes theorem under the Riemann hypothesis, Electron. Res. Announc.
Amer. Math. Soc. 3, 1997, 99 to 104. The main theorem is stated with three published results as
explicit hypotheses: Zinoviev's theorem for odd numbers above 10^20 under GRH, Schoenfeld's 1976
bound for the Chebyshev function θ under GRH, and binary Goldbach up to 10^13. None is proved
here and none is an axiom. AI wrote the Lean code.
-/

@[expose] public section

namespace LeanLab

/-- `n` is a sum of two primes. -/
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- `n` is a sum of three primes. -/
def IsTernarySum (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- Binary Goldbach holds for every even `n` with `4 ≤ n ≤ N`. -/
def EvenGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Even n → 4 ≤ n → n ≤ N → IsGoldbachSum n

/-- Every odd `n ≥ 7` is a sum of three primes. -/
def TernaryGoldbach : Prop := ∀ n, Odd n → 7 ≤ n → IsTernarySum n

end LeanLab

namespace LeanLab.DERZ1997
open Real Chebyshev

/-- GRH: every zero of every Dirichlet L-function with `0 < Re s < 1` has `Re s = 1/2`. -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Schoenfeld 1976, equation (6.1), as the paper quotes it. -/
def Schoenfeld61 : Prop :=
  ∀ x : ℝ, 23 * 10 ^ 8 ≤ x → |θ x - x| < √x * (Real.log x - 2) * Real.log x / (8 * π)

/-- Schoenfeld 1976, the `log² x` bound for `x ≥ 599`. -/
def SchoenfeldCor1 : Prop :=
  ∀ u : ℝ, 599 ≤ u → |θ u - u| ≤ √u * Real.log u ^ 2 / (8 * π)

/-- The intermediate lemma of Section 3 with its printed constant, from Schoenfeld (6.1). -/
theorem derz_lemma_of_schoenfeld61 (h : Schoenfeld61) :
    ∀ n : ℕ, 6 ≤ n → n ≤ 10 ^ 20 → ∃ p : ℕ, p.Prime ∧ 4 ≤ n - p ∧ n - p ≤ 1615 * 10 ^ 9 :=
  sorry

/-- The main theorem from three published results taken as hypotheses. -/
theorem derz_main_of_cor1
    (hZ : GRH → ∀ n : ℕ, Odd n → 10 ^ 20 < n → IsTernarySum n)
    (hS : GRH → SchoenfeldCor1) (hD : EvenGoldbachUpTo (10 ^ 13)) :
    GRH → TernaryGoldbach := sorry

end LeanLab.DERZ1997
