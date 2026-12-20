module

public import Mathlib

/-!
P0082 J. Brüdern, A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998), https://aif.centre-mersenne.org/item/10.5802/aif.1621.pdf,
read through a text extraction of the scan; QUESTIONs in STATEMENTS.md.

* Theorem 1: for 1 < γ < 3/2, the number E_γ(N) of n ≤ N such that
  |p₁ + p₂ − exp((log n)^γ)| < 1 has no solution in odd primes satisfies
  E_γ(N) ≪ N exp(−c (log N)^{3−2γ}) for some c > 0. Stated here; proved in Theorem1Wire1217.lean.
* PROVED in full: Theorem 1 gives density zero; a solution gives an even Goldbach number,
  a sum of two odd primes, within distance 1 of exp((log n)^γ), and that even integer is unique,
  our reading of the paper's remark that almost all of its even neighbours ṽ_n are Goldbach
  numbers; the abstract itself says only for almost all n.
* Theorem 2, the exponential sum bound, is not stated: its α range was not legible.

AI-written Lean code, Claude, 2026-10-17. Checked only by the Lean kernel.
Binary Goldbach itself is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BrudernPerelli1998
open Real Filter Topology

attribute [local instance] Classical.propDecidable

/-- `F γ x = exp((log x)^γ)`. -/
noncomputable def F (γ x : ℝ) : ℝ := Real.exp (Real.log x ^ γ)

/-- The inequality of Theorem 1 has a solution in odd primes. -/
def Solvable (γ : ℝ) (n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Odd p₁ ∧ Odd p₂ ∧ |((p₁ + p₂ : ℕ) : ℝ) - F γ n| < 1

/-- `Eγ γ N`, the number of `n` with `1 ≤ n ≤ N` for which the inequality has no solution. -/
noncomputable def Eγ (γ : ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => ¬ Solvable γ n)).card

/-- Theorem 1 of the paper. -/
def Theorem1 : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (Eγ γ N : ℝ) ≤ C * N * Real.exp (-c * Real.log N ^ (3 - 2 * γ))


end LeanLab.ExceptionalSet.BrudernPerelli1998
