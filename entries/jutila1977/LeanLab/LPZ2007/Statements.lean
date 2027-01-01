module

public import Mathlib

/-!
Statements for Jutila's zero density bound as quoted by A. Languasco, J. Pintz and A. Zaccagnini,
On the sum of two primes and k powers of two, Bull. London Math. Soc. 39, 2007, pages 771 to 780.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- The Dirichlet L-function `L(s, χ)` of a character `χ` modulo `r`, Mathlib's
`DirichletCharacter.LFunction`, the analytic continuation. Modulus `0` gets the value `0`; the
family `EZero` below only uses moduli `r ≥ 1`. -/
def Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; DirichletCharacter.LFunction χ s

/-- The zeros `ρ = 1 - δ + iγ` with `δ ≤ H / log X` and `|γ| ≤ T` of the L-functions of all
primitive characters `χ` modulo `r`, `1 ≤ r ≤ P`: display 8 of Languasco, Pintz and Zaccagnini 2007,
page 774. It is a set of triples of a modulus, a character and a zero, so a zero of a given
L-function is counted once, without its multiplicity, and a common zero of two L-functions is
counted for each of them. -/
def EZero (X H T P : ℝ) : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :=
  {z | 1 ≤ z.1 ∧ (z.1 : ℝ) ≤ P ∧ z.2.1.IsPrimitive ∧ Lfun z.2.1 z.2.2 = 0 ∧
    1 - H / Real.log X ≤ z.2.2.re ∧ |z.2.2.im| ≤ T}

/-- Jutila's zero density bound in the form that Languasco, Pintz and Zaccagnini 2007 quote on
page 774: with an absolute constant `C0`, the zeros of `EZero X H T P` number at most `C0 e^{4H}`
when `T ≤ P ≤ √X`. Here `H, T ≥ 1`, and `X` is at least a bound `X0` that depends on `H` and `T`.
This is weaker than Jutila 1977, Math. Scand. 41, page 46, Theorem 1, display 1.8, which bounds the
number of zeros with `α ≤ Re ρ ≤ 1` and `|Im ρ| ≤ T` by a constant that depends only on `ε` times
`(Q² T)^{(2 + ε)(1 - α)}`, uniformly for `4/5 ≤ α ≤ 1` and `T ≥ 1`; display 1.8 with `ε = 1/2`,
`α = 1 - H / log X` and `Q = P` gives this bound. -/
def JutilaBound : Prop :=
  ∃ C0 : ℝ, ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ, ∀ X P : ℝ, X0 ≤ X → T ≤ P → P ≤ √X →
    (EZero X H T P).Finite ∧ ((EZero X H T P).ncard : ℝ) ≤ C0 * Real.exp (4 * H)

end LeanLab.LPZ2007
