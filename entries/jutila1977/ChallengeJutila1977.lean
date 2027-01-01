module

public import Mathlib

/-!
# A zero density estimate of Jutila for Dirichlet L-functions near the line of real part one

M. Jutila, *On Linnik's constant*, Math. Scand. 41, 1977, pages 45 to 62, proves in Theorem 1,
display 1.8, page 46, that the L-functions of all primitive characters to moduli up to `Q` have
together at most `C(ε) (Q² T)^{(2 + ε)(1 - α)}` zeros `ρ` with `α ≤ Re ρ ≤ 1` and `|Im ρ| ≤ T`,
for `4/5 ≤ α ≤ 1` and `T ≥ 1`, where the constant `C(ε)` depends only on `ε`. The bound has no
factor of `log (Q T)`, so it stays useful at distance `H / log X` from the line `Re s = 1`.

A. Languasco, J. Pintz and A. Zaccagnini, *On the sum of two primes and k powers of two*,
Bull. London Math. Soc. 39, 2007, pages 771 to 780, quote it on page 774 in this form: for an
absolute constant `C₀`, the number of zeros `1 - δ + iγ` with `δ ≤ H / log X` and `|γ| ≤ T`, of the
L-functions of all primitive characters to moduli up to `P`, is at most `C₀ e^{4H}` when
`T ≤ P ≤ √X`.

The theorem below is that form, with these differences from the source:
* a zero of an L-function is counted once, not with its multiplicity, while page 775 of the paper
  says that zeros are taken with multiplicity;
* `H ≥ 1` and `T ≥ 1`, and `X` is at least a bound `X0` that depends on `H` and `T`. The constant
  `C0` depends on neither. The paper takes `H` and `T` to be large constants.

It is weaker than Jutila's display 1.8, which is uniform in `α` and `T` and covers all of
`4/5 ≤ α ≤ 1`. It has no hypothesis: in particular it does not assume the generalized Riemann
hypothesis, under which the set of zeros here is empty for large `X`. Nothing here bears on
binary Goldbach, which is open. AI wrote the Lean code.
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

namespace Decomp407a

open Real Filter

/-- Jutila's zero density bound in the form that Languasco, Pintz and Zaccagnini 2007 quote on page
774, zeros counted without multiplicity: there is an absolute constant `C0` such that for all
`H, T ≥ 1` and all `X` large in terms of `H` and `T`, if `T ≤ P ≤ √X` then the L-functions of the
primitive characters to moduli `r ≤ P` have together at most `C0 e^{4H}` distinct pairs of a
character and a zero `ρ` with `Re ρ ≥ 1 - H / log X` and `|Im ρ| ≤ T`. -/
theorem jutila_decomposed : JutilaBound := by
  sorry

end Decomp407a

end LeanLab.LPZ2007
