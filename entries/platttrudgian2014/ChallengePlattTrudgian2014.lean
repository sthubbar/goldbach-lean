module

public import Mathlib

/-!
# Large values of the exponential sum over powers of two

D. J. Platt and T. S. Trudgian, *Linnik's approximation to Goldbach's conjecture, and other
problems*, arXiv 1404.5669v2, J. Number Theory 153, 2015, displays (4) and (5) and Section 3.

Let `L = ⌊log N / log 2⌋` and `G_L(x) = Σ_{0 ≤ j < L} e(2^j x)`. For `c > 0` the paper looks for a
small `λ` such that the set of `x ∈ [0, 1]` with `|G_L(x)| > λL` has small measure, and finds
`λ ≤ 0.7163436` for `c = 1/2`, the value it uses under the Generalized Riemann Hypothesis.

* `pt_lambda_GRH_proved421`: for all large `N` that set has measure below `N^{-1/2}` when
  `λ = 0.7163436`. The Generalized Riemann Hypothesis is not assumed.
* `not_lambdaOKPrinted`: display (5) prints the measure bound as `N^{-c/log 2}`. In that form the
  claim fails for `c = 109/154` and `λ = 0.8594`, the paper's unconditional value. The first theorem
  uses the exponent `-c`, the form of Heath-Brown and Puchta's condition `E(λ) > c`.

There is no hypothesis. The unconditional value `0.8594` for `c = 109/154` is not proved here.
Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.PlattTrudgian2014

open MeasureTheory Complex

/-- L = ⌊log N / log 2⌋, display (4). -/
noncomputable def Lof (N : ℕ) : ℕ := ⌊Real.log N / Real.log 2⌋₊

/-- G_L(x) = Σ_{0 ≤ j < L} e(2^j x), display (4). -/
noncomputable def G (L : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range L, Complex.exp (2 * Real.pi * I * ((2 : ℂ) ^ j * x))

/-- {x ∈ [0, 1] : |G_L(x)| > λL}, the set in display (5). -/
def bigSet (N : ℕ) (lam : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ lam * Lof N < ‖G (Lof N) x‖}

/-- Display (5) with the printed exponent, for all large `N`: `meas < N^{-c/log 2}`. -/
def LambdaOKPrinted (c lam : ℝ) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (volume (bigSet N lam)).toReal < (N : ℝ) ^ (-(c / Real.log 2))

/-- Display (5) with the exponent `-c`, Heath-Brown and Puchta's form, for all large `N`:
`meas < N^{-c}`. -/
def LambdaOK (c lam : ℝ) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (volume (bigSet N lam)).toReal < (N : ℝ) ^ (-c)

/-- The bound of Section 3 for `c = 1/2`: `λ = 0.7163436` is large enough. -/
theorem pt_lambda_GRH_proved421 : LambdaOK (1 / 2) 0.7163436 := by
  sorry

/-- With the printed exponent the claim fails for `c = 109/154`, `λ = 0.8594`. -/
theorem not_lambdaOKPrinted : ¬ LambdaOKPrinted (109 / 154) 0.8594 := by
  sorry

end LeanLab.PlattTrudgian2014
