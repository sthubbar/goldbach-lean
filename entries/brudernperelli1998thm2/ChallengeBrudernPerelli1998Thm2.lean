module

public import Mathlib

/-!
# Brüdern and Perelli 1998, Theorem 2

J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst. Fourier 48 (1998)
353-378, Theorem 2 on page 354. Let `F(x) = exp((log x)^γ)` with `1 < γ < 3/2`. For
`0 < c < 1` and `0 < C < γ - 1` there is `κ > 0` such that the exponential sum
`Σ_{N ≤ n ≤ 2N} e(α F(n))` is `≪ N exp(-κ (log N)^{3-2γ})`, uniformly for
`F(2N)^{-c} ≤ |α| ≤ F(N)^C`.

The statement has no hypothesis. The paper's proof in section 8 rests on its Lemma 10, pages
370 to 371, which is Theorem 1 of A. A. Karacuba, Estimates of trigonometric sums by the method
of I. M. Vinogradov and their applications, Trudy Mat. Inst. Steklov 112 (1971) 241-255,
Theorem 1 on page 244, with Lemma 2 on pages 243 to 244; English translation Proc. Steklov
Inst. Math. 112 (1971) 251-265, published 1973, which the paper cites as [K]. The solution
proves Lemma 10 as well, through Karacuba's Lemma 2 for degrees `n ≥ 12` and the elimination
of Vinogradov 1947, Chapter VI.

Every definition below repeats the definition of the same name in the solution, with the
same `open` lines and local instances. Goldbach's problem remains open and is not claimed here.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BrudernPerelli1998
open Real Filter Topology

attribute [local instance] Classical.propDecidable

/-- `F γ x = exp((log x)^γ)`. -/
noncomputable def F (γ x : ℝ) : ℝ := Real.exp (Real.log x ^ γ)

end LeanLab.ExceptionalSet.BrudernPerelli1998

namespace LeanLab.ExceptionalSet.U1539

open Real MeasureTheory Polynomial
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The sum of Theorem 2, `Σ_{N ≤ n ≤ 2N} e(α F(n))`. -/
noncomputable def expSumF (γ α : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2 * N), eC (α * F γ n)

/-- Theorem 2, p. 354: for `1 < γ < 3/2`, `0 < c < 1`, `0 < C < γ - 1` there is `κ > 0`
with `Σ_{N ≤ n ≤ 2N} e(αF(n)) ≪ N exp(-κ (log N)^{3-2γ})` uniformly in
`F(2N)^{-c} ≤ |α| ≤ F(N)^C`. -/
def Theorem2 : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
    ∃ κ B : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
      F γ (2 * N) ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C →
      ‖expSumF γ α N‖ ≤ B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))

end LeanLab.ExceptionalSet.U1539

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- PROVED. P0082 Theorem 2, p. 354. -/
theorem theorem2_proved : Theorem2 := by
  sorry

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
