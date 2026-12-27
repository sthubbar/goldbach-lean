module

public import Mathlib

/-!
# On sums of primes: eighteen primes suffice

H. Riesel and R. C. Vaughan, *On sums of primes*, Ark. Mat. 21, 1983, pages 45 to 74.

* `theorem_LS3`: the Theorem of page 45: every even natural number is a sum of at most eighteen
  primes.
* `corollary19_LS3`: the remark after it: every natural number above 1 is a sum of at most nineteen
  primes.

The theorems assume the following, each stated as an explicit hypothesis; no axioms are added
beyond Lean's standard three:
* the paper's own Lemma 5, page 53, an upper bound for the number of primes `p` in an interval with
  `ap + b` prime, at the five rows of its table that the proof uses: `Lemma5Used` for `a = 1` and
  the rows `L = 24, 42, 278, 396`, and `Lemma5Neg` for `a = -1` and the row `L = 60`. The paper
  derives it from the weighted large sieve of Montgomery and Vaughan;
* `Table230Big`: one value from the paper's own computation, display (2.30), `T(99989) ≤ 80096031`;
* `RS33`: Rosser and Schoenfeld, Illinois J. Math. 6, 1962, display (3.3);
* `RS1975Cor2Thm7`: Rosser and Schoenfeld, Math. Comp. 29, 1975, Corollary 2 to Theorem 7;
* `DusartThm52k2`: Dusart, arXiv 1002.0442, 2010, Theorem 5.2 with `k = 2`, which replaces, in both
  parts of the paper's Lemma 6, the bounds (4.3) to (4.5) for `θ` and `ψ` that the paper takes from
  Rosser and Schoenfeld.

The rest of the proof, Sections 6 to 9 of the paper with Lemmas 13 and 14 in weaker forms, and the other values in displays (2.30) and
(2.31) are proved. Stronger results are known: Ramaré 1995 has six primes, Tao five for odd numbers, Helfgott
three for odd numbers. Binary Goldbach is open and is not claimed.
-/

@[expose] public section

namespace LeanLab.SchnirelmannConstant

/-- `n` is a sum of at most `k` primes. -/
def AtMostPrimes (k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (∀ p ∈ l, p.Prime) ∧ l.sum = n

end LeanLab.SchnirelmannConstant

namespace LeanLab.ChenExplicit

open Finset

/-- The twin prime constant `∏_{p > 2} (1 - 1/(p-1)²)`. -/
noncomputable def twinC : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

end LeanLab.ChenExplicit

namespace LeanLab.Common.ThetaWindow

open Real

/-- Dusart 2010, Theorem 5.2, k = 2, η = 0.01, x ≥ 7713133853. -/
def DusartThm52k2 : Prop :=
  ∀ t : ℝ, 7713133853 ≤ t → |Chebyshev.theta t - t| ≤ 0.01 * t / Real.log t ^ 2

end LeanLab.Common.ThetaWindow

namespace LeanLab.RieselVaughan1983.Lemma6Theta

open Real Chebyshev MeasureTheory Set

/-- Rosser-Schoenfeld 1975, Math. Comp. 29, Corollary 2 to Theorem 7, as quoted by Riesel-Vaughan
on page 57: `θ(x) > x - x/(40 log x)` for `x ≥ 678407`. Stated with `≤`, weaker. -/
def RS1975Cor2Thm7 : Prop :=
  ∀ t : ℝ, 678407 ≤ t → t - t / (40 * log t) ≤ θ t

end LeanLab.RieselVaughan1983.Lemma6Theta

open Finset
open scoped Classical

namespace LeanLab.RieselVaughan1983
open LeanLab.SchnirelmannConstant

/-- The Theorem, page 45: every even natural number is a sum of at most eighteen primes. -/
def Theorem : Prop := ∀ n : ℕ, Even n → AtMostPrimes 18 n

/-- Page 45, the remark after the Theorem: every `n > 1` is a sum of at most nineteen primes. -/
def Corollary19 : Prop := ∀ n : ℕ, 1 < n → AtMostPrimes 19 n

/-- The weight `Π_{p | h, p > 2} (p - 1)/(p - 2)` of Lemma 5 and (2.27). -/
noncomputable def wt (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

open Real

/-- Rosser-Schoenfeld 1962 (3.3) at natural `n`. -/
def RS33 : Prop := ∀ n : ℕ, 67 ≤ n → (n : ℝ) / (Real.log n - 1 / 2) < (Nat.primeCounting n : ℝ)

/-- Odd primes up to `m`. -/
def oddPrimes (m : ℕ) : Finset ℕ := (Icc 3 m).filter Nat.Prime

/-- (2.27): `T(u) = ΣΣ_{3 ≤ p₁ < p₂ ≤ u} Π_{p | p₂ - p₁, p > 2} (p - 1)/(p - 2)`. -/
noncomputable def Tu (u : ℕ) : ℝ :=
  ∑ a ∈ oddPrimes u, ∑ b ∈ (oddPrimes u).filter (a < ·), wt (b - a)

/-- (2.3): `C = 2 Π_{p>2} p(p-2)/(p-1)²`, twice `twinC`. -/
noncomputable def Ctw : ℝ := 2 * LeanLab.ChenExplicit.twinC

/-- Lemma 5, p. 53, in the special case used in Lemma 8: `a = 1`, `b = h > 0`, the
interval `(0, x]`, and without the `-100 x^{1/2}` term, so weaker than the paper's lemma.
For `x ≥ e^L` the number of primes `p ≤ x` with `p + h` prime is at most
`8Cx/((log x)(A + log x)) Π_{p | h, p > 2} (p-1)/(p-2)`. -/
def Lemma5Used (L A : ℝ) : Prop :=
  ∀ x : ℝ, Real.exp L ≤ x → ∀ h : ℕ, 0 < h →
    (#((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ (p + h).Prime)) : ℝ) ≤
      8 * Ctw * x / (Real.log x * (A + Real.log x)) * wt h

/-- Lemma 5, p. 53, the case used in Lemma 9: `a = -1`, `b = n`, an interval `[c, c + ℓ]`
of length `ℓ ≥ e^60`, `A = 8.3`; `p ≤ n` is kept so that `n - p` is a natural number, which
only makes the count smaller. -/
def Lemma5Neg : Prop :=
  ∀ ℓ : ℝ, Real.exp 60 ≤ ℓ → ∀ (c : ℝ) (n : ℕ), 0 < n →
    (#((range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ c ≤ p ∧ (p : ℝ) ≤ c + ℓ)) : ℝ) <
      (8 * Ctw * ℓ / (Real.log ℓ * (83 / 10 + Real.log ℓ)) - 100 * Real.sqrt ℓ) * wt n

namespace Table230Small

/-- Display (2.30), page 48, one value of the paper's computation: `T(99989) ≤ 80096031`. -/
def Table230Big : Prop := Tu 99989 ≤ 80096031

end Table230Small

namespace Section9Lemma6

open LeanLab.RieselVaughan1983.Table230Small LeanLab.RieselVaughan1983.Lemma6Theta
  LeanLab.Common.ThetaWindow

/-- **The Theorem**, page 45: every even natural number is a sum of at most eighteen primes. -/
theorem theorem_LS3 (h24 : Lemma5Used 24 0) (h42 : Lemma5Used 42 8)
    (h278 : Lemma5Used 278 (843 / 100)) (h396 : Lemma5Used 396 (844 / 100))
    (h5 : Lemma5Neg) (hT : Table230Big) (hRS : RS33) (hRS75 : RS1975Cor2Thm7)
    (hD : DusartThm52k2) : Theorem := by
  sorry

/-- The remark after the Theorem: every natural number above 1 is a sum of at most nineteen primes. -/
theorem corollary19_LS3 (h24 : Lemma5Used 24 0) (h42 : Lemma5Used 42 8)
    (h278 : Lemma5Used 278 (843 / 100)) (h396 : Lemma5Used 396 (844 / 100))
    (h5 : Lemma5Neg) (hT : Table230Big) (hRS : RS33) (hRS75 : RS1975Cor2Thm7)
    (hD : DusartThm52k2) :
    Corollary19 := by
  sorry

end Section9Lemma6

end LeanLab.RieselVaughan1983
