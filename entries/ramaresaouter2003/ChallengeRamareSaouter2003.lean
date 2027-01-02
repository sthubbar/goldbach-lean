module

public import Mathlib

/-!
# Short effective intervals containing primes

O. Ramaré and Y. Saouter, *Short effective intervals containing primes*, J. Number Theory 98,
2003, pages 10 to 33.

* `LeanLab.RamareSaouter2003.Entry.theorem4`: Theorem 4, page 17, for the test functions
  `f_m(t) = (4t(1-t))^m` of display (19) that the paper uses for its Table 1. Under explicit
  conditions on the parameters it bounds `θ(Y) - θ(Y')` from below on a short interval.
* `LeanLab.RamareSaouter2003.Entry.theorem2_row1`: Theorem 2 with the first row of Table 1: for
  every real `x ≥ 10^20` the interval `]x (1 - 1/81353847), x]` contains a prime.
* `LeanLab.RamareSaouter2003.Entry.theorem3`: Theorem 3: for every real `x > 10726905041` the
  interval `]x (1 - 1/28314000), x]` contains a prime.

The theorems assume the following, each stated as an explicit hypothesis; no axioms are added
beyond Lean's standard three:
* `MVBrunTitchmarsh`: Montgomery and Vaughan, The large sieve, Mathematika 20, 1973, Theorem 2;
* `SchoenfeldPT 0.998697 1.001093`: Schoenfeld, Sharper bounds for the Chebyshev functions II,
  Math. Comp. 30, 1976, Theorem 6*, displays (5.3*) and (5.4*);
* `RHUpTo 3300000000`: the zeros of zeta with ordinate up to `3.3 * 10^9` lie on the critical line,
  the computation of Wedeniwski the paper uses; Platt and Trudgian 2021 reach `3 * 10^12`;
* `RosserCount`: Rosser, Amer. J. Math. 63, 1941, Theorem 19, the count of zeros up to height `T`;
* for Theorem 3 only, `ChainCert`: a chain of primes from at least `10^20` down to at most
  `10726905041`, each larger than `1 - 1/28314000` times the one before. This is an additional
  assumption motivated by the computation of Sections 7 and 8 of the paper; the paper's text does
  not establish it.

Binary Goldbach is open and is not claimed.
-/

@[expose] public section

namespace LeanLab.RamareSaouter2003.Thm4Parts

open Real Chebyshev Finset

/-- **Montgomery-Vaughan 1973, Theorem 2.** For real `x > 0` and `y > 1`, the number of primes
in `]x, x + y]` is less than `2 y / log y`. A hypothesis of the theorems. -/
def MVBrunTitchmarsh : Prop :=
  ∀ x y : ℝ, 0 < x → 1 < y →
    ((((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℕ) : ℝ) < 2 * y / Real.log y

/-- **Schoenfeld's bounds (11)**, with constants `cl` and `cu`:
`ψ(Z) - θ(Z) ≥ cl √Z` for `Z ≥ 121` and `ψ(Z) - θ(Z) ≤ cu √Z + 3 Z^(1/3)` for `Z > 0`.
A hypothesis of the theorems; the paper uses `cl = 0.998697`, `cu = 1.001093`. -/
def SchoenfeldPT (cl cu : ℝ) : Prop :=
  (∀ Z : ℝ, 121 ≤ Z → cl * √Z ≤ ψ Z - θ Z) ∧
    (∀ Z : ℝ, 0 < Z → ψ Z - θ Z ≤ cu * √Z + 3 * Z ^ (1 / 3 : ℝ))

end LeanLab.RamareSaouter2003.Thm4Parts

namespace LeanLab.RamareSaouter2003.L3Zeta

open Complex

local notation "ζ" => riemannZeta

/-- **RH verified to height `T0`.** A hypothesis of the theorems. -/
def RHUpTo (T0 : ℝ) : Prop :=
  ∀ ρ : ℂ, ζ ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2

end LeanLab.RamareSaouter2003.L3Zeta

namespace LeanLab.RamareSaouter2003.Smooth
open Real

/-- A chain of primes, as a condition on consecutive terms: a sequence of primes p_0, ..., p_N with
p_0 at or above the top U, p_N at or below the bottom L, decreasing, each step
p_{k+1} > p_k (1 - 1/Δ). This is an additional assumption of Theorem 3, motivated by the
computation of Sections 7 and 8 of the paper and not established by the paper's text. The paper,
pp. 25 and 26, describes informally a sequence with p_0 > 10^20 and asks that for every integer X
with x0 < X <= 10^20 some p_k lies in ]X(1 - 1/Δ), X]. Its printed algorithm starts from X = 10^20
and continues from X = Y - 1 after a prime Y, which gives only p_{k+1} > (p_k - 1)(1 - 1/Δ) and no
starting prime at or above 10^20. The ratio condition here covers every real x with L < x < U. -/
def ChainCert (L U Δ : ℝ) : Prop :=
  ∃ (N : ℕ) (p : ℕ → ℕ), (∀ k ≤ N, (p k).Prime) ∧ U ≤ (p 0 : ℝ) ∧ (p N : ℝ) ≤ L ∧
    ∀ k < N, (p k : ℝ) * (1 - 1 / Δ) < p (k + 1) ∧ p (k + 1) < p k

/-- The test function (19). -/
noncomputable def fm (m : ℕ) (t : ℝ) : ℝ := (4 * t * (1 - t)) ^ m

/-- v(f, a) = ∫_0^a f + ∫_{1-a}^1 f, the paper's v. -/
noncomputable def v (f : ℝ → ℝ) (a : ℝ) : ℝ := (∫ t in (0 : ℝ)..a, f t) + ∫ t in (1 - a)..1, f t

/-- (4), p. 15: s_m(T) = {(1/(m π))(log(T/2π) + 1/m) + (1.34/T)(2 log(T/2π) + 1)}{1 + 10^-5}. -/
noncomputable def sm (m : ℕ) (T : ℝ) : ℝ :=
  ((1 / (m * π)) * (Real.log (T / (2 * π)) + 1 / m) +
    1.34 / T * (2 * Real.log (T / (2 * π)) + 1)) * (1 + 1 / 10 ^ 5)

/-- (8): w(f_m, a) = v(f_m, a)/||f_m||_1. -/
noncomputable def w (m : ℕ) (a : ℝ) : ℝ := v (fm m) a / ∫ t in (0 : ℝ)..1, fm m t

/-- (6): μ*_m(f_m) = ||f_m^(m)||_1/||f_m||_1. -/
noncomputable def muStar (m : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, |iteratedDeriv m (fm m) t|) / ∫ t in (0 : ℝ)..1, fm m t

/-- Theorem 4, p. 17: α3^-1 = (0.99 - 1.0007 α1 - (2.001/α4) w(f, a) - 0.0326/α2)/2.0012. -/
noncomputable def alpha3inv (m : ℕ) (α1 α2 α4 a : ℝ) : ℝ :=
  (0.99 - 1.0007 * α1 - 2.001 / α4 * w m a - 0.0326 / α2) / 2.0012

/-- Theorem 4, p. 18: u = (1.0001/T)(α3 μ*_m(f_m)/m^m · T (s_m(T)/√Y + (s_m(T0)/2)(T/T0)^m))^(1/(m+1)). -/
noncomputable def uRS (m : ℕ) (α1 α2 α4 a Y T T0 : ℝ) : ℝ :=
  1.0001 / T * ((1 / alpha3inv m α1 α2 α4 a) * muStar m / (m : ℝ) ^ m * T *
    (sm m T / √Y + sm m T0 / 2 * (T / T0) ^ m)) ^ ((1 : ℝ) / (m + 1))

/-- Theorem 4 of the paper for the test function f = f_m of (19), as a statement. `NT` is the
zero counting function N(T) of (3) and `T0` the height to which RH is assumed verified; the paper's
proof uses RH to T0, Lemma 1 from Rosser, Brun-Titchmarsh by Montgomery-Vaughan and Schoenfeld's
ψ - θ bounds (11). -/
def Theorem4Fm (NT : ℝ → ℝ) (T0 : ℝ) : Prop :=
  ∀ (m : ℕ) (α1 α2 α4 a Y T : ℝ), 2 ≤ m → 0 < α1 → 1 ≤ α2 → 1 / 2 ≤ α4 → α4 ≤ 1 →
    0 ≤ a → a ≤ 1 / 2 → 0 < alpha3inv m α1 α2 α4 a → 2 * 10 ^ 12 ≤ Y → 1000 ≤ T →
    2 * NT T ≤ α1 * √Y →
    m * uRS m α1 α2 α4 a Y T T0 ≤ 0.0001 →
    α2 ≤ uRS m α1 α2 α4 a Y T T0 * √Y →
    Y ^ α4 ≤ uRS m α1 α2 α4 a Y T T0 * Y → T ≤ T0 →
    uRS m α1 α2 α4 a Y T T0 * Y / (101 * (1 - w m a)) ≤
      Chebyshev.theta Y - Chebyshev.theta (Y * ((1 + m * uRS m α1 α2 α4 a Y T T0 * a) /
        (1 + m * uRS m α1 α2 α4 a Y T T0 * (1 - a))) * Real.exp (-uRS m α1 α2 α4 a Y T T0))

end LeanLab.RamareSaouter2003.Smooth

namespace LeanLab.RamareSaouter2003.Entry

open Real LeanLab.RamareSaouter2003.Smooth LeanLab.RamareSaouter2003.Thm4Parts
  LeanLab.RamareSaouter2003.L3Zeta

/-- `N(T)`: the number of zeros `ρ` of the Riemann zeta function with `0 < Re ρ < 1` and
`0 < Im ρ ≤ T`, counted with multiplicity: a zero of order `k` gives the pairs
`(ρ, 0), ..., (ρ, k - 1)`. -/
noncomputable def zeroCount (T : ℝ) : ℝ :=
  (Set.ncard {z : ℂ × ℕ | riemannZeta z.1 = 0 ∧ 0 < z.1.re ∧ z.1.re < 1 ∧ 0 < z.1.im ∧
    z.1.im ≤ T ∧ z.2 < analyticOrderNatAt riemannZeta z.1} : ℝ)

/-- **Rosser 1941, Theorem 19**, for the true zero count, in the form quoted by Brent, Platt and
Trudgian, J. Number Theory 238 (2022), Lemma 1, for `T ≥ 1000`. -/
def RosserCount : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    |zeroCount T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 + 0.2 / T

/-- **Theorem 4**, pp. 17 to 20, for `f = f_m` and the true zero count, with `T0 = 3.3 * 10^9`. -/
theorem theorem4 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount) : Theorem4Fm zeroCount 3300000000 := by
  sorry

/-- **Theorem 2, first row of Table 1**: a prime in `]x (1 - 1/81353847), x]` for `x ≥ 10^20`. -/
theorem theorem2_row1 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount) :
    ∀ x : ℝ, (10 : ℝ) ^ 20 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 81353847) < p ∧ (p : ℝ) ≤ x := by
  sorry

/-- **Theorem 3**: a prime in `]x (1 - 1/28314000), x]` for every real `x > 10726905041`. The
hypothesis `hc` is an additional assumption motivated by the computation of Sections 7 and 8 of the
paper; the paper's text does not establish it. -/
theorem theorem3 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount)
    (hc : ChainCert 10726905041 ((10 : ℝ) ^ 20) 28314000) :
    ∀ x : ℝ, 10726905041 < x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 28314000) < p ∧ (p : ℝ) ≤ x := by
  sorry

end LeanLab.RamareSaouter2003.Entry
