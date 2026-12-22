module

public import Mathlib

/-!
# Cesàro average in short intervals for Goldbach numbers

A. Languasco and A. Zaccagnini, *Cesàro average in short intervals for Goldbach numbers*,
Proc. Amer. Math. Soc. 145 (2017), pages 4175 to 4186, arXiv 1606.00869v2, Theorem 1
and Theorem 2. Let `R(n) = Σ_{h+k=n} Λ(h) Λ(k)`, and let `N`, `H` be integers with `N ≥ 2` and
`1 ≤ H ≤ N`. Under the Riemann hypothesis:

* `theorem1P_proved`, Theorem 1:
  `Σ_{n=N−H}^{N+H} R(n) (1 − |n−N|/H) = H N − (2/H) Σ_ρ ((N+H)^{ρ+2} − 2N^{ρ+2} + (N−H)^{ρ+2}) /
  (ρ(ρ+1)(ρ+2)) + O(N (log(2N/H))² + H (log N)² log(2H))`;
* `theorem2a_proved`, Theorem 2 eq. (2): uniformly for `y ∈ [−H, H)`, the sum over
  `N−H ≤ n ≤ N+y` of `e^{−n/N} (R(n) − (2ψ(n) − n)) (1 − |n−N|/H)` is
  `O(N (log N)² log(2H))`;
* `theorem2bP_proved`, Theorem 2 eq. (3): at `y = H` the same sum is `O(N (log(2N/H))²)`;
* `lz_cesaro_zeroSum_summable`, unconditional: the sum over zeros in Theorem 1 converges
  absolutely, so it is not Lean's junk value `0`.

The Riemann hypothesis is Mathlib's `RiemannHypothesis`, an explicit hypothesis of the three
theorems. Each `O` term is one constant `K` for all `N`, `H` in the range. Binary Goldbach is
open and is not claimed: these are averages, and `R n > 0` only gives two prime powers.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt Chebyshev

noncomputable section
namespace LeanLab.LZCesaroShort

/-- `R(n) = ∑_{h + k = n} Λ(h) Λ(k)`, the paper's counting function. Same as
`GoldbachAverage.G`. -/
def R (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, Λ p.1 * Λ p.2

/-- The short-interval Cesàro weight `1 - |n - N| / H` of Theorem 1. -/
def w (N H n : ℕ) : ℝ := 1 - |(n : ℝ) - N| / H

/-- `∑_{n = N-H}^{N+H} R(n) (1 - |n - N|/H)`, the left side of Theorem 1. -/
def cesaro (N H : ℕ) : ℝ := ∑ n ∈ Icc (N - H) (N + H), w N H n * R n

/-- Nontrivial zeros of ζ: zeros in the open critical strip. Copy of
`GoldbachAverage.NontrivialZero`. -/
def NontrivialZero : Type := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- `Σ_ρ m(ρ) f(ρ)` with multiplicity `m(ρ)`. Copy of `GoldbachAverage.zeroSum`. -/
def zeroSum (f : ℂ → ℂ) : ℂ :=
  ∑' ρ : NontrivialZero, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * f ρ.1

/-- `S = Σ_ρ ((N+H)^{ρ+2} - 2 N^{ρ+2} + (N-H)^{ρ+2}) / (ρ(ρ+1)(ρ+2))`, the paper's `S`
of Section 5, the second difference term. -/
def ZH (N H : ℕ) : ℂ :=
  zeroSum (fun ρ => (((N : ℂ) + H) ^ (ρ + 2) - 2 * (N : ℂ) ^ (ρ + 2) + ((N : ℂ) - H) ^ (ρ + 2))
    / (ρ * (ρ + 1) * (ρ + 2)))

/-- The paper's eq. (2) and (3) sum, with `y` real: `∑_{N-H ≤ n ≤ N+y}
e^{-n/N} (R(n) - (2ψ(n) - n)) (1 - |n - N|/H)`. -/
def wsum (N H : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Icc (N - H) (N + H)).filter (fun n : ℕ => (n : ℝ) ≤ N + y),
    Real.exp (-(n : ℝ) / N) * (R n - (2 * ψ n - n)) * w N H n

/-- Theorem 2 eq. (2): uniformly for real `y ∈ [-H, H)`, the partial weighted sum is
`≪ N (log N)² log(2H)`. -/
def Theorem2a : Prop :=
  ∃ K : ℝ, ∀ N H : ℕ, 2 ≤ N → 1 ≤ H → H ≤ N → ∀ y : ℝ, -(H : ℝ) ≤ y → y < H →
    |wsum N H y| ≤ K * N * Real.log N ^ 2 * Real.log (2 * H)

/-- Theorem 1 as printed, v1 and v2 p. 2: error `N (log(2N/H))² + H (log N)² log(2H)`. -/
def Theorem1P : Prop :=
  ∃ K : ℝ, ∀ N H : ℕ, 2 ≤ N → 1 ≤ H → H ≤ N →
    ‖((cesaro N H : ℝ) : ℂ) - (H : ℂ) * N + 2 / (H : ℂ) * ZH N H‖
      ≤ K * (N * Real.log (2 * (N : ℝ) / H) ^ 2 + H * Real.log N ^ 2 * Real.log (2 * H))

/-- Theorem 2 eq. (3) as printed: the full sum, `y = H`, is `≪ N (log(2N/H))²`. -/
def Theorem2bP : Prop :=
  ∃ K : ℝ, ∀ N H : ℕ, 2 ≤ N → 1 ≤ H → H ≤ N →
    |wsum N H H| ≤ K * N * Real.log (2 * (N : ℝ) / H) ^ 2

/-- The sum over zeros in Theorem 1 converges absolutely for all integers `H ≤ N`. -/
theorem lz_cesaro_zeroSum_summable (N H : ℕ) (hHN : H ≤ N) :
    Summable (fun ρ : NontrivialZero => (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      ((((N : ℂ) + H) ^ (ρ.1 + 2) - 2 * (N : ℂ) ^ (ρ.1 + 2) + ((N : ℂ) - H) ^ (ρ.1 + 2))
        / (ρ.1 * (ρ.1 + 1) * (ρ.1 + 2)))) := by
  sorry

/-- **Theorem 1** of Languasco and Zaccagnini, under the Riemann hypothesis. -/
theorem theorem1P_proved (hRH : RiemannHypothesis) : Theorem1P := by
  sorry

/-- **Theorem 2, eq. (2)**, under the Riemann hypothesis. -/
theorem theorem2a_proved (hRH : RiemannHypothesis) : Theorem2a := by
  sorry

/-- **Theorem 2, eq. (3)**, under the Riemann hypothesis. -/
theorem theorem2bP_proved (hRH : RiemannHypothesis) : Theorem2bP := by
  sorry

end LeanLab.LZCesaroShort
