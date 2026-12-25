module

public import Mathlib

/-!
# Togashi and Uchiyama 1964: every large even number is a sum of two almost primes of order 3

A. Togashi and S. Uchiyama, *On the representation of large even integers as sums of two almost
primes. I*, J. Fac. Sci. Hokkaido Univ. Ser. I Math. 18 (1964), 60-68,
https://hdl.handle.net/2115/56055. The Theorem of p. 60: every sufficiently large even `N` is
`n + (N - n)` where `n` and `N - n` each have at most three prime factors, counted with
multiplicity. The result is originally due to A. I. Vinogradov.

The paper proves it in Section 5, pp. 67 and 68, from its Lemma 4 of p. 63, a lower bound for
the sifted set `S₁ = P(N^{1/6})` whose proof the paper only sketches, following Buhštab. Here
Lemma 4 is the named hypothesis `LowerSieveInput Ttwin ε` of both theorems, stated openly in
their types and never assumed globally.
Every other step, including Lemma 5 in an epsilon form (the Selberg upper sieve sum), the bound `I(ε) < 79.3026`,
the `S₃` bound and the counting of Section 5, is proved in the solution.

The target theorems are:
* `LeanLab.AlmostPrimeSums.Decomp1544c.togashiUchiyama_of_lemma4`: there is `ε` with
  `0 < ε < 1/30` such that Lemma 4 at `ε` implies that every large even `N` is `n + (N - n)`
  with `1 < n < N - 1`, `n` coprime to `N`, `Ω(n) ≤ 3` and `Ω(N - n) ≤ 3`;
* `LeanLab.AlmostPrimeSums.Decomp1544c.togashiUchiyama_theorem`: the same conclusion from
  Lemma 4 for every `ε > 0`.

Since `ε` is bound outside the implication, `togashiUchiyama_of_lemma4` is classically equivalent
to `togashiUchiyama_theorem`; its statement does not certify that Lemma 4 at any particular `ε`
suffices.

The printed Lemma 4 has an `O(φ(N)(log log N)²/log³ N)` error term; the `ε` form is weaker, so
the printed lemma implies `LowerSieveInput Ttwin ε` for every `ε > 0`. The coprimality of `n`
and `N` is the extra information of the paper's Section 5. Lean names keep the namespaces of
the lab where the proofs were written. Binary Goldbach is open; nothing here claims it.
-/

@[expose] public section

/-! ### Definitions, restated from `LeanLab/AlmostPrimeSums/TogashiUchiyamaSection5.lean` -/

open Finset

namespace LeanLab.AlmostPrimeSums.TogashiUchiyamaSection5

/-- 1 ≤ n ≤ N with (n, N) = 1. -/
def Aset (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun n => n.Coprime N)

/-- No prime p with p⁶ ≤ N, that is p ≤ z = N^{1/6}, divides n(N - n). -/
def sieved (N n : ℕ) : Prop :=
  ∀ p ∈ range (N + 1), p.Prime → p ^ 6 ≤ N → ¬ p ∣ n * (N - n)

/-- Decidability of `sieved N n`, a bounded statement about primes. -/
instance (N n : ℕ) : Decidable (sieved N n) := by unfold sieved; infer_instance

/-- The sifted set of Lemma 4, S₁ = P(N^{1/6}). -/
def S1set (N : ℕ) : Finset ℕ := (Aset N).filter (sieved N)

end LeanLab.AlmostPrimeSums.TogashiUchiyamaSection5

/-! ### Definitions, restated from `LeanLab/AlmostPrimeSums/TogashiUchiyamaScale.lean` -/

open Finset Real Filter

noncomputable section
namespace LeanLab.AlmostPrimeSums.TogashiUchiyamaScale

/-- The finite product in C_N on p. 61. -/
def Q (N : ℕ) : ℝ := ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 2) / p

/-- T stands for the fixed positive infinite product in C_N on p. 61. -/
def Cpaper (T : ℝ) (N : ℕ) : ℝ := T * Q N / 8

/-- The normalization on p. 62. -/
def Apaper (T : ℝ) (N : ℕ) : ℝ := (2 * exp (2 * eulerMascheroniConstant) * Cpaper T N)⁻¹

/-- The unit M = A_N φ(N)/log² N of Section 5. -/
def M (T : ℝ) (N : ℕ) : ℝ := Apaper T N * N.totient / (log N) ^ 2

/-- P0072 Lemma 4, p. 63, the paper's own lower sieve bound, whose proof the paper only
sketches: eventually for even N, S₁ > (26.4612 - ε) A_N φ(N)/log² N. It is a named hypothesis
of the main theorem, never proved here. -/
def LowerSieveInput (T ε : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    26.4612 * M T N - ε * M T N < (TogashiUchiyamaSection5.S1set N).card

end LeanLab.AlmostPrimeSums.TogashiUchiyamaScale
end

/-! ### Definitions, restated from `LeanLab/AlmostPrimeSums/Decomp1544b.lean` -/

open Finset Real Filter Topology

noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp1544b

/-- T = ∏_{p > 2} (p - 1)²/(p(p - 2)), p. 61. -/
def Ttwin : ℝ :=
  ∏' p : Nat.Primes, (if (p : ℕ) = 2 then 1 else ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)))

end LeanLab.AlmostPrimeSums.Decomp1544b
end

/-! ### Target theorems, from `LeanLab/AlmostPrimeSums/Decomp1544c.lean` and the solution -/

open Finset Real Filter Topology
open scoped ArithmeticFunction.omega

noncomputable section
namespace LeanLab.AlmostPrimeSums.Decomp1544c
open LeanLab.AlmostPrimeSums.TogashiUchiyamaSection5
open LeanLab.AlmostPrimeSums.Decomp1544b LeanLab.AlmostPrimeSums.TogashiUchiyamaScale

/-- **P0072 main theorem from Lemma 4 alone.** There is ε, 0 < ε < 1/30, such that if
Lemma 4, `LowerSieveInput Ttwin ε`, holds then every large even N is n + (N - n) with
1 < n < N - 1, (n, N) = 1, Ω(n) ≤ 3, Ω(N - n) ≤ 3. -/
theorem togashiUchiyama_of_lemma4 :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 30 ∧ (LowerSieveInput Ttwin ε →
      ∀ᶠ N : ℕ in atTop, Even N → ∃ n : ℕ,
        1 < n ∧ n < N - 1 ∧ n.Coprime N ∧ ArithmeticFunction.cardFactors n ≤ 3 ∧
          ArithmeticFunction.cardFactors (N - n) ≤ 3) := by
  sorry

/-- **The Theorem of Togashi and Uchiyama 1964**, p. 60, in the form of Section 5: if Lemma 4
holds in the form `LowerSieveInput Ttwin ε` for every ε > 0, then every large even N is
n + (N - n) with 1 < n < N - 1, (n, N) = 1, Ω(n) ≤ 3 and Ω(N - n) ≤ 3. -/
theorem togashiUchiyama_theorem
    (h : ∀ ε : ℝ, 0 < ε → TogashiUchiyamaScale.LowerSieveInput Decomp1544b.Ttwin ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ n : ℕ,
      1 < n ∧ n < N - 1 ∧ n.Coprime N ∧ ArithmeticFunction.cardFactors n ≤ 3 ∧
        ArithmeticFunction.cardFactors (N - n) ≤ 3 := by
  sorry

end LeanLab.AlmostPrimeSums.Decomp1544c
end
