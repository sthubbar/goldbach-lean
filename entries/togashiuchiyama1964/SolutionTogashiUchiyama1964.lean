module

public import LeanLab.AlmostPrimeSums.Decomp1544c

/-!
# Proof of the Togashi and Uchiyama 1964 entry

`LeanLab/AlmostPrimeSums/Decomp1544c.lean` proves `togashiUchiyama_of_lemma4`: there is `ε`
with `0 < ε < 1/30` such that Lemma 4 of p. 63, `LowerSieveInput Ttwin ε`, implies that every
large even `N` is `n + (N - n)` with `1 < n < N - 1`, `(n, N) = 1`, `Ω(n) ≤ 3` and
`Ω(N - n) ≤ 3`. The Section 5 assembly is `TogashiUchiyamaScale.section5_of_two_sieve_inputs`;
the summed upper sieve bound of Lemma 5 is `upperSieveInput_of_leaves`, by the Selberg sieve of
`LeanLab/PNTSieve/` (ported from PrimeNumberTheoremAnd, Apache 2.0) with Lemma 3 and the Mertens
estimates; the bound `I(ε) < 79.3026` is in `TogashiUchiyamaConvex` and
`TogashiUchiyamaEpsilon`; the `S₃` bound is in `S3Bound`, `S3Asymptotic` and `S3Small`.

The wrapper `togashiUchiyama_theorem` below takes Lemma 4 for every `ε > 0` and applies the
root at the `ε` it supplies. AI wrote the lab's Lean code and did the port, Claude, Anthropic,
and OpenAI Codex. Binary Goldbach is open; nothing here claims it.
-/

@[expose] public section

open Filter

namespace LeanLab.AlmostPrimeSums.Decomp1544c

/-- **The Theorem of Togashi and Uchiyama 1964**, p. 60, in the form of Section 5: if Lemma 4
holds in the form `LowerSieveInput Ttwin ε` for every ε > 0, then every large even N is
n + (N - n) with 1 < n < N - 1, (n, N) = 1, Ω(n) ≤ 3 and Ω(N - n) ≤ 3. -/
theorem togashiUchiyama_theorem
    (h : ∀ ε : ℝ, 0 < ε → TogashiUchiyamaScale.LowerSieveInput Decomp1544b.Ttwin ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ n : ℕ,
      1 < n ∧ n < N - 1 ∧ n.Coprime N ∧ ArithmeticFunction.cardFactors n ≤ 3 ∧
        ArithmeticFunction.cardFactors (N - n) ≤ 3 := by
  obtain ⟨ε, hε, -, himp⟩ := togashiUchiyama_of_lemma4
  exact himp (h ε hε)

end LeanLab.AlmostPrimeSums.Decomp1544c
