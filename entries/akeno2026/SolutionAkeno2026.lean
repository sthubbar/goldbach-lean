module

public import LeanLab.Akeno2026.Decomp86

/-!
# Proof of the Akeno 2026 entry

`akeno_thm2_1_printed` is Theorem 2.1 of M. Akeno, *On the level of distribution of Goldbach
primes and its applications*, arXiv 2606.29559v1, equation (2) on page 4, with the printed
first term `D/q`. Its proof is the inner term of the lab's root
`LeanLab.Akeno2026.Decomp86.akeno_thm2_1_assembled`, in `LeanLab/Akeno2026/Decomp86.lean`, which
proves this printed form and then weakens it to the lab's `ExpSumBound` with first term `D²/q`.
`localization22` is Lemma 2.2, equation (3); `lemma23` is Lemma 2.3, equation (5), and
`counting24` is Lemma 2.4, equation (6); `typeI7` and `typeII8` are the Type I and Type II
estimates (7) and (8); `vaughan_transfer` is the paper's proof of Theorem 2.1 from (7) and (8)
by Vaughan's identity. Every one is proved; there is no hypothesis beyond those of the theorem.
AI agents wrote the Lean code, Codex, DeepSeek and Claude, as `PORTING.md` lists.
Binary Goldbach is open; nothing here claims it.
-/

@[expose] public section

namespace LeanLab.Akeno2026.Decomp86
open Real Finset
open scoped ContDiff

/-- Theorem 2.1 of Akeno 2026, equation (2) on page 4, as printed: the proof of the lab root
`akeno_thm2_1_assembled` before its last weakening step. -/
theorem akeno_thm2_1_printed : ExpSumBoundPrinted := by
  have hc : Counting24 := counting24 lemma23
  exact vaughan_transfer (typeI7 localization22 hc) (typeII8 localization22 hc)

end LeanLab.Akeno2026.Decomp86
