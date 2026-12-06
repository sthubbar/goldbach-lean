module

public import LeanLab.AlmostPrimes.DudekUncond2017

/-!
# Proof of the Dudek 2017 entry

The five compared theorems are proved in the lab files under `LeanLab/`.

* `DudekUncond2017.dudek_2017`, Theorem 1 with no hypothesis: even `N` by
  `U1497DudekAll.dudek_even_split`, odd `N` by `DudekOdd12Rebuilt.dudek_odd_from_ap12_013` fed with
  the class bound `TwistedCheb12.ap12LowerFrom_013_1e9`.
* `TwistedCheb12.ap12LowerFrom_013_1e9`: an elementary Chebyshev argument twisted by the real
  characters mod 12. A combination of `log ⌊N/k⌋!` and of character twisted sums of `log n` is
  written as `∑ Λ(d) W(⌊N/d⌋, d)`, the weight `W` depends only on `⌊N/d⌋ mod 720` and `d mod 12`,
  and the kernel check `wcheck_true`, by `decide +kernel`, bounds it on every residue. Stirling type
  bounds from Mathlib then give `θ(N; 12, a) > 0.13 N` for `N ≥ 10⁹`, and Abel summation in
  `AP12Theta` turns this into the prime count.
* `DudekOdd12Rebuilt.dudek_odd_from_ap12_013`: for odd `N > 10⁹` the prime `p` is taken in a class
  `a mod 12` with `a ≡ N + 2 mod 4` and `a ≢ 0, N mod 3`, so neither `4` nor `9` divides `N - p`.
  The primes with `r² ∣ N - p` for a prime `r ≥ 5` lie in one class mod `12r²`; those with
  `r ≤ 2047` are counted by a Brun-Titchmarsh bound proved in the lab from Montgomery's large sieve,
  `LeanLab/PNTPort/LargeSieve/`, and the rest trivially. The total is below `0.124 N / log N`.
  For `N ≤ 10⁹` it uses the kernel check `U1497DudekAll.sqf_upTo_1e9_split`.
* `3 ≤ N ≤ 10⁹`: `LeanLab/Verifications/U1497Split/`. Each of 1011 windows checks with
  `decide +kernel`, on bit vectors, that every `N` in its range is `q + m` with `q` among the first
  16 primes and `m` square-free. The windows sit in 102 modules `W1` to `W102` that import only the
  core only checker `Core.lean`, not Mathlib; `Bridge.lean` proves the core definitions equal to the
  Mathlib ones, and `C1` to `C11` and `Chain.lean` join the windows to `SqfUpTo (10^9)`.
* For even `N ≥ 10⁹`, `DudekFrom1e9.lean` bounds the primes in the classes `N mod r²` for odd
  primes `r` the same way and compares with an explicit Chebyshev bound,
  `LeanLab/ChebyshevExplicit/Psi30.lean`.
* `U1504DudekAll.dudek_all_ap12` and `U1504DudekOdd12.ap12Lower_of_bmor` are kept from version 1
  of the entry, with their hypotheses.

Binary Goldbach is open. AI wrote the Lean code, Claude, Anthropic; it was checked by the Lean
kernel.
-/
