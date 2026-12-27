module

public import LeanLab.LanguascoPerelli1996.Decomp597a

/-!
# Proof of the Languasco and Perelli 1996, Theorem 2 entry

`LeanLab/LanguascoPerelli1996/Decomp597a.lean` proves `theorem2_decomposed`, Theorem 2 of A.
Languasco and A. Perelli, Mathematika 43, 1996, page 350. Its definitions are in `Theorem2Data597`.

Route, Section 2 of the paper. The number of weighted representations is split into a truncated
singular series on the major arcs and two error terms. The minor arc part is bounded by the assumed
mean square (5) and a large sieve type inequality, the major arc part by the Generalized Riemann
Hypothesis, and the tail of the singular series by divisor moments. `Arithmetic597` holds the choice
of the cutoff. The sum of squares of the errors over the short interval then bounds the number of
exceptions.

Parts of the analytic number theory are ported from PrimeNumberTheoremAnd and formal-math, both
Apache 2.0, see `PORTING.md`. AI agents wrote the other Lean code; it was checked by the Lean
kernel. Binary Goldbach is open.
-/
