module

public import LeanLab.RamareSaouter2003.Entry

/-!
# Proof of the Ramaré and Saouter 2003, Theorems 2, 3 and 4 entry

`LeanLab/RamareSaouter2003/Entry.lean` proves the three compared theorems of O. Ramaré and Y.
Saouter, *Short effective intervals containing primes*, J. Number Theory 98, 2003, from the
published inputs named in the Challenge and, for Theorem 3, the additional assumption `ChainCert`.

Route, as in the paper. The explicit formula for psi, integrated against f_m on two scales, gives a
sum over the zeros of zeta, `Decomp378d` and `Decomp290c`. Zeros up to height T lie on the critical
line and are counted by Rosser's theorem, `Decomp359f`; the others are bounded through m
integrations by parts, `CountConvergence359`. This is display (15), `Decomp290a`. With Schoenfeld's
bounds and the Brun-Titchmarsh inequality it gives Theorem 4, `Theorem4Literal`. `Theorem2Row1`
checks the first row of Table 1 in exact rational arithmetic, with `MuStarLower` for the L1 norm of
the derivative of f_48. `Theorem3Smooth` joins that row to the chain `ChainCert`, which is
assumed.

Parts of the analytic number theory are ported from PrimeNumberTheoremAnd, Apache 2.0, see
`PORTING.md`. AI agents wrote the other Lean code; it was checked by the Lean kernel. Binary
Goldbach is open.
-/
