module

public import LeanLab.Ricci1937.DecompJ365

/-!
# Proof of the Ricci 1937, Theorem (D) entry

`LeanLab/Ricci1937/DecompJ365.lean` proves `ricciD`, Theorem (D) of G. Ricci, 1937, page 75, for the
five pairs (6, 6), (5, 7), (4, 9), (3, 15) and (2, 366), with no cited hypothesis.

Route. A number below N all of whose prime factors exceed N^(1/(a+1)) has at most a of them, so it
is enough to sift. The upper bound for Z comes from the Selberg sieve. The lower bounds come from
Brun's sieve with nested caps on the number of prime factors in successive ranges; `Head677`,
`Tau23`, `SigmaBar`, `BetaBar` and `Parameters677` hold the numerical bounds for the parameters.

The Selberg sieve files are by Arend Mellendijk, see `PORTING.md`. AI agents wrote the other Lean
code; it was checked by the Lean kernel. Binary Goldbach is open.
-/
