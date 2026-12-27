module

public import LeanLab.DensityGoldbach.Decomp408d
public import LeanLab.DensityGoldbach.Alsetri11Vacuity

/-!
# Proof of the Alsetri 2025 entry

`LeanLab/DensityGoldbach/Decomp408d.lean` proves `alsetri_1_1_decomposed`, Theorem 1.1 of A.
Alsetri, *Density ternary Goldbach for primes in a fixed residue class*, arXiv 2505.09648v3, with
no cited hypothesis. `LeanLab/DensityGoldbach/Alsetri11Vacuity.lean` proves `hyp_satisfiable`, a
derived result of this entry, not a result of the paper: the hypotheses of Theorem 1.1 hold for
the set of all primes `≡ 1 mod 3`, by Dirichlet's theorem in Mathlib.

The route is the paper's.
* The local result, the paper's Theorem 1.2 for functions on the reduced residues modulo an odd
  squarefree multiple of `3`, is `alsetri12_proved` in `AlsetriFull`, from the paper's Lemmas 2.1
  and 2.2 and Propositions 3.1 and 3.2.
* The transference principle, the paper's Proposition 4.1, is `alsetri_prop_4_1_decomposed` in
  `Decomp408a`, from the Bohr set smoothing, the stability of the convolution under it and a count
  of sums of three dense sets in `ZMod N`, as in Shao 2012 and Li and Pan 2007.
* The two estimates the paper cites from Green 2005 for the `W`-tricked majorant are proved: the
  pseudorandomness bound is `green62` in `U1484Final`, and the restriction estimate at the
  exponent `5/2` is `restriction_five_halves` in `Decomp408b`.
* The passage from the density of `A` to a function on the residues, `class_one_profile` in
  `Decomp408d`, uses the prime number theorem in progressions, from the lab's Siegel-Walfisz
  theorem.

Parts of the analytic number theory are ported from PrimeNumberTheoremAnd, Apache 2.0, and the
Selberg sieve files are by Arend Mellendijk, see `PORTING.md`. AI agents wrote the other Lean code,
as `PORTING.md` lists; it was checked by the Lean kernel. Binary Goldbach is open.
-/
