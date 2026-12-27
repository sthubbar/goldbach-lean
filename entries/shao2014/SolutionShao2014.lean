module

public import LeanLab.DensityGoldbach.Decomp408e
public import LeanLab.DensityGoldbach.SharpDensity
public import LeanLab.DensityGoldbach.U1506Vacuity

/-!
# Proof of the Shao 2014 entry

`LeanLab/DensityGoldbach/Decomp408c.lean` proves `shao_1_1_decomposed`, Theorem 1.1 of X. Shao,
*A density version of the Vinogradov three primes theorem*, arXiv 1206.6139v2.
`Decomp408b.lean` proves `shao_1_3_decomposed`, its Theorem 1.3, and `Decomp408e.lean` proves
`liPan_decomposed`, Theorem 1.1 of H. Li and H. Pan, arXiv math/0701240v3, which Shao quotes as
Theorem 1.2. `SharpDensity.lean` proves `shao_sharp`, the remark that `5/8` is best possible, with
the primes `1, 2, 4, 7, 13 mod 15`. `U1506Vacuity.lean` proves `lowerDensityRes_P`, a derived
result of this entry: all primes have density `1` in every reduced class, by Dirichlet's theorem
in Mathlib. No theorem has a cited hypothesis.

Route for the three density theorems, Shao's Sections 2 to 4: a local statement in `ZMod m` with
`m` odd and squarefree, lifted to the primes by the transference principle and the `W`-trick.
* Local statements: Shao's Proposition 1.4 in `Prop14Full`, his Proposition 1.6 in `Prop16`, and
  Li and Pan's Corollary 2.1 in `LiPanCor21`.
* Transference principle, Shao's Proposition 4.1: `Decomp408a`, from Bohr set smoothing in
  `Smoothing408`, Fourier stability in `Stability408`, and a Pollard type count of
  representations in `Counting408`.
* Restriction estimate at the exponent `5/2`, Green's Lemma 6.6: `Restriction408`, by a high
  moment of the Ramanujan majorant.
* Density hypotheses turned into residue profiles, and the lift to integers: `Decomp408b`,
  `Decomp408c`, `Decomp408e`, from the lab's Siegel-Walfisz theorem and prime number theorem.

Parts of the analytic number theory are ported from PrimeNumberTheoremAnd, Apache 2.0, and the
Selberg sieve files are by Arend Mellendijk, see `PORTING.md`. AI agents wrote the other Lean
code, `PORTING.md` says which; it was checked by the Lean kernel. Binary Goldbach is open.
-/
