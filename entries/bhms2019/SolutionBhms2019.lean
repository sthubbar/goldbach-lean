module

public import LeanLab.GoldbachAverage.ConverseTheta

/-!
# Proof of the Goldbach average and zero-free half plane entry

`LeanLab/GoldbachAverage/ConverseTheta.lean` proves `zeros_in_strip_of_avgTheta`: from the
average asymptotic, an Abelian step through `Σ G(n) qⁿ = (Σ Λ(n) qⁿ)²` gives
`Σ Λ(n) e^{−nt} = 1/t + O(t^{−θ−ε})`, the Mellin transform is then holomorphic on `Re s > θ`,
and the residue of `ζ'/ζ` rules out a zero there; the functional equation gives the lower bound.
Parts of the analytic number theory of ζ(s) are ported from PrimeNumberTheoremAnd, Apache 2.0,
see `PORTING.md`. AI wrote the Lean code, Claude, Anthropic; it was checked by the Lean kernel.
-/
