module

public import LeanLab.LPZ2007.Decomp407a

/-!
# Proof of the Jutila 1977 zero density entry

`LeanLab/LPZ2007/Decomp407a.lean` proves `jutila_decomposed : JutilaBound`, following M. Jutila,
On Linnik's constant, Math. Scand. 41, 1977, pages 46 to 54:
* `Extraction637` selects zeros of each L-function whose heights are separated by `1 / log (P² T)`,
  at the cost of a factor of size `H + 1`, from a local count of zeros;
* `SPLIT_Density637_837` proves that a Dirichlet polynomial with pseudocharacters detects each
  selected zero, and bounds the averaged Gram form in the inequality of Halász;
* the files named `Graham` prove the bound for the Barban and Vehov weights, S. Graham, An asymptotic
  estimate related to Selberg's sieve, J. Number Theory 10, 1978, page 84, display 5;
* `BHP1997/Decomp530a` proves the convexity bound for L-functions after H. Rademacher;
* for moduli up to `2` the set of zeros is empty once `X` is large, by finiteness.
AI wrote the Lean code; it was checked by the Lean kernel.
-/
