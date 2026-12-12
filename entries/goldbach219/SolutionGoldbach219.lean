module

public import LeanLab.Routes.U1556SweepB

/-!
# Proof of the Goldbach numbers in intervals of length 2.19 log² x entry, CONDITIONAL

`LeanLab/Routes/U1556SweepB.lean` proves `goldbach_219_all`: for every real `x ≥ 4` a sum of two
odd primes lies in `(x, x + 2.19 (log x)²]`, CONDITIONAL ON three hypotheses taken as arguments,
never as axioms: `ZetaZeroFamily`, which states RH, the zeros of ζ with multiplicity in symmetric
truncations, and the cited inputs `ExplicitA`, `HadamardKa (3/2)`, `BPTN` and `Ordinates14`;
`hT`, Schoenfeld 1976 Theorem 10; and `hEv`, the even Goldbach check to `4·10¹⁸`.

Route: the method of Chirre and Hagen with the weight `exp(-(3/2)|v|)`. The diagonal bound with
constant 1.0068 is `ChirreHagen2025.U6806.diag_u6806`, from `BPTN` and `Ordinates14`; the
weighted θ mean square is `weightedJθa_of_explicit`; the pairing at the centre `x/2` is
`goldbach_219_of_weighted_a` for `x > 2·10¹⁸`, and `hEv` covers `x ≤ 2·10¹⁸`.

AI wrote the Lean code, Claude, Anthropic; it was checked by the Lean kernel. Binary Goldbach is
open.
-/
