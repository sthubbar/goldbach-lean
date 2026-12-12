module

public import LeanLab.Routes.GoldbachShortC

/-!
# Proof of the Goldbach numbers in intervals shorter than log² x entry, CONDITIONAL

`LeanLab/Routes/GoldbachShortC.lean` proves `goldbach_c_all`: for every real `x ≥ 4` and every
`K` with `9/4 ≤ K ≤ 5/2` an even sum of two primes lies in
`(x, x + (log x - 2 log log x)² + K log x]`, and `goldbach_c_nine_quarters`, the case `K = 9/4`.
Both are CONDITIONAL ON hypotheses taken as arguments, never as axioms: `RiemannHypothesis`;
Schoenfeld's bounds `SchoenfeldTheta` and `SchoenfeldPsi`; `RHZeros`, the conjunction of
`ExplicitFormulaPsi`, `WeilR`, `WeilEn`, `ZeroCount` and `NoLowZeros`; the even Goldbach check
`GoldbachVerifiedUpTo (4 * 10 ^ 18)`; `Chandee`; `SincLogMoments`; `L4`; `L2`.

Route: `LeanLab/Vendor/GoldbachRH/` is A. Vynohradov's Lean development for the length `log² x`
(MIT licence, `THIRD_PARTY/GoldbachRH-LICENSE`; the script T row of Proposition 13 by
A. Bhojanapalli, the first moment cover refinement due to He Li). `LeanLab/Routes/GoldbachSub/`
reruns three of its steps with the relative length `δ` free in `[2/x, log² x/x]`: the prime power
row `primePowerG`, the weighted mean square `wmsG` and the script T row `tRowG_of_cited`, which
give `masterG`. `RangeG.lean` proves the range inequality `range_A` for
`H = (log x - 2 log log x)² + K log x` and `log x ≥ 42.8`; the Goldbach check covers
`x < 3.9·10¹⁸`.

AI wrote the Lean code of `LeanLab/Routes/`, Claude, Anthropic; it was checked by the Lean kernel.
Binary Goldbach is open.
-/
