module

public import LeanLab.Halupczok2012.U1510Final
public import LeanLab.Halupczok2012.Route804

/-!
# Proof of the Halupczok 2012 entry, version 2, conditional on six hypotheses

`LeanLab/Halupczok2012/Route804.lean` proves `Task804Route.theorem2Zeroed_from_printed_inputs`
and `Task804Route.theorem2_from_printed_inputs`, Theorem 1.2 of K. Halupczok, *Goldbach's
problem with primes in arithmetic progressions and in short intervals*, JTNB 25, 2013, repaired,
conditional on six hypotheses. The theorems assume the following, each stated as an explicit
hypothesis; no axioms are added beyond Lean's standard three. Five are displays printed by other
authors: display 6 on p. 531 of Perelli, Pintz and Salerno 1984, `Resplit398c.PPS1984Display6`,
and displays 6 on p. 45, 16 to 18 on p. 47 and 22 on p. 48 of Perelli and Pintz 1993,
`Split398aMajor.ShortSW`, `Split398aMinor.ZeroFreeHyp`, `Split398aMinor.DensityHyp` and
`Split398aMinor.ExplicitFormulaHyp`. The sixth, `Resplit398c.PPS1984Display5`, is a
project-formulated hypothesis, motivated by the Huxley and Iwaniec small conductor input that
display 5 of the 1984 paper invokes without stating it. It is printed in neither paper, this
entry does not derive it from the cited work, and it is an essential hypothesis of both
theorems.

Route. Displays 5 and 6 give the uniform Bombieri theorem in short intervals through the proved
reduction to primitive characters, display 4, in `Display4Proof398c` and `V2Conditional1208`,
hence the paper's Theorem 2.1, `Theorem3`. On the Perelli and Pintz side the major arc energy,
display 4 of p. 44, comes from display 6 of p. 45 in `Split398aMajor`, and the minor arc
energy, displays 3 and 5 of p. 44, from displays 16 to 18 and 22 in `Split398aMinor` and the
`Minor*804` files, with the error placement of display 20 on p. 47; together they give the
Goldbach mean square for `H = Y^{1/3+ε}` with every `0 < ε < 1/3`, hence the paper's Theorem 2.3, `Theorem5`.
`U1462Tails` then proves both forms of Theorem 1.2 from `Theorem3` and `Theorem5`.

`LeanLab/Halupczok2012/U1510Final.lean` keeps the four compared theorems of version 1,
`theorem2Zeroed_U1510` and `theorem2_U1510` from `PPS1984Remark` and `PP1993Goldbach`, and
`theorem3_of_remark` and `theorem5_of_PP1993`. AI agents wrote the Lean code, Claude by Anthropic, OpenAI Codex agents and an Open Math OS
agent on DeepSeek V4.1 Flash; it was checked by the Lean kernel. Binary Goldbach is open.
-/
