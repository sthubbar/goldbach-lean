# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Halupczok 2012 entry needs. AI
agents wrote the lab files: Claude by Anthropic, and, among the authors of some version 2
files, OpenAI Codex agents and an Open Math OS agent on DeepSeek V4.1 Flash. Binary Goldbach is open; nothing here claims
it.

Version 2 adds the route of `LeanLab.Halupczok2012.Route804` at lab commit
ea05ddf4e2eb990d5e38267f82e6c86a3b5e5e1d. Its import closure in the lab is unchanged since
commit 804160f7d6, on which the lab's design decision for this route was made. Version 1 had 16
modules, the import closure of `LeanLab.Halupczok2012.U1510Final`; all 16 are kept with no change to any declaration,
so the four compared theorems of version 1 still hold. The entry now has 103 modules and about
38000 lines.

## Where the files come from

* The 16 files of version 1, `Halupczok2012/Statements`, `NonCoprime`, `U1439Combin`,
  `U1439Thm2Reduction`, `U1452MainTermMV`, `U1457SingSeries`, `U1460SingSeriesProof`,
  `U1460Reduction`, `U1462Analytic`, `U1462Pointwise`, `U1462Tails`, `U1493Theorem5Min`,
  `U1495PPS`, `U1496PP`, `U1510Final` and `PrimePowerWindow/Count`, are as in
  version 1, except for the comment-only revision of `NonCoprime` noted below. Their changes from the lab are listed in the version 1 section below.
* Files already ported to v4.35.0-rc3 for other entries of this repository were copied
  unchanged from those entries, so that each port is the same in every entry:
  - from `entries/alsetrishao2024`: `PNTSieve/AuxResults`, `Basic`, `BrunTitchmarsh`,
    `Selberg` and `SelbergBounds`, ported from PrimeNumberTheoremAnd, the Selberg sieve files
    by Arend Mellendijk; `PNTPort/StrongPNT/` with `Auxiliary`, `EulerMaclaurin`, `Fourier`,
    `MediumPNT`, `MellinCalculus`, `Rectangle`, `ResidueCalcOnRectangles`, `SmoothExistence`,
    `Sobolev`, `StrongPNT`, `ZetaBounds`, `ZetaConj`, `Tactic/AdditiveCombination`,
    `Tactic/LinearCombinationPrime`, `Mathlib/Algebra/Notation/Support` and
    `Mathlib/Analysis/SpecialFunctions/Log/Basic`, ported from PrimeNumberTheoremAnd commit
    c39a751132c88b6e8080b74c74023fd95b3d8be0; and the lab files `PNTPort/BV/Helpers`,
    `PNTPort/LargeSieve/Basic`, `PNTPort/DirichletZF/Growth` and `PNTPort/DirichletZF/LogDeriv`;
  - from `entries/bhowmikgrimmelt2026`: the lab files `PNTPort/Gallagher/Basic`,
    `PNTPort/DirichletZF/U1482Jensen`, `ExceptionalSet/WindowParseval264` and
    `ExceptionalSet/WeightedGallagher264`.
  Each ported file carries its notice, and the repository NOTICE now lists this entry's
  `PNTPort/StrongPNT/` and `PNTSieve/` folders. `PNTPort/StrongPNT/Auxiliary.lean` keeps its
  upstream line, Copyright (c) 2024 Michael Stoll, and
  `PNTPort/StrongPNT/Tactic/AdditiveCombination.lean` keeps its upstream line, Copyright (c)
  2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather Macbeth.
* The other 58 files were converted from the lab at the commit above: `BHP1997/Route512TotientMean`;
  `BhowmikGrimmelt2026/Decomp508a`, `Decomp541a`, `RouteReflect508` and `Statements`;
  `Halupczok2012/CharExpansion398c`, `Circle398`, `Decomp398a`, `Display4Proof398c`,
  `Fourier398`, `Induced398c`, `MinorArcClosure804`, `MinorCharacters804`, `MinorDensity804`,
  `MinorEnergy804`, `MinorGallagher804`, `MinorMass804`, `MinorMoment804`,
  `MinorWeightDensity804`, `MinorWindows804`, `MinorZeroWeight804`, `MinorZeros804`,
  `Resplit398c`, `Route804`, `SPLIT_Split398aMajor_leaves`, `Split398aMajor`, `Split398aMinor`,
  `TotientSum398c` and `V2Conditional1208`; `HelfgottMajor/ZeroCount1623`;
  `Languasco2004/CoefficientGlue489`, `Decomp279b`, `Decomp531a`, `FiniteParseval489` and
  `MinorData489`; `Perelli1996/B/Sing`, `Bad1122`, `CharacterMoment632`, `CharacterTail632`,
  `Decomp582a`, `Definitions103`, `Definitions88`, `InverseTotient320`, `Kernel`,
  `Parseval103`, `Ramanujan103`, `Ramanujan400`, `RamanujanInt400`, `Series320`, `Sing`,
  `Tail320`, `Totient400`, `TotientRatio320` and `WindowZeroS142`; and
  `PerelliPintz1992/Decomp97a`, `Statements`, `ZeroIncrement97` and `ZeroPairSum97`.

## Changes made for version 2

* Module system. Every converted file starts with `module`, imports with `public import`, has
  its module doc comment after the imports and opens `@[expose] public section`. A file with no
  module doc comment in the lab was given a short one. `#print axioms`, `#eval` and `#check`
  lines were removed.
* Pruning. The lab closure of `Route804` and `U1510Final` has 374 modules and about 122000
  lines. Every declaration that the compared theorems do not reach was removed, together with
  its doc comment, and every module left with nothing reached was dropped; imports through a
  dropped module were replaced by that module's own imports, then reduced to those not already
  implied. The removed declarations include every lab declaration with an unproved body in the
  closure, so no file of the entry has one. In the kept modules these were:
  - `Halupczok2012/Decomp398a`: `major_energy` and `minor_energy`, the two energy leaves that
    the split files replace;
  - `Halupczok2012/Resplit398c`: `huxley_iwaniec_small_conductor` and `primitive_dyadic`, whose
    statements are now the hypotheses `PPS1984Display5` and `PPS1984Display6`, see below;
  - `Halupczok2012/Split398aMajor`: `a6_short_siegel_walfisz`, whose statement is the
    hypothesis `ShortSW`;
  - `Halupczok2012/Split398aMinor`: `leaf_B5`, `leaf_B6` and `leaf_B10`, whose statements are
    the hypotheses `ZeroFreeHyp`, `DensityHyp` and `ExplicitFormulaHyp`, and `leaf_B8`, which
    the route does not use: its sealed statement places an additive error inside a sum and an
    integral where Perelli and Pintz 1993, p. 47, display 20, print it outside, and the route
    uses the printed form, proved as `Task804MinorCharacters.pp1993_character_energy`;
  - `Halupczok2012/Statements`: the paper's other results, as in version 1;
  - `BhowmikGrimmelt2026/Statements`: `theorem31`, `meanSquare38`, `theorem51`, `prop52`,
    `theorem61`, `theorem62`, `theorem63`, `lemma73`, `lemma74`, `prop75`, `prop81` and
    `theorem82`, cited statements of another paper, with the structures `IsMajorWeight` and
    `IsPhi` and the comments that pointed to lab files not in the entry;
  - `BhowmikGrimmelt2026/Decomp508a`: `primitive_psi_zero_expansion508`;
  - `HelfgottMajor/ZeroCount1623`: `book_zero_count`;
  - `Languasco2004/Decomp279b`: `major_bound` and `minor_bound`;
  - `Perelli1996/Decomp582a`: `leaf_zero_density` and `leaf_short_character_mean`;
  - `PerelliPintz1992/Statements`: `perelliPintz` and `hardyLittlewood`.
  The full list of removed declarations is long; every module of the lab closure not listed
  above under Where the files come from was dropped whole.
* `Halupczok2012/Resplit398c`: two new `Prop` definitions, `PPS1984Display5` and
  `PPS1984Display6`, whose bodies are the statements of the lab leaves
  `huxley_iwaniec_small_conductor` and `primitive_dyadic` word for word, so the compared
  theorems can name them. `PPS1984Display6` is display 6 as printed. `PPS1984Display5` is a
  project-formulated hypothesis motivated by display 5, which prints only a lower bound on `Q`
  and cites Huxley and Iwaniec; it is printed in neither paper and its derivation from the cited
  results is not documented.
* `Halupczok2012/Route804`: in `Task804Route.theorem2_from_printed_inputs` the hypotheses `hHI`
  and `hPD`, written in the lab as `type_of%` of those two leaves, are written as
  `Resplit398c.PPS1984Display5` and `Resplit398c.PPS1984Display6`, which are the same
  propositions; the proof is unchanged. The new theorem
  `Task804Route.theorem2Zeroed_from_printed_inputs` applies the lab's `theorem2Zeroed_U1462`
  to the same two inputs as `theorem2_from_printed_inputs` applies `theorem2_U1462` to, which
  gives the form of Theorem 1.2 summed over all `q`. The lab receipt `theorem2_v2_twin`, whose
  statement is the type of `V2Conditional1208.theorem2_v2` with eleven inputs, five of them
  unused, was removed with `theorem2_v2`, which uses lab leaves with unproved bodies.
* `Halupczok2012/Split398aMajor`: the statement of `major_energy_of_shortSW`, written in the lab
  as `type_of%` of the removed `Decomp398a.major_energy`, is written out in full; it is the
  same proposition and the proof is unchanged.
* `Halupczok2012/V2Conditional1208`: the module doc comment was rewritten for the kept part.
  `PerelliPintz1992/Statements` and `BhowmikGrimmelt2026/Statements`: their module doc comments
  were changed to say that only the used part is kept.
* `open` lines naming a namespace that pruning emptied lost that name, in
  `Languasco2004/Decomp279b`, `Languasco2004/FiniteParseval489`, `Perelli1996/Decomp582a` and
  `Perelli1996/Bad1122`, and the `open LeanLab.ExceptionalSet (E ...)` line of
  `BhowmikGrimmelt2026/Statements` was removed; no other code changed.
* Mathlib v4.35.0-rc3. The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0,
  because Palomar's Challenge renderer fails on v4.35.0 and later. Apart from the module
  header, the converted files build on rc3 with no change to any proof: none needed the
  `attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent` line, explicit nonzero
  facts for `field_simp` or a higher `maxHeartbeats`. The files that did not build when
  converted, the lab copies of `PNTPort/StrongPNT/` and `ExceptionalSet/WindowParseval264`,
  were replaced by the copies already ported in the entries named above.
* There is no `native_decide` in the entry.

## Lab-written mathematics added in version 2

`Route804` proves Theorem 1.2 from five printed displays and one project-formulated hypothesis,
`PPS1984Display5`. On the Perelli, Pintz and Salerno side,
`Display4Proof398c`, `Induced398c`, `CharExpansion398c` and `TotientSum398c` prove display 4 of
p. 531, the reduction of the sum over moduli to primitive characters, and `V2Conditional1208`
combines it with displays 5 and 6 into the uniform Bombieri theorem in short intervals, hence
the paper's Theorem 2.1. On the Perelli and Pintz side, `Split398aMajor` and
`SPLIT_Split398aMajor_leaves` prove the major arc energy, display 4 of p. 44, from display 6 of
p. 45, and `Split398aMinor` with the `Minor*804` files prove the minor arc energy, displays 3
and 5 of p. 44, from displays 16 to 18 of p. 47 and 22 of p. 48, through the bad character
count, display 19, the character energy with the error term placed as in display 20, the
Gallagher step, display 21, and the zero weight sums of p. 48. `V2Conditional1208` then gives
the paper's Theorem 2.3 for `H = Y^{1/3+ε}` with every `0 < ε < 1/3`, which is all that `U1496PP` uses, and
`U1462Tails` gives Theorem 1.2 in both forms. The files from `Perelli1996`, `PerelliPintz1992`,
`Languasco2004`, `BhowmikGrimmelt2026`, `HelfgottMajor`, `ExceptionalSet` and `PNTPort` supply
Ramanujan sums, Parseval and Gallagher lemmas, zero counting in windows and the functional
equation reflection of zeros, all proved in the lab.

## Version 1 changes, unchanged in version 2

* Every file is in the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`.
* `Halupczok2012/U1496PP.lean`, lemma `logpow_le`: one `by positivity` side goal, which hits the
  maximum recursion depth on v4.35.0-rc3, was replaced by the term `pow_nonneg hu0 _`.
* `Halupczok2012/Statements.lean`: the lab keeps cited, unproved statements of the paper's other
  results next to its definitions. None is used by the compared theorems, and they were removed
  together with the definitions and small lemmas only they use: the statements `theorem_6`,
  `theorem_7`, `theorem_7_max`, `theorem_2`, `theorem_2_max` and `corollary_1` to
  `corollary_4`; the definitions `IsP`, `Sqa`, `thm6LHS`, `Theorem6`, `thm7Inner`, `Theorem7`,
  `Theorem7Max`, `Theorem2Max`, `Cor1Sol`, `Corollary1`, `cor2Exc`, `Corollary2`, `Cor3Sol`,
  `Corollary3`, `Λ3`, `Cor4Range`, `Cor4Sol` and `Corollary4`; the lemmas `isP_mono`,
  `isP_prime`, `isP_mul`, `cor1Sol_of_cor3Sol`, `ternary_of_cor1Sol`, `ternary_of_cor3Sol`,
  `ternary_of_cor4Sol`, `goldbach_of_cor2_sol`, `three_used_ternary`, `three_used_binary`,
  `S_odd`, `Sqa_noncoprime`, `cor3Sol_45`, `cor1Sol_45` and one `example`. The import of
  `LeanLab.Common.Goldbach` was removed and the module doc comment rewritten.
* `Halupczok2012/NonCoprime.lean` is the lab file `AuthorReply`, renamed, with its module doc
  comment and one docstring rewritten to state the defect and the repair from the published
  text alone; the converted version 2 files import it under the new name. A later revision of
  that module doc comment, with no change to any declaration, says that the printed main term
  can be nonzero on a noncoprime class and illustrates the discrepancy with `a = q = 3`.
* `Halupczok2012/U1510Final.lean`: the module doc comment and one docstring were rewritten.
* `Halupczok2012/U1439Thm2Reduction.lean`: three doc comments were updated.
* Comments that cite a numbered display write it as display 2 rather than with the number in
  parentheses.
