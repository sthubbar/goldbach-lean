# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: 91 files, those holding a
declaration the compared theorems use, taken from the lab tree of 2026-12-27, commit
d637225fda54118da623a05e837c37664d557926. Imports are reduced to the files kept. Ramaré and Saouter
2003, Theorems 2, 3 and 4. Binary Goldbach is open; nothing here claims it.

## Files shared with earlier entries

These files equal, up to import lines, the copies in the entry named, whose PORTING.md lists their changes
against the lab and their authors:

* `entries/bhowmikgrimmelt2026`: `ChenExplicit/GammaBounds`, `Dudek2014/Lemma5`, `Dudek2014/Section22`, `Dudek2014/SmallRange`, `Dudek2014/Theorem2`, `Helfgott2013/GammaFine`, `KadiriLumley2014/CostaTransfer`, `KadiriLumley2014/OmegaBound`, `KadiriLumley2014/OmegaIntegral`, `KadiriLumley2014/PsiFinite301`, `KadiriLumley2014/PsiFormula259`, `KadiriLumley2014/PsiParts301`, `KadiriLumley2014/PsiPrimitive301`, `KadiriLumley2014/TrivialDerivative301`, `KadiriLumley2014/TrivialParts259`, `KadiriLumley2014/TrivialSeries259`, `KadiriLumley2014/Weight`, `KadiriLumley2014/WeightDerivative`, `KadiriLumley2014/ZeroInterchange301`, `KadiriLumley2014/ZeroParts259`, `KadiriLumley2014/ZeroTermParts301`, `PNTPort/ExplicitPsi1/DudekLemma4`, `PNTPort/ExplicitPsi1/Edges`, `PNTPort/ExplicitPsi1/Final`, `PNTPort/ExplicitPsi1/LeftZeta`, `PNTPort/ExplicitPsi1/Log2Pi`, `PNTPort/ExplicitPsi1/Merom`, `PNTPort/ExplicitPsi1/Nontrivial`, `PNTPort/ExplicitPsi1/Residues`, `PNTPort/ExplicitPsi1/TrivialLimit`, `PNTPort/ExplicitPsi1/TrivialRect`, `PNTPort/ExplicitPsi1/ZeroSum`, `PNTPort/ExplicitPsi1/ZetaTwo`, `PNTPort/ZetaZeros/Digamma`, `PNTPort/ZetaZeros/Digamma2`, `PNTPort/ZetaZeros/GammaBounds`, `PNTPort/ZetaZeros/LeftHalf`, `PNTPort/ZetaZeros/LeftLine`, `PNTPort/ZetaZeros/Perron1`, `RamareSaouter2003/Theorem4Parts`
* `entries/akeno2026`: `Common/Goldbach`
* `entries/dudek2014`: `Dudek2014/Display`
* `entries/helfgottmajor`: `Dudek2014/Statements`
* `entries/alsetri2025`: `PNTPort/StrongPNT/Auxiliary`, `PNTPort/StrongPNT/EulerMaclaurin`, `PNTPort/StrongPNT/Fourier`, `PNTPort/StrongPNT/Mathlib/Algebra/Notation/Support`, `PNTPort/StrongPNT/Mathlib/Analysis/SpecialFunctions/Log/Basic`, `PNTPort/StrongPNT/MediumPNT`, `PNTPort/StrongPNT/MellinCalculus`, `PNTPort/StrongPNT/Rectangle`, `PNTPort/StrongPNT/ResidueCalcOnRectangles`, `PNTPort/StrongPNT/SmoothExistence`, `PNTPort/StrongPNT/Sobolev`, `PNTPort/StrongPNT/StrongPNT`, `PNTPort/StrongPNT/Tactic/LinearCombinationPrime`, `PNTPort/StrongPNT/ZetaBounds`, `PNTPort/StrongPNT/ZetaConj`
* `entries/brudernperelli1998thm2`: `PNTPort/StrongPNT/Tactic/AdditiveCombination`
* `entries/bhms2019`: `PNTPort/ZetaZeros/Count`, `PNTPort/ZetaZeros/GoodHeight`, `PNTPort/ZetaZeros/LocalPF`, `PNTPort/ZetaZeros/Sym`

## Files new in this repository

Converted from the lab: the module header, the removal of `#print` lines, `private` dropped from
definitions that public statements use, and the changes listed below.

* `Common/ThetaWindow`
* `RamareSaouter2003/CountConvergence359`
* `RamareSaouter2003/Decomp1531a`
* `RamareSaouter2003/Decomp1531b`
* `RamareSaouter2003/Decomp290a`
* `RamareSaouter2003/Decomp290c`
* `RamareSaouter2003/Decomp359a`
* `RamareSaouter2003/Decomp359c`
* `RamareSaouter2003/Decomp359d`
* `RamareSaouter2003/Decomp359f`
* `RamareSaouter2003/Decomp378a`
* `RamareSaouter2003/Decomp378b`
* `RamareSaouter2003/Decomp378d`
* `RamareSaouter2003/Entry`
* `RamareSaouter2003/Lemma1Zeta`
* `RamareSaouter2003/Lemma3Zeros`
* `RamareSaouter2003/Lemma3Zeta`
* `RamareSaouter2003/MuStarLower`
* `RamareSaouter2003/MuStarUpper`
* `RamareSaouter2003/Theorem2Row1`
* `RamareSaouter2003/Theorem2Row59`
* `RamareSaouter2003/Theorem3Smooth`
* `RamareSaouter2003/Theorem4Assembly`
* `RamareSaouter2003/Theorem4JSplit`
* `RamareSaouter2003/Theorem4Literal`
* `RamareSaouter2003/Theorem4LiteralZeta`
* `RamareSaouter2003/VerifyU1333Rosser`
* `RamareSaouter2003/ZeroTerm594`

## Changes to new files

* `RamareSaouter2003/Decomp290a`: the lab keeps the cited inputs as unproved statements in this file.
  Here they are removed, and `display15` and `theorem4_of_lemma1` take them as hypotheses. The
  corollary that used the unproved statements is dropped. The proofs are otherwise unchanged.
* `RamareSaouter2003/Decomp359d`: one unproved statement and the lemma that used it are removed; the
  compared theorems use the proved version in `Decomp378d`.
* `RamareSaouter2003/Decomp1531b`: one algebra step of `log_term_le` is written out for v4.35.0-rc3.
* `RamareSaouter2003/Theorem3Smooth` and `RamareSaouter2003/Theorem2Row1`: comments reworded to say
  that `ChainCert` is an additional assumption motivated by the paper's computation. No code changed.
* `RamareSaouter2003/Entry`: written for this entry. It restates the zero count without the lab's
  index type, proves the two counts equal, and states the three compared theorems.

## Who wrote the code

AI agents wrote all lab Lean code. By the lab's commit history and file headers: Claude, Anthropic,
wrote the statements, `Theorem3Smooth`, `Theorem2Row1`, `Theorem2Row59`, `Theorem4Parts`,
`Theorem4Assembly`, `Theorem4JSplit`, `Theorem4Literal`, `Theorem4LiteralZeta`, `MuStarUpper`,
`MuStarLower`, the `Lemma` files and `Entry`; Gemini, Google, run through Jules, worked on
`Decomp1531b`, task 92.

The lab's AI agents wrote the other `Decomp` files, `CountConvergence359`, `VerifyU1333Rosser` and
`ZeroTerm594`. The numbers in the names are the lab's, and the history does not name the agent for
them.

## Ported code

Files under `PNTPort/StrongPNT` come from PrimeNumberTheoremAnd commit
c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, by the project's contributors. The changes are
those listed in the PORTING.md of the entries that share these files.
