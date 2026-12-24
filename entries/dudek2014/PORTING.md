# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: 74 modules, the import
closure of `LeanLab.Dudek2014.SigmaHSWDownstream`, `LeanLab.Dudek2014.Theorem1HSW` and
`LeanLab.Dudek2014.AbstractC3HSW`, taken from the lab's Lean v4.35.0 tree. AI agents, Claude by
Anthropic, wrote them between 2026-10-16 and 2026-10-21, except as follows.

## Ported code

* `LeanLab/PNTPort/StrongPNT/`, 16 files, from PrimeNumberTheoremAnd commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd
  project contributors: the zero-free region for ζ, Mellin calculus, residue calculus on
  rectangles, bounds for ζ and the strong prime number theorem. Each file but
  `Tactic/LinearCombinationPrime.lean`, a one line re-export of Mathlib, carries a notice.
  `Auxiliary.lean` keeps its upstream line, Copyright (c) 2024 Michael Stoll, author Michael
  Stoll. `Tactic/AdditiveCombination.lean` keeps its upstream line, Copyright (c) 2022 Abby J.
  Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather Macbeth. These
  files are byte for byte the copies in `entries/goldstonsuriajaya2021` and
  `entries/goldbachintervalsrh445`, whose PORTING.md lists their changes: `@[blueprint ...]`
  attributes and `import Architect` removed, import paths renamed,
  `Tactic/LinearCombinationPrime.lean` re-exporting Mathlib's
  `Mathlib.Tactic.LinearCombinationPrime`, MellinCalculus `Smeas` restored, an explicit
  measurability term in EulerMaclaurin, and the `Set.uIoc_of_le` rewrite in MediumPNT.
* Everything else is lab-written.

For the root NOTICE, the ported files of this entry are under
`entries/dudek2014/LeanLab/PNTPort/StrongPNT/`.

## Changes made for this repository

* The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0, as every other entry
  here does. No lab-written proof needed a change for rc3.
* Every file is in the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`, or `public meta section` for tactic files; the leading comment
  became a module doc comment; `#print axioms` lines were removed.
* 64 files are byte for byte the copies in `entries/goldbachintervalsrh445`, which already
  carry the rc3 port and the removals listed in its PORTING.md, among them the cited statements
  of Chirre and Hagen in `ChirreHagen2025/Statements.lean`.
* `Dudek2014/Display.lean` differs from the copy there in one comment, which here credits Rosser
  and Schoenfeld 1962.
* `PNTPort/ExplicitPsi1/DudekTrudgian.lean` is the copy there, trimmed as below.
* Eight files are newly ported from the lab with the same conversion and are otherwise
  unchanged: `Dudek2014/Theorem1Small.lean`, `Dudek2014/Theorem1HSW.lean`,
  `Dudek2014/AbstractC3HSW.lean` and the four files of `PrimePowerWindow/`, Count, Window,
  Holds and Display, which prove the prime power window `window_holds` that replaces
  the ψ - θ bounds of Rosser and Schoenfeld; and `Dudek2014/SigmaHSWDownstream.lean`, trimmed as below.
* Declarations removed from this copy, none used by a compared theorem:
  - `Dudek2014/SigmaHSWDownstream.lean`: `goldbach_gap_1478_RH_hsw`, `kaniecki_lemma6_RH_hsw`
    and `RamareSaouter2003.theorem1_of_RH_hsw`, lab corollaries of Theorem 2; its import of
    `PrimePowerWindow.Downstream` became imports of `PrimePowerWindow.Display`,
    `PNTPort.ExplicitPsi1.DudekTrudgian` and `Dudek2014.SigmaHSW`.
  - `PNTPort/ExplicitPsi1/DudekTrudgian.lean`: `theorem2_of_RH_trudgian`, Theorem 2 from the
    zero count of Trudgian 2014, whose constant is reported to be in error, and from
    Schoenfeld's bounds as hypotheses. Its imports of `Dudek2014.SigmaTrudgianDownstream` and
    `RamareSaouter2003.Theorem1Lemma4` became one import of `Dudek2014.SigmaTrudgian`. The file
    keeps `ZIdx`, `gZ`, `Zr_eq_Zreal` and its helper lemmas.
  These two edits drop 20 modules of the shared library from the closure: the Kaniecki,
  Goldbach gap, Ramaré-Saouter, DERZ, Tao and Kadiri-Lumley files.
* Comments that mentioned the placeholder keyword were reworded in
  `Dudek2014/AbstractC3HSW.lean`. No statement or proof was changed.
* The library comments on `HSWN` in `ChirreHagen2025/Lemma26HSW.lean` and on `HSWN70` in
  `Dudek2014/SigmaHSW.lean` say that the 7/8 is moved into the error. That wording is
  imprecise: `Mt` keeps the 7/8 and `Rt` adds it as well, so both hypotheses are relaxed
  consequences of the cited Corollary 1.2, each upper bound larger by 7/2 than the direct one.
  The comments are left as they are so that the files stay byte for byte the shared copies; the
  Challenge file and formalization.yaml give the exact description.

## Kernel computations

The closure has only small `decide +kernel` checks, no `native_decide`: a prime gap scan to
67000 in `Dudek2014/SmallRange.lean`, about 3.5 minutes, the largest; two harmonic number bounds in
`Helfgott2013/GammaFine.lean`; and small checks in `ChenExplicit/GammaBounds.lean` and
`Common/Goldbach.lean`. The `ChirreHagen2025/` files are short lemmas closed by
`norm_num` and `linarith`.
