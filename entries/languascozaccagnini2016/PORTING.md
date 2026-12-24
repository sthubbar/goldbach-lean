# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: the import closure of
`LeanLab.LZCesaroShort.Theorem1PProved`, 111 modules, plus `LZCesaroShort/Summable.lean`. AI
agents running Claude Opus 5.5, by Anthropic, wrote the lab files between 2026-10-16 and
2026-10-20, except the ported code below.

## Ported code

`LeanLab/PNTPort/StrongPNT/`, 16 files, from PrimeNumberTheoremAnd commit
c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0. They are copies of the files in the
Languasco-Zaccagnini 2012 entry of this repository, whose PORTING.md lists the changes.

`Auxiliary.lean` keeps its upstream line, Copyright (c) 2024 Michael Stoll, author Michael
Stoll. `Tactic/AdditiveCombination.lean` keeps its upstream line, Copyright (c) 2022 Abby J.
Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather Macbeth.

## Changes made for this repository

* Pinned to Lean and Mathlib v4.35.0-rc3.
* Every file is in the Lean module system. Files shared with `entries/languascozaccagnini2012`,
  other than `LZCesaroShort/Statements.lean` and `Lemma13Statements.lean`, are copies of that
  entry's ported files. The other lab files were converted here.
* `LZCesaroShort/Statements.lean` and `Lemma13Statements.lean` were converted from the current
  lab files; comments about declarations that are not part of this entry were removed.
* `LZCesaroShort/Summable.lean` is new, written by Claude Sonnet 5.6 for this entry: the zero
  sum of Theorem 1 converges absolutely.
* `Statements.lean` keeps the definitions `Theorem1` and `Theorem2b`, an earlier misreading of
  the error term from a text extraction, with proved implications from them. No theorem asserts
  them. The compared statements are `Theorem1P` and `Theorem2bP`, as printed.
