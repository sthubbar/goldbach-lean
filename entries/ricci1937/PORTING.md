# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: 38 files, those holding a
declaration the compared theorems use, taken from the lab tree of 2026-12-27, commit
d637225fda54118da623a05e837c37664d557926. Imports are reduced to the files kept. Ricci 1937, Theorem
(D). Binary Goldbach is open; nothing here claims it.

## Files shared with earlier entries

These files equal, up to import lines, the copies in the entry named, whose PORTING.md lists their changes
against the lab and their authors:

* `entries/alsetri2025`: `AlmostPrimes/DDLemma23`, `AlmostPrimes/DDLemma23Full`, `AlmostPrimes/RSLogSum`, `PNTSieve/AuxResults`, `PNTSieve/Basic`, `PNTSieve/MertensUpper`, `PNTSieve/Selberg`, `PNTSieve/SelbergBounds`
* `entries/akeno2026`: `Common/Goldbach`
* `entries/kumchevliu2007thm1`: `PNTSieve/Bonferroni`, `PNTSieve/BonferroniWeighted`, `PNTSieve/MertensLower`
* `entries/renyi1948`: `PNTSieve/BrunBlocks`, `PNTSieve/BrunBlocksRel`, `PNTSieve/BrunBlocksSupport`, `PNTSieve/BrunPure`, `PNTSieve/BrunTwoBlock`, `PNTSieve/Esymm`
* `entries/gallagher1975`: `PNTSieve/MertensProduct`
* `entries/brun1919`: `SchnirelmannGoldbach/Chebyshev`, `SchnirelmannGoldbach/S1/Final`, `SchnirelmannGoldbach/S1/MainTerm`, `SchnirelmannGoldbach/S1/Remainder`, `SchnirelmannGoldbach/S1/Setup`, `SchnirelmannGoldbach/S3`, `SchnirelmannGoldbach/Statements`

## Files new in this repository

Converted from the lab: the module header, the removal of `#print` lines, `private` dropped from
definitions that public statements use, and the changes listed below.

* `Ricci1937/BetaBar`
* `Ricci1937/BetaTail`
* `Ricci1937/CFactorBounds`
* `Ricci1937/CTau`
* `Ricci1937/DecompJ365`
* `Ricci1937/Head677`
* `Ricci1937/Parameters677`
* `Ricci1937/Section2`
* `Ricci1937/SigmaBar`
* `Ricci1937/Tau23`
* `Ricci1937/TheoremsCD`
* `SchnirelmannGoldbach/PureSieve`

## Changes to new files

`Ricci1937/TheoremsCD`: the two unproved theorems `ricciC1` and `ricciC2`, Theorem (C), are removed.
Their statements remain as the definitions `TheoremC1` and `TheoremC2`; nothing here proves or uses
them.

## Who wrote the code

AI agents wrote all lab Lean code. By the lab's commit history: Claude, Anthropic, stated the
theorem in `TheoremsCD` and wrote `Section2`; Jules, Google, split the theorem into ten steps in
`DecompJ365`, 2026-10-29; DeepSeek, run by the lab's prover runner Open Math OS, closed eight of its
steps, 2026-11-13. `Head677`, `Parameters677` and the last three closed steps, 2026-12-13, come from
an Open Math OS branch whose name credits Codex, OpenAI, with task 677; the record does not say
which model closed those three.

The lab's AI agents wrote the rest: the task numbers 179, 239 and 305 in the history of `DecompJ365`
and in its declaration names are the lab's, and the history does not name the agent for them or for
`BetaBar`, `BetaTail`, `CFactorBounds`, `CTau`, `SigmaBar`, `Tau23` and `PureSieve`.

## Ported code

`PNTSieve/AuxResults`, `Basic`, `Selberg` and `SelbergBounds`, by Arend Mellendijk, from
PrimeNumberTheoremAnd commit c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0. The changes are
those listed in the PORTING.md of the entries that share these files.
