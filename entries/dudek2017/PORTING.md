# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Dudek 2017 entry needs: 149 modules,
the import closure of `LeanLab.AlmostPrimes.DudekUncond2017`, after the removals below. AI agents wrote
all of them: Claude by Anthropic, except `AlmostPrimes/AP12Theta.lean`, which Codex by OpenAI
wrote in lab task 49 on 2026-10-25. Claude wrote the version 1 files between 2026-10-16 and
2026-10-23 and the other four version 2 files on 2026-12-05, lab commit a240398049. No file is
ported from another project.

## Scope

The headline theorem `DudekUncond2017.dudek_2017` is Dudek's Theorem 1 for every N > 2, with no
hypothesis and no cited input. Its odd case rests on `TwistedCheb12.ap12LowerFrom_013_1e9`, a
lower bound for primes in each reduced class mod 12 for x at least 10^9, also proved here. The
even case is `U1497DudekAll.dudek_even_split`. Version 1 proved the odd case only under the
hypothesis `AP12Lower 0.21`; its theorems `U1504DudekAll.dudek_all_ap12` and
`U1504DudekOdd12.ap12Lower_of_bmor` are kept as compared theorems, with their hypotheses.
Binary Goldbach is open.

## Version 2

Five lab modules were added, converted to the module system in the same way as the others:

* `AlmostPrimes/TwistedCheb12.lean`, the class bound with constant 0.13, by an elementary
  Chebyshev argument twisted by the three real characters mod 12, with one `decide +kernel`
  check of a weight table mod 720.
* `AlmostPrimes/AP12Theta.lean`, Abel summation from the logarithmic count to the prime count in
  a class mod 12. The lab file also held a cited hypothesis from Ramaré and Rumely 1996,
  `RR12ThetaLower`, two theorems conditional on it and two small checks of it; they are not used
  and were removed from this copy, and the module docstring was rewritten.
* `AlmostPrimes/DudekOdd2017.lean`, which defines `AP12LowerFrom`. The lab file also held two
  open leaves, `leaf_ap12_from_1e10` and `leaf_ap12_1e9_1e10`, and the two theorems
  `dudek_odd` and `dudek_all_leaves` that rest on them; they are not used and were removed from
  this copy, and the docstrings that named them were rewritten.
* `AlmostPrimes/DudekOdd12Rebuilt.lean`, the odd case from the class bound 0.13, with every bad
  prime counted in one class mod 12 r^2 by Brun-Titchmarsh.
* `AlmostPrimes/DudekUncond2017.lean`, the headline theorem.

No version 1 file was changed.

## Changes made for this repository

* The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0, because Palomar's
  Challenge renderer fails on v4.35.0 and later. One file needed a change for rc3:
  `PNTPort/LargeSieve/Montgomery.lean` takes a private `import Mathlib`, since its narrower
  imports do not bring the `interval_cases` tactic on rc3.
* Every file was converted to the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`. `#print axioms` lines were dropped.
* Removed because the compared theorems do not use them, and because some of them rest on
  placeholder proofs or carry other hypotheses: the lab theorems that assume an even Goldbach
  check; the Selberg sieve route of `DudekLarge.lean` for N above exp 12000; the vacuity check
  at 10^9 + 1 in `U1437DudekFast.lean`; and the cited records of Oliveira e Silva, Herzog and
  Pardi in `Verifications/OeSHPTables.lean`, of which only the compositeness checkers `certOK`
  and `hasDiv` are kept. The lab modules `AlmostPrimes/Statements`,
  `AlmostPrimes/BJSThm5At3273`, `Common/ThetaWindow`, `Common/ThetaWindowDusart`, the minimal
  partition scaffolding, `PNTPort/BVMax/CoprimeHarm`, `PNTSieve/`, `SchnirelmannConstant/Defs`,
  `Tao2012/`, `Verifications/Statements`, `Verifications/Pratt` and
  `Verifications/PrattCertificates` were imported by the lab files but not used by this proof,
  so their imports were removed and the files left out. Module docstrings that described
  removed theorems were rewritten.
* The lab's older window chain `Verifications/U1437Fast/G1` to `G11` and its `Chain.lean`, 102
  windows in 11 modules that import Mathlib, are not used: the entry uses the split chain
  `Verifications/U1497Split/`, which proves the same `SqfUpTo (10^9)`.
* No file in the entry contains a placeholder proof, and no proof uses native code evaluation.

## Lab-written mathematics in the closure

Odd N above 10^9: `AlmostPrimes/DudekOdd12Rebuilt.lean` from the class bound of
`AlmostPrimes/TwistedCheb12.lean` and `AP12Theta.lean`; version 1 used
`AlmostPrimes/U1504DudekOdd12.lean`, with the counting of `U1445DudekOdd.lean` for primes r at
least 19, under its hypothesis. Even N at least 10^9:
`AlmostPrimes/DudekFrom1e9.lean`, with `DudekLarge.lean`, `DudekFrom4e18.lean`,
`DudekGroups.lean`, `DudekCount.lean` and `DDLemma22.lean`. The Brun-Titchmarsh bound in
progressions comes from Montgomery's large sieve, `PNTPort/LargeSieve/`, and the lower bound for
the number of primes from `ChebyshevExplicit/Psi30.lean`.

3 <= N <= 10^9: `Verifications/U1497Split/`. `Core.lean` holds core only copies of the bit
vector checker of `Verifications/Top50/BitSieve.lean`, `P32.lean` and `U1437Fast/Sieve.lean`,
with no Mathlib import. `W1` to `W102` hold 1011 windows of 990000 numbers each, every one a
`decide +kernel` check, and import only `Core`. `Bridge.lean` proves the core definitions equal
to the Mathlib ones, and `C1` to `C11` and `Chain.lean` join the windows to `SqfUpTo (10^9)`.
The modules were generated by `U1497_gen.py`, kept beside them; the module headers were added
afterwards.

## Kernel cost

The window chain was split so that no window module imports Mathlib. On the lab machine each
window module `W1` to `W102` peaked at 0.55 to 0.79 GB, and the modules that import Mathlib,
`Bridge`, `C1` to `C11` and `Chain`, at about 4.9 GB, most of it mapped Mathlib files, in place
of about 5.4 GB for each of the 11 window modules of the earlier chain.

On a 2 core cloud sandbox with 8 GB of memory, on 2026-12-05, a clean `lake build` of version 2
over the prebuilt Mathlib cache took 1050 seconds. Peak resident memory, sampled every 2 seconds
and including mapped Mathlib files, was 5.2 GB for `AlmostPrimes/DudekOdd12Rebuilt.lean`, 4.5 GB
for `AlmostPrimes/DDLemma22.lean`, 4.4 GB for `Verifications/Top50/P32.lean` and for
`AlmostPrimes/TwistedCheb12.lean`, 4.2 GB for `Verifications/Top50/Base.lean`, and at most 3.7
GB for every other module. The Comparator run took 1401 seconds and completed in the same
sandbox: export peaked at 5.1 GB and the kernel replay at 3.3 GB.
