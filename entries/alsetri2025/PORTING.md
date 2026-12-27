# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Alsetri 2025 entry needs: 156 modules.
They are the import closure of the lab root `LeanLab.DensityGoldbach.Decomp408d`, which proves
Theorem 1.1 of A. Alsetri, Density ternary Goldbach for primes in a fixed residue class, arXiv
2505.09648v3, 154 modules, taken from lab main at commit 242667fdc6, together with
`DensityGoldbach/U1506Vacuity` and the new file `DensityGoldbach/Alsetri11Vacuity`. Binary Goldbach
is open; nothing here claims it.

124 of the 156 files were already in `entries/alsetrishao2024/LeanLab` of this repository and are
copied from there without change, except `DensityGoldbach/Statements.lean`, see below. Their port
fixes and removals are listed in the PORTING.md of that entry and of the entries it names. The
other 32 files are in `DensityGoldbach/`:

* 31 files converted from the lab: `Alsetri2025`, `AlsetriFinal`, `AlsetriFull`,
  `AlsetriLemma21Six`, `AlsetriLemma22`, `AlsetriLemma22Core`, `AlsetriMain`, `AlsetriProp31`,
  `AlsetriProp32`, `AlsetriProp32Real`, `AlsetriTransfer`, `Counting408`, `Decomp408a`,
  `Decomp408b`, `Decomp408d`, `Fourier408`, `Holder408`, `Lemma21`, `Lemma22`, `Lemma22Core`,
  `LiPanLocal`, `Local`, `PrimeProp14`, `Profiles408`, `Prop16`, `Prop31`, `Prop31Prime`,
  `Prop31Step`, `Smoothing408`, `Stability408` and `SPLIT_feed1122_restriction_five_halves`;
* `Alsetri11Vacuity`, written for this entry: the hypotheses of Theorem 1.1 hold for the set of
  all primes congruent to 1 modulo 3.

## Who wrote the code

* Claude Opus 5.5 by Anthropic, in the Lean Lab between 2026-10-16 and 2026-11-23: the statements,
  the local result, Theorem 1.2 of the paper, `AlsetriFull` and the files it uses, the 124 shared
  files other than the ported code below, and the parts of
  `SPLIT_feed1122_restriction_five_halves` not named below. The lab files name Claude without a
  version; Opus 5.5 is the version recorded for the lab in that period.
* Codex by OpenAI, lab task 408 of 2026-11-06: the files with suffix `408`, that is the
  decomposition of the transference principle and of the theorem into lemmas, the assembly
  `alsetri_1_1_decomposed`, and the proofs in them except the lemmas named next.
* DeepSeek V4.1 Flash, in the lab's Open Math OS prover pipeline, with the private helpers of each:
  `class_one_profile` in `Decomp408d`, `local_profile` and `weighted_lifting_mixed` in
  `Decomp408b`, and `large_spectrum_mid_nine_quarters` in `SPLIT_feed1122_restriction_five_halves`.
* Kimi K3.1 Pro, in the same pipeline: `popular_triples` in `Counting408`, with its helpers.
* Claude Opus 5.6 by Anthropic: the step from `restriction_five_halves` in `Decomp408b` to its proof
  in the split file, `Alsetri11Vacuity`, and the packaging for this repository.

## Ported code

* `LeanLab/PNTPort/StrongPNT/`, 16 files, from PrimeNumberTheoremAnd commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd
  project contributors: the zero-free region for ζ, Mellin calculus, residue calculus on
  rectangles, bounds for ζ and the strong prime number theorem. `Auxiliary.lean` keeps its upstream
  line, Copyright (c) 2024 Michael Stoll, and `Tactic/AdditiveCombination.lean` keeps its upstream
  line, Copyright (c) 2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather
  Macbeth. Each file carries a notice. `StrongPNT/Bridge.lean` is lab-written.
* `LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean`, `SelbergBounds.lean` and
  `BrunTitchmarsh.lean`, from the same commit, Apache-2.0, written by Arend Mellendijk: the
  Selberg sieve, its bounds and the Brun-Titchmarsh inequality. Each file keeps its copyright line
  and carries a notice of the port. `PNTSieve/BrunTitchmarshAP.lean` and
  `PNTSieve/MertensUpper.lean` are lab-written.
* `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from the ported PrimeNumberTheoremAnd
  file `StrongPNT/MediumPNT.lean`, same commit, Apache-2.0, original authors the
  PrimeNumberTheoremAnd project contributors, with an AI-written generalisation of the
  coefficients.

These are the copies in the Alsetri and Shao 2024 entry; the PORTING.md files of that entry and of
the Hardy-Littlewood 1923 and Brun 1919 entries list the changes.

## Changes made for this repository

* The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0, because Palomar's
  Challenge renderer fails on v4.35.0 and later.
* Every file is in the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`, or `public meta section` for tactic files. `#print axioms` lines
  were removed.
* `DensityGoldbach/Statements.lean`: the lab file states published results next to their
  definitions without proof. Those declarations, `shao_1_1`, `liPan`, `shao_1_3`, `prop_1_4`,
  `alsetriShao_1_2` and `alsetriShao_1_1`, are not used by the compared theorems and were removed
  with the definitions only they use, `relRatio`, `lowerDensity`, `Shao11`, `LiPan` and
  `AlsetriShao11`. This copy keeps six definitions that the copy in the Alsetri and Shao 2024
  entry does not have: `IsSum3`, `LargeOddIn`, `Shao13`, `unitsMod`, `Prop14` and `Cor15`.
* `DensityGoldbach/Alsetri2025.lean`: the unproved copies `alsetri_1_1` and `alsetri_1_2` were
  removed; `Decomp408d.alsetri_1_1_decomposed` and `alsetri12_proved` prove these statements.
* `DensityGoldbach/AlsetriTransfer.lean`: the unproved copy `alsetri_prop_4_1` was removed;
  `Decomp408a.alsetri_prop_4_1_decomposed` proves it.
* Doc comments in the files above, and in `Counting408`, `Decomp408a`, `Decomp408b`, `Decomp408d`,
  `AlsetriFinal`, `AlsetriProp31` and `SPLIT_feed1122_restriction_five_halves`, that called a now
  proved lemma open or cited were reworded.
* Three files needed small proof changes, with no change to a statement, because some `simp`, `rw`
  and `ring` steps on `ZMod` do not see through the instances in the module system: in
  `LiPanLocal`, two sums over a reflected class and two sign steps are written out with explicit
  lemmas; in `Counting408`, one use of `a + (z - a) = z`; in `Decomp408b`, one step from `-r = 0`
  to `r = 0` in the proof of `weighted_lifting_mixed`.
* No file in the entry other than the Challenge states anything without proof.

One `decide +kernel` in the closure checks a finite fact, `sharp_105` in `AlsetriShaoLocal`; no
compared theorem uses it. There is no `native_decide`.
