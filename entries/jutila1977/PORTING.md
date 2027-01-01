# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Jutila 1977 zero density entry needs,
taken from lab main at commit b9e852664b, which builds on Lean and Mathlib v4.35.0, and converted to
the Lean module system for Lean and Mathlib v4.35.0-rc3. The root, `LeanLab/LPZ2007/Decomp407a.lean`,
proves `LeanLab.LPZ2007.Decomp407a.jutila_decomposed : JutilaBound`, the zero density bound of
M. Jutila, On Linnik's constant, Math. Scand. 41, 1977, in the form quoted by A. Languasco,
J. Pintz and A. Zaccagnini, Bull. London Math. Soc. 39, 2007, page 774, with zeros counted without
multiplicity. Binary Goldbach is open; nothing here claims it.

## What was kept

* The import closure of the root in the lab is 190 modules, about 60900 lines. This copy has 87
  modules, about 32100 lines. Of these, 84 hold a declaration that the proof uses; the other 3,
  `Sobolev.lean` and the two `Tactic` files of the StrongPNT port, are imported by ported files.
* Outside the StrongPNT port, declarations that the proof does not reach were cut by script, so a
  file here can be shorter than the lab file or than the copy in another entry of this repository.
  Imports of a cut module were replaced by the imports that it passed on.
* `LPZ2007/Statements.lean` keeps only `Lfun`, `EZero` and `JutilaBound` of the lab file, with new
  docstrings. Their Lean text is unchanged.
* The lab states open or cited results with placeholder proofs. The proof uses none of them, and
  none is in this copy.

## Who wrote the code

AI agents of the Lean Lab wrote the lab code under Steve Hubbard's direction, as file headers and
commit messages say.

* Codex by OpenAI wrote most of the files of `LPZ2007/`: lab tasks 373 and 407 the decomposition
  of Jutila's proof, the Halász inequality, the pseudocharacter sums and the detector coefficients;
  tasks 637 and 837 the extraction of separated zeros, the zero detector and the averaged Gram
  estimates; tasks 939, 942 and 944 the files named `Graham`, which prove the bound of Graham 1978
  for the Barban and Vehov weights. Task 864 wrote `JutilaLeftLine864`, task 262 `Linnik/Decomp1532b2`,
  task 325 `HelfgottArcs/Mobius325`, task 52 the three Gamma function files of
  `HardyLittlewood1923/`, task 181 the squarefree counts of `LiuWang2002/Decomp1543a`, and tasks 530
  and 560 most of `BHP1997/`. The lab's run log names GPT-6.2 Sol for tasks 864, 939, 942 and 944; for
  the earlier tasks no model was found in the log.
* Claude Opus 5.5 by Anthropic wrote the lab library files under `PNTPort/` outside the StrongPNT
  port, `HeathBrown1985/`, `ChenExplicit/Bridge.lean`, `HardyLittlewood1923/U1503LogDeriv.lean`, the
  first statement file for the paper, `BHP1997/FiniteOrderPortS64.lean`, and the proofs of the
  Gamma ratio estimate in `BHP1997/Decomp560a.lean`.
* DeepSeek V4.1 Flash, through the lab's Open Math OS runner, proved the local zero count in
  `Extraction637` and a step on the principal character in `SPLIT_Density637_837`, the
  declarations whose names end in `x9f3u`. The same runner assembled `graham_sieve_energy` from its
  three steps; that commit names no model.
* An Antigravity agent, by Google, split `graham_sieve_energy` into those three steps, lab task 348.
* Aristotle by Harmonic proved `Ramare1995/AristotleTrial05.lean`.
* Claude Opus 5.6 by Anthropic did the packaging for this repository.

## Ported code

* `LeanLab/PNTPort/StrongPNT/`, 16 files without `Bridge.lean`, from PrimeNumberTheoremAnd,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd project
  contributors. Each file carries a notice. `Auxiliary.lean` keeps its upstream line, Copyright (c)
  2024 Michael Stoll, and `Tactic/AdditiveCombination.lean` keeps its upstream line, Copyright (c)
  2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather Macbeth. These are the
  same files, with the same changes, as in `entries/linnik1951`; only `EulerMaclaurin.lean` was
  copied from `entries/brudernperelli1998thm1`, and it does not differ from the lab file.
  `Bridge.lean` is lab-written.
* Some lab files under `PNTPort/DirichletZF/` and `HardyLittlewood1923/U1503LogDeriv.lean` use results
  of the StrongPNT files and say so in their headers.

## Where the files come from

* 38 modules start from copies already converted for v4.35.0-rc3 in this repository: 25 from
  `entries/linnik1951`, 7 from `brudernperelli1998thm1`, 3 from `helfgottmajor` and 1 each from
  `bhowmikgrimmelt2026`, `gallagher1975` and `alsetri2025`. The Lean code of each was compared with the lab source; the only differences are
  the v4.35.0-rc3 fixes that those entries list.
* The other 49 modules were converted here from the lab source.

## Changes made for this repository

* Every file is in the Lean module system: a `module` header, `public import` of its imports, and
  `@[expose] public section`, or `public meta section` for tactic files.
* `LanguascoPintzZaccagnini2007/JutilaLeftLine864.lean`: v4.35.0-rc3 has no
  `continuous_const_cpow'`, so the two uses became `Continuous.const_cpow`.
* `LPZ2007/SPLIT_Density637_837.lean`: the word `private` was removed from its declarations, because
  public statements mention some of them.
* Comments only: lab status marks in the `LPZ2007` files, comments that spoke of placeholder proofs,
  and the headers of `LiuWang2002/Decomp1543a`, `Linnik/Decomp1532b2` and
  `Ramare1995/AristotleTrial05` were reworded. Some docstrings still cite papers by the lab's own
  numbers, such as P0045 for Languasco, Pintz and Zaccagnini 2007.
* The lab builds on Lean and Mathlib v4.35.0; this entry pins v4.35.0-rc3, because Palomar's
  Challenge renderer fails on later versions, PalomarRegistry/PalomarSubmission issue 161.

## What is proved

`#print axioms LeanLab.LPZ2007.Decomp407a.jutila_decomposed` on v4.35.0-rc3 prints `propext`,
`Classical.choice` and `Quot.sound`. There is no hypothesis and no `native_decide`.

The theorem does not replace the hypothesis `JutilaTheorem18_481` of
`entries/languascopintzzaccagnini2007`. That hypothesis counts zeros with multiplicity, and the proof
there uses the count with multiplicity.
