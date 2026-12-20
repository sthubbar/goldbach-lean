# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Brüdern and Perelli 1998 Theorem 1
entry needs, taken from lab main at commit 8425035740, which builds on Lean and Mathlib v4.35.0,
and converted to the Lean module system for Lean and Mathlib v4.35.0-rc3. The root,
`LeanLab/ExceptionalSet/Theorem1Wire1217.lean`, proves
`UpJ200.Decomp559b.theorem1_wire1217 : BrudernPerelli1998.Theorem1`, Theorem 1 of J. Brüdern and
A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst. Fourier 48, 1998, pages 353 to 378,
page 354, with no hypothesis. Goldbach's problem remains open; nothing here claims it.

## What was kept

* The import closure of the root in the lab is 750 modules, about 273400 lines. This copy keeps
  the 321 modules, about 97100 lines, that hold a declaration the proof uses, and in them only the
  declarations that the proof needs. After the build, a walk over the compiled proof term reaches
  all 321 modules.
* The other 429 modules, and inside the kept files every declaration, `example`, `#print` and
  `#check` that the proof does not reach, were cut by script. So a file here can be shorter than
  the lab file or the copy of the same file in another entry of this repository, and a module
  comment can name a declaration that is no longer there.
* Imports of a cut module were replaced by the imports that it passed on.
* The lab states open or cited results with placeholder proofs; 35 of the 750 modules held such
  declarations. The proof uses none of them, and none is in this copy.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab under Steve Hubbard's direction, mainly
  Claude Opus 5.5 by Anthropic, as file headers and commit messages say.
* Claude Fable 5.2 wrote, in lab sessions of 2026-11-29, among others `BPLemma3From71`,
  `MV71SmallTheta`, `Lemma7CasesSmallTheta`, `KnapowskiSplit1129`, `KnapowskiSections78_1129`,
  `KnapowskiSec7Small1129`, `KnapowskiTuran1129`, `PrincipalZeroFree1129`, `GallagherWidth1129`,
  `ShortSumsEffective1129` and `SmallCasePad1129`.
* Codex by OpenAI wrote, in lab tasks, among others `KnapowskiDisplay36`, `KnapowskiSquareCount`,
  `KnapowskiNearZeros`, `Prachar362`, `RelativeWindow840`, `SPLIT_Decomp559b_838`, proofs in
  `UpJ200/Lemma2MVSplit`, and the proof bodies of `Decomp1539a`.
* Commit messages of the lab's Open Math OS runner name DeepSeek V4.1 Flash, Kimi K3.1 Pro and
  Mistral Large for proofs of single leaf lemmas, in files such as `KnapowskiTuran1129`,
  `SPLIT_knapowski_display72_1129`, `KarLemma2Split`, `Lemma2MVSplit` and `Lemma3MV617Integral`.
  The same runner wrote `Theorem1Wire1217`; that commit names no model. One commit on
  `Prep1122MainWire` is co-authored by GitHub Copilot.
* Ported third party code, with its authors and licences, is listed in `THIRD_PARTY.md`: eight
  files under `LeanLab/PNTPort/StrongPNT/` by the PrimeNumberTheoremAnd contributors,
  `BakerHarmanPintz1997/PortedVanDerCorput.lean` by Jason Hickey and Shuze Chen, and
  `Linnik/HilbertCosecant.lean`, adapted from Anthropic's zeta-23-lean.

## Where the files come from

* 238 modules start from copies already converted for v4.35.0-rc3 in this repository: 195 from
  `entries/brudernperelli1998thm2`, 23 from `gallagher1975`, 12 from `bhowmikgrimmelt2026`, 3 from
  `linnik1951`, 3 from `alsetrishao2024`, 1 from `dudek2017` and 1 from
  `bordignonstarichkova2024grh`. Every kept declaration of those files was compared with the lab
  source; the only differences are the v4.35.0-rc3 fixes that the earlier entries list.
* The other 83 modules were converted here from the lab source.

## Changes made for this repository

* Every file is in the Lean module system: a `module` header, `public import` of its imports, and
  `@[expose] public section`.
* Statements without proofs. Some lab theorems take a hypothesis written `type_of% @name`, the
  type of an open lab lemma that another file proves later. Where the proof uses only that type,
  the open lemma was replaced by `abbrev name_statement : Prop`, with the same statement, and
  `type_of% @name` by `name_statement`. This concerns 39 declarations in 19 files under
  `LeanLab/ExceptionalSet/`; the docstring of each says so. They are propositions, not claims; the
  proof of Theorem 1 proves each one where it is used as a hypothesis. No other statement changed.
* Fixes for Mathlib v4.35.0-rc3: `DirichletCharacter.absicssaOfAbsConv_eq_one`, the rc3 spelling,
  in `Prachar362`; a private lemma `gammaReal_conj_rc3` for the conjugate of the real Gamma factor,
  which rc3 lacks, in `SPLIT_knapowski_display72_1129`; nonzero facts for `field_simp` in
  `KnapowskiDisplay36` and `DecompJ200`.
* In `UpJ200/Lemma3MVItildeEval` the private abbreviation `cf` is now the public `cfTtilde`,
  because exported statements use it.
* Comments only: lab comments that spoke of placeholder proofs were reworded. Docstrings still
  carry the lab's history marks LEAF, SPLIT, CITED and CONDITIONAL ON; some also still call a step unproved,
  which describes the lab's earlier state; no declaration in this copy has a placeholder proof.
* The lab builds on Lean and Mathlib v4.35.0; this entry pins v4.35.0-rc3, because Palomar's
  Challenge renderer fails on later versions, PalomarRegistry/PalomarSubmission issue 161.

## What is proved

`LeanLab.ExceptionalSet.UpJ200.Decomp559b.theorem1_wire1217 : BrudernPerelli1998.Theorem1` has no
hypothesis. `#print axioms` on v4.35.0-rc3 prints `propext`, `Classical.choice` and `Quot.sound`.

The paper remarks that its constants are effective and that its argument does not use the
Siegel-Walfisz theorem. The Lean statement asserts only that the constants exist, and the Lean
proof uses Siegel's lower bound for `1 - β`, `siegel_gallagher28_proved1129`, whose constant is not
effective. The bound is proved here, not assumed.
