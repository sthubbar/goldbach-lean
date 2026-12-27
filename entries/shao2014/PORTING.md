# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Shao 2014 entry needs: 169 modules,
the import closure of `LeanLab.DensityGoldbach.Decomp408e`, which imports `Decomp408c` and
`Decomp408b`, together with `LeanLab.DensityGoldbach.SharpDensity` and
`LeanLab.DensityGoldbach.U1506Vacuity`, taken from the lab tree of 2026-12-27, commit
242667fdc62d8025397a7922c3c9db95f1af9116. They prove Theorems 1.1 and 1.3 of X. Shao, A density
version of the Vinogradov three primes theorem, arXiv 1206.6139, and Theorem 1.1 of H. Li and
H. Pan, arXiv math/0701240, which Shao quotes as Theorem 1.2. Binary Goldbach is open; nothing here
claims it.

By folder: 75 files of `DensityGoldbach/`, 71 of `PNTPort/`, 7 of `PNTSieve/`, 4 of
`HeathBrown1985/`, 3 each of `AlmostPrimes/` and `Routes/`, 2 of `HardyLittlewood1923/`, and one
each of `ChenExplicit/`, `Common/`, `ExceptionalSet/` and `VanDerCorput1939/`.

124 of the 169 files are also in `entries/alsetrishao2024/LeanLab` and 123 of them were copied from
there unchanged. Each was compared with a fresh conversion of the current lab file, and the only
differences are the module header, the port fixes, comment rewording and removals listed in the
PORTING.md of that entry, which apply here unchanged. The exception is
`DensityGoldbach/Statements.lean`, which keeps more definitions here, see below. The other 45 files,
all in `DensityGoldbach/`, are new in this repository. They were converted from the lab with no
change to the Lean code beyond the module header and the removal of `#print axioms` lines, except
the changes listed below.

## Who wrote the code

AI agents wrote all lab Lean code. By the lab's commit history and file headers:

* Claude, by Anthropic, wrote every file in `DensityGoldbach/` not named below, among them the
  definitions in `Statements.lean`, Shao's Propositions 1.4 and 1.6, Li and Pan's local theorem and
  its Corollary 2.1, the sharpness example, and the check that all primes have density 1 in every
  reduced class, between 2026-10-16 and 2026-10-25. The other shared files are attributed in the
  PORTING.md of the entry alsetrishao2024.
* Codex, by OpenAI, lab task 408, 2026-11-06, wrote the decomposition of the three theorems: the
  statements of the steps and the final assemblies in `Decomp408a`, `Decomp408b`, `Decomp408c` and
  `Decomp408e`, and `Fourier408`, `Holder408`, `Stability408`, `Smoothing408`, `Profiles408` and the
  first part of `Counting408`.
* Kimi K3.1 Pro, by Moonshot AI, run by the lab's prover runner Open Math OS, 2026-11-06, proved
  `popular_triples` in `Counting408`, the Pollard type count of representations, with its helper
  lemmas.
* DeepSeek V4.1 Flash, by DeepSeek, run by Open Math OS, proved `local_profile` and
  `weighted_lifting_mixed` in `Decomp408b`, `global_profile` in `Decomp408c` and
  `mixed_global_profile` in `Decomp408e`, on 2026-11-06, and `large_spectrum_mid_nine_quarters` in
  `Restriction408`, on 2026-12-22, each with its helper lemmas.
* Claude Opus 5.5 wrote the frame of `Restriction408`, 2026-11-23, and Claude Opus 5.6 connected it to
  `Decomp408b.restriction_five_halves`, 2026-12-26, and packaged this entry.

The model names Kimi and DeepSeek are those in the lab's commit messages.

## Ported code

* `LeanLab/PNTPort/StrongPNT/`, 16 files, from PrimeNumberTheoremAnd commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd
  project contributors: the zero-free region for ζ, Mellin calculus, residue calculus on
  rectangles, bounds for ζ and the strong prime number theorem. `Auxiliary.lean` keeps its upstream
  line, Copyright (c) 2024 Michael Stoll, and `Tactic/AdditiveCombination.lean` keeps its upstream
  line, Copyright (c) 2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario Carneiro and Heather
  Macbeth. Each file carries a notice. Same files and same changes as in the Heath-Brown 1985,
  Bombieri-Vinogradov 1965 and Hardy-Littlewood 1923 entries; see their PORTING.md.
  `StrongPNT/Bridge.lean` is lab-written.
* `LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean`, `SelbergBounds.lean` and
  `BrunTitchmarsh.lean`, from the same commit, Apache-2.0, written by Arend Mellendijk: the
  Selberg sieve, its bounds and the Brun-Titchmarsh inequality. Each file keeps its copyright line
  and carries a notice of the port. They are the copies in the Hardy-Littlewood 1923 entry, whose
  PORTING.md and that of the Brun 1919 entry list the changes. `PNTSieve/BrunTitchmarshAP.lean`
  and `PNTSieve/MertensUpper.lean` are lab-written.
* `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from the ported PrimeNumberTheoremAnd
  file `StrongPNT/MediumPNT.lean`, commit c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0,
  original authors the PrimeNumberTheoremAnd project contributors:
  `SmoothedChebyshevDirichlet` and its two auxiliary lemmas, with an AI-written generalisation of
  the coefficients.

## Changes made for this repository

* The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0, because Palomar's
  Challenge renderer fails on later versions. The copied files carry the port fixes of the entries
  they come from. Among the 45 new files three needed fixes, in proof steps only: in
  `Counting408` the last step of `eq_univ_of_translate_inter`, in `LiPanLocal` four steps on `-x`
  and `n - x` in `lp_D0` and `liPan12_prime`, and in `Decomp408b` the step on `-r` in
  `weighted_lifting_mixed_proof` use explicit terms where `ring`, `rw` and `simp` on rc3 do not
  simplify these expressions in `ZMod p`.
* Every file is in the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`.
* `DensityGoldbach/Statements.lean`: the lab keeps placeholders without proof next to its
  definitions. All were removed: `shao_1_1`, `liPan`, `shao_1_3`, `prop_1_4`, `alsetriShao_1_2` and
  `alsetriShao_1_1`. The first five are proved elsewhere in this entry, as
  `Decomp408c.shao_1_1_decomposed`, `Decomp408e.liPan_decomposed`,
  `Decomp408b.shao_1_3_decomposed`, `prop_1_4_proved` and `U1502.alsetriShao_1_2`. The definition
  `AlsetriShao11`, used only by the sixth, was removed too; that theorem is proved in another form
  in the entry alsetrishao2024. The kept definitions are unchanged; docstrings name the papers
  instead of lab paper numbers.
* `DensityGoldbach/Alsetri2025.lean`: the unproved placeholders `alsetri_1_1` and `alsetri_1_2`, of
  A. Alsetri, arXiv 2505.09648, were removed. `DensityGoldbach/AlsetriTransfer.lean`: the unproved
  placeholder `alsetri_prop_4_1` was removed; its statement, the transference principle in
  Alsetri's restatement of Shao's Proposition 4.1, is proved as
  `Decomp408a.alsetri_prop_4_1_decomposed`. No theorem of this entry used a placeholder.
* `ExceptionalSet/Statements.lean`: the unproved cited statements were already removed in the copy
  of the entry it comes from.
* `DensityGoldbach/Restriction408.lean` is the lab file
  `SPLIT_feed1122_restriction_five_halves.lean` under a new name. Its module comment and the
  docstrings of the `Decomp408` files that still called proved steps open or conditional were
  corrected.
* No file in the entry other than the Challenge states anything without proof.

## Kernel computation

Five files `DensityGoldbach/Lemma23C*.lean` check finite cases of Shao's Lemma 2.3 in `ZMod 15` by
`decide +kernel`, eleven checks in all. `sharp_105` in `AlsetriShaoLocal` is one more, used by no
compared theorem. There is no `native_decide`.
