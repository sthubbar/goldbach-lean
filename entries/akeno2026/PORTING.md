# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Akeno 2026 entry needs: the import
closure of the lab root `LeanLab.Akeno2026.Decomp86.akeno_thm2_1_assembled`, in
`LeanLab/Akeno2026/Decomp86.lean`, 16 modules. With `ChallengeAkeno2026.lean` and
`SolutionAkeno2026.lean` the entry has 18 Lean files.

The compared theorem is `LeanLab.Akeno2026.Decomp86.akeno_thm2_1_printed`, Theorem 2.1 of
M. Akeno, On the level of distribution of Goldbach primes and its applications, arXiv
2606.29559v1, equation (2) on page 4, with the printed first term `D/q`. arXiv also lists a
version 2 of the preprint; it was not compared with this entry. The lab root proves
the older lab form `ExpSumBound`, with `D^2/q`, by weakening the printed form; the Solution
file states the printed form with the root's proof term before that weakening step.

## Who wrote the code

* `LeanLab/Akeno2026/Statements.lean` and `LeanLab/Common/Goldbach.lean`: Claude agents of
  the Lean Lab.
* `ExpSumPrinted.lean`, `DiophantineCount.lean`, `DiophantineSmall.lean` and
  `DiophantineBlocks.lean` (Lemma 2.3): Codex agents, lab task 42.
* `Decomp86.lean` and the files with suffix `86`, `Balance86`, `Cauchy86`, `Correlation86`,
  `Kernel86`, `Localization86`, `Phase86`, `Vaughan86`, `VaughanCoeffs86` and `Weight86`:
  Codex agents, lab tasks 86, 209 and 229, which wrote the decomposition of Theorem 2.1
  into leaves and proved Lemma 2.2, the dense case of Lemma 2.4, and the Type I and Type II
  estimates (7) and (8).
* Two leaves of `Decomp86.lean` were proved by DeepSeek V4.1 Flash in the lab's Open Math OS
  prover pipeline: `counting24_sparse_proof`, the sparse case of Lemma 2.4, with its private
  helpers, and `vaughan_transfer_proof`, the transfer from (7) and (8) to Theorem 2.1 by
  Vaughan's identity, with its private helpers.
* Claude did the packaging for this repository.

No file of this entry is a copy of a third-party file. `LeanLab/Akeno2026/Decomp86.lean` does
use Mathlib code, licensed under the Apache License, Version 2.0: the lemmas
`norm_fourier_le_integral_norm_port` and `one_add_pow_mul_norm_fourier_le_port` are ports of
Mathlib's `Real.norm_fourier_le_integral_norm` and `Real.one_add_pow_mul_norm_fourier_le`, added
after v4.35.0-rc3, and a reindexing step in `weighted_convolution_sum` follows Mathlib's
`ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter`.

## Origin of the files

The lab is the private repository sthubbar/lean-lab, read at commit `120103be91`.

### Copied from entries/helfgottmajor

* `LeanLab/Common/Goldbach.lean`, already in the module system; its code matches lean-lab
  `120103be91` apart from the module header.

### Converted from lean-lab 120103be91

* `LeanLab/Akeno2026/Balance86.lean`
* `LeanLab/Akeno2026/Cauchy86.lean`
* `LeanLab/Akeno2026/Correlation86.lean`
* `LeanLab/Akeno2026/Decomp86.lean`
* `LeanLab/Akeno2026/DiophantineBlocks.lean`
* `LeanLab/Akeno2026/DiophantineCount.lean`
* `LeanLab/Akeno2026/DiophantineSmall.lean`
* `LeanLab/Akeno2026/ExpSumPrinted.lean`
* `LeanLab/Akeno2026/Kernel86.lean`
* `LeanLab/Akeno2026/Localization86.lean`
* `LeanLab/Akeno2026/Phase86.lean`
* `LeanLab/Akeno2026/Statements.lean`
* `LeanLab/Akeno2026/Vaughan86.lean`
* `LeanLab/Akeno2026/VaughanCoeffs86.lean`
* `LeanLab/Akeno2026/Weight86.lean`

## Changes made for this repository

* Every file is in the Lean module system: a `module` header, `public import` in place of
  `import`, the module docstring after the imports, and `@[expose] public section`.
* `LeanLab/Akeno2026/Statements.lean`: the lab states the paper's other results there with
  placeholder proofs, so that other lab files can cite them. None is used by the root, and
  no other file names them. The 5 declarations removed: `akeno_thm1_1`, `akeno_thm3_1`,
  `akeno_thm2_1`, `akeno_thm1_2`, `akeno_thm1_3`, with their section header.
* Comments only, no statement or proof changed: section headers of `Statements.lean` and
  the module docstring and progress notes of `Decomp86.lean` no longer describe the removed
  declarations or say that a leaf is still open; the docstrings of
  `ExpSumBoundPrinted` and `expSumBound_of_printed` (in `ExpSumPrinted.lean`) and of
  `vaughan_transfer` and `akeno_thm2_1_assembled` (in `Decomp86.lean`) now say that the
  printed estimate is proved, where the lab text still called it conditional on a cited input.
* `SolutionAkeno2026.lean` adds the theorem `akeno_thm2_1_printed : ExpSumBoundPrinted` in
  namespace `LeanLab.Akeno2026.Decomp86`. Its proof is the inner term of the root's proof,
  copied character for character:
  `vaughan_transfer (typeI7 localization22 hc) (typeII8 localization22 hc)` with
  `hc : Counting24 := counting24 lemma23`.
* `LeanLab/Akeno2026/Decomp86.lean` carries the two Mathlib ports named above, which
  v4.35.0-rc3 lacks.
* No proof was changed for Lean and Mathlib v4.35.0-rc3. The lab built these files on an
  earlier toolchain; the build of this entry on GitHub is the check on rc3.

## What is proved

`akeno_thm2_1_printed` is equation (2) of Theorem 2.1 with an explicit constant `C ≥ 0`
depending on `ε` and `w`, for `1 ≤ X`, `0 < D ≤ X`, `0 ≤ α ≤ 1`, `a : ℤ`, `1 ≤ q`,
`Int.gcd a q = 1` and `|α - a/q| ≤ 1/q^2`. A closure walk of the lab root at `120103be91`
reached 197 declarations and found no unproved declaration, no `native_decide` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.
