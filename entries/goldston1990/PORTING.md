# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs, for the Theorem of
display 6 and Corollaries 1 and 2 of Goldston 1990. AI agents, Claude by Anthropic, wrote it,
except for the ported code.

## Ported code

`LeanLab/PNTPort/StrongPNT/`, other than `Bridge.lean`, is from PrimeNumberTheoremAnd commit
c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd project
contributors. Each file carries a notice, except Tactic/LinearCombinationPrime.lean, which only
re-exports Mathlib.Tactic.LinearCombinationPrime. These files are byte for byte the copies in
`entries/goldstonsuriajaya2021`, whose PORTING.md lists the changes made to them. `Bridge.lean` is
lab-written.

`Auxiliary.lean` keeps its upstream line,
Copyright (c) 2024 Michael Stoll, author Michael Stoll. `Tactic/AdditiveCombination.lean` keeps its
upstream line, Copyright (c) 2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario Carneiro and
Heather Macbeth.

`LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean` and `SelbergBounds.lean`, the
Selberg sieve and its bounds, are from the same PrimeNumberTheoremAnd commit,
`PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/`, Apache-2.0, written by Arend Mellendijk. Each
file keeps its copyright line and carries a notice of the port. The changes made to them are listed
in `entries/schnirelmann1933/PORTING.md`.

## Copies from other entries

`LeanLab/GoldbachAverage/`, `LeanLab/ChenExplicit/Statements.lean` and `LeanLab/PNTPort/` are byte
for byte the copies in `entries/goldstonsuriajaya2021`.

`LeanLab/PNTSieve/`, `LeanLab/Common/Goldbach.lean`, `LeanLab/Schnirelmann/Inequality.lean` and
`LeanLab/SchnirelmannGoldbach/` are copies of the files in `entries/schnirelmann1933`, lab-written
apart from `PNTSieve/`. They are byte for byte the same except
`SchnirelmannGoldbach/Statements.lean`, where only comments were changed, because the file they
named is not copied here. The `S1/` files are the Selberg sieve bound for the number of ways to
write a number as a sum of two primes, along Nathanson GTM 164 Chapter 7.

## Files of this entry

`LeanLab/GoldbachGaps/` and `LeanLab/LZPowersOfTwo/`, lab-written, converted to the module system:

* `Goldston1990Main.lean`: the definitions `Jg`, `Rg`, `rg`, `fejer`, `Theorem6`, `Corollary1` and
  `Corollary2`.
* `Goldston1990MainFacts.lean`: `log_cube_ge_one`, `K_le_N` and `Rg_nonneg` of the lab file
  `Goldston1990Main.lean`.
* `Goldston1990Selberg.lean`: `theta_window_const` and `jg_eq_sum` of the lab file, and
  `sum_unit_intervals` from the lab file `PNTPort/Selberg/AdditiveDiscrete.lean`.
* `Goldston1990Thm6Core.lean` and `Goldston1990Thm6.lean`: the lab files, with no change to the Lean
  code.
* `Goldston1990Thm6PNT.lean`: `theta_pnt_nat` and `theorem6_proved` of the lab file.
* `Goldston1990Barrier.lean`, `Goldston1990Display10.lean`, `VarianceTransfer.lean`,
  `Decomp1520.lean`, `DecompJ205.lean`, `Feed1122LeafCorollary1.lean`, `Goldston1990Cor2.lean`,
  `DecompJ610.lean` and `LZPowersOfTwo/Burst8PNT.lean`: only the declarations of the lab files that
  the proofs of the two corollaries use, with shortened module comments.
* `DecompJ610.lean` also has a lemma `S1_sieve_upper`, the same two line deduction from `S1u_holds`
  as in the lab file `SchnirelmannGoldbach/Discharged.lean`, which is not copied.
* `Goldston1990Corollaries.lean`: new, states `corollary1_proved` and `corollary2_proved`.

No file in the entry other than the Challenge states anything without proof.

The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0. The declarations added for
the corollaries needed no change to their code for rc3.
