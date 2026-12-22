# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs, for the Theorem of
display 6 of Goldston 1990. AI agents, Claude by Anthropic, wrote it, except for the ported code.

## Ported code

`LeanLab/PNTPort/StrongPNT/`, other than `Bridge.lean`, is from PrimeNumberTheoremAnd commit
c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd project
contributors. Each file carries a notice, except Tactic/LinearCombinationPrime.lean, which only
re-exports Mathlib.Tactic.LinearCombinationPrime. These files are byte for byte the copies in
`entries/goldstonsuriajaya2021`, whose PORTING.md lists the changes made to them. `Bridge.lean` is
lab-written.

## Copies from another entry

`LeanLab/GoldbachAverage/`, `LeanLab/ChenExplicit/Statements.lean` and `LeanLab/PNTPort/` are byte
for byte the copies in `entries/goldstonsuriajaya2021`.

## Files of this entry

`LeanLab/GoldbachGaps/`, lab-written, converted to the module system:

* `Goldston1990Main.lean`: only the definitions `Jg`, `Rg`, `fejer` and `Theorem6` of the lab file.
  The corollaries, the pair correlation statement and their consequences are not copied.
* `Goldston1990Selberg.lean`: only `theta_window_const` and `jg_eq_sum` of the lab file, and
  `sum_unit_intervals` from the lab file `PNTPort/Selberg/AdditiveDiscrete.lean`.
* `Goldston1990Thm6Core.lean` and `Goldston1990Thm6.lean`: the lab files, with no change to the Lean
  code.
* `Goldston1990Thm6PNT.lean`: `theta_pnt_nat` and `theorem6_proved` of the lab file. The later
  consequences in that file are not copied.

No file in the entry other than the Challenge states anything without proof.

The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0.
