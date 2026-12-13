# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Deshouillers, te Riele and Saouter
1998 entry needs: 426 modules, the import closure of
`LeanLab.DtRS1998.DQ3.theorem2_of_table2_hyp`, in `LeanLab/DtRS1998/DQ3Assembly.lean`, less one
file set aside (below). They are taken from the lab repository sthubbar/lean-lab at commit
120103be918eb80ba74faab694c0c31ccbbe8336 of 2026-12-13, on Lean and Mathlib v4.35.0, and
converted to the Lean module system for Lean and Mathlib v4.35.0-rc3. That commit contains
ee5c60ef63, so `Decomp270a.lean` imports `Decomp372a`, `Decomp372b` and `Decomp372c`, and those
are vendored here.

The root proves Theorem 2 on page 206 of J.-M. Deshouillers, H. J. J. te Riele and Y. Saouter,
New experimental results concerning the Goldbach conjecture, ANTS-III, LNCS 1423 (1998): the
first family, i = 3 to 20, outright, and the second family, i = 20 to 30, from the hypothesis
`DtRSTable2Hyp`, which carries the Table 2 prime lists of page 214. Binary Goldbach remains
open; nothing here claims it.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab under Steve Hubbard's direction:
  Claude by Anthropic and Codex by OpenAI. Codex wrote the files whose headers name a CODEX
  task (tasks 71, 121, 270, 294, 372, 395, 427 and 445, and task 72 for the Pratt
  certificates). Files whose headers say only that AI wrote the Lean code come from the lab's
  route runs, which run Claude; some of their proofs may be by Codex or other lab prover
  agents.
* No file of this entry is third-party code.
* Claude did the packaging for this repository.

## Conversion to the module system

Every file got a `module` header, `public import` in place of `import`, its module docstring
after the imports, and `@[expose] public section`. The 1027 `#print` commands of the lab
files were dropped. No statement or proof was changed, and every `set_option` (among them
`maxRecDepth`, `maxHeartbeats` and `Elab.async`) is kept as it was. The kernel-checked
`decide` proofs are untouched. The Pocklington certificate files
`LeanLab/DtRS1998/Pocklington*.lean` (30 files, the largest `PocklingtonB7Row100.lean`) are
byte-identical to the lab apart from the module header and, in 25 of them, the one reworded
line of the module docstring listed below.

`LeanLab/Common/Goldbach.lean` is copied from `entries/helfgottmajor` of this repository,
where it was already converted; its content is the lab file's.

## Files set aside or renamed

* `LeanLab/DtRS1998/Decomp500a.lean` is not included. It held only the eleven Table 2 row
  leaves `table2_row_20` to `table2_row_30`, all open in the lab, and nothing that the root
  uses. Its import is removed from `Decomp121bSecond.lean`.
* A lab scaffolding file named after a person became `LeanLab/MinimalPartition/Basic.lean`,
  namespace `LeanLab.MinimalPartition`, as in `entries/bhowmikgrimmelt2026` and
  `entries/linnik1951`; only the namespace and comments changed. `Verifications/Statements.lean`
  imports and uses the new name.

## Declarations removed

Each removed declaration was open in the lab or used one that was, and none is used by the
root. 22 in all:

* `DtRS1998/Decomp500a.lean`: `table2_row_20` to `table2_row_30` (11, with the file).
* `DtRS1998/DQ3Decisions.lean`: `hyp_of_leaves`, the hypothesis from those leaves.
* `DtRS1998/Decomp121bSecond.lean`: `table2_certificates_lower`,
  `table2_certificates_upper`.
* `DtRS1998/Decomp121b.lean`: `second_family`, `theorem2`, the unconditional forms that rest
  on the leaves. `theorem2_of_remaining` and `first_family_remaining` stay.
* `Verifications/OeSHPTables.lean`: `OeSHP.minGB_le_9781`, `OeSHP.maxGap`.
* `Verifications/Statements.lean`: `oesilva_even`, `helfgott_platt_ternary`, `richstein`,
  `dtrs`, `sinisalo`, `saouter`, `gvltr_max`, `gvltr_ratio`, records of other papers' results
  that the lab cites and does not prove.

## Comments reworded

Comments that named the forbidden words of the registry were reworded, with the same meaning:
lines that named the tactics a file avoids now say "Kernel evaluation only, no extra trust." or
"kernel evaluation only"; lines that said a file has no placeholder proofs say that
in other words. Files: `Common/GoldbachSmall.lean`, `DtRS1998/DQ3Assembly.lean`,
`DQ3Decisions.lean`, `Decomp121b.lean`, `Decomp121bSecond.lean`, `Decomp395a/b/c.lean`,
`Decomp427a/b/c.lean`, `Decomp445a/b/c.lean`, `PocklingtonB7.lean`, `PocklingtonB7Lucas.lean`,
`PocklingtonB7Row90/95/100.lean`, the 20 files `PocklingtonS6Row*G*.lean`,
`Tao2012/SmallRange.lean`, `Tao2012/Statements.lean`, `Verifications/OeSHPTables.lean`,
`Verifications/Pratt.lean`, `Verifications/Statements.lean` and `MinimalPartition/Basic.lean`.
The module docstring of `DQ3Assembly.lean` lost its lab build note, and the docstrings of
`Table2RowCert` and `row20_twin` in `DQ3Decisions.lean` no longer point to `Decomp500a`.

## Build

The Decomp121b closure holds the Pocklington certificate rows and the coverage windows of the
first family; the lab built it on a large machine. No proof needed a change for
v4.35.0-rc3: the shared files match those already built in other entries of this repository.
