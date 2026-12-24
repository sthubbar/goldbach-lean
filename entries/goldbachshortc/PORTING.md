# Provenance of the LeanLab files

## Vendored code: `LeanLab/Vendor/GoldbachRH/`, 23 files

These are the 23 Lean files of `lean/GoldbachRH/` in A. Vynohradov's repository
https://github.com/anser-software/goldbach-numbers-in-short-intervals, commit
471d1c374c326bb26730940269cca3677e5c0817, version 0.7, doi:10.5281/zenodo.24441477,
Copyright (c) 2026 Anton Vynohradov, MIT licence. The licence text is in
`THIRD_PARTY/GoldbachRH-LICENSE`. Inside them:

* the seven `Prop13*.lean` files, the proof of the script T row of Proposition 13 from cited
  results, are by Avinash Bhojanapalli, pull request 2 of that repository;
* the four `CoverFM*.lean` files formalize the first moment refinement of the cover lemma, which
  is due to He Li, issue 1 of that repository.

Upstream builds on Lean v4.36.0. The lab copy builds on Lean and Mathlib v4.35.0, this entry on
v4.35.0-rc3.

### Every change to the vendored files

1. Module paths. Upstream imports `GoldbachRH.X`; the copies import
   `LeanLab.Vendor.GoldbachRH.X`. The namespaces `GoldbachRH` and `GoldbachRH.Prop13` are
   unchanged.
2. Module system, all 23 files: a `module` header, `import` became `public import`, and
   `@[expose] public section` was added after the module doc comment.
3. Attribution, all 23 files: a `## Provenance` paragraph was appended inside the module doc
   comment, naming the upstream file, URL, commit, DOI, copyright and licence, and for the
   `Prop13*` and `CoverFM*` files the contributor above.
4. `Lemma7.lean`, one name, a lab patch for the Mathlib of v4.35.0: `sum_le_tsum` became
   `ENNReal.sum_le_tsum`.
5. `Prop13Main.lean`, one name, a lab patch for the Mathlib of v4.35.0: `tsum_le_tsum` became
   `ENNReal.tsum_le_tsum`.

No statement and no other proof line was changed. No vendored file has `sorry`, `native_decide`
or an `axiom` declaration.

## Lab code: `LeanLab/Routes/`, 5 files

`Routes/GoldbachSub/Defs.lean`, `Master.lean`, `TRow.lean`, `RangeG.lean` and
`Routes/GoldbachShortC.lean` are from Steve Hubbard's Lean Lab, sthubbar/lean-lab, a private
repository, commit 87898a495b, written by an AI agent, Claude by Anthropic, on 2026-12-11, Apache-2.0. They rerun
three steps of the vendored argument with the relative interval length free and prove the range
inequality for `H = (log x - 2 log log x)² + K log x`.

Changes made for this repository:

* Module system, all 5 files: `module`, `public import`, `@[expose] public section`.
* `Routes/GoldbachShortC.lean`: the structure `RHZeros` with five fields became a plain
  definition, the conjunction `ExplicitFormulaPsi ∧ WeilR ∧ WeilEn ∧ ZeroCount ∧ NoLowZeros`, so
  that the Challenge can restate it; the proof of `goldbach_c_all` destructures it with one
  `obtain`. No other statement or proof was changed.
* The repository pins Lean and Mathlib v4.35.0-rc3, not the lab's v4.35.0, as every other entry
  here does.

## The Challenge file

`ChallengeGoldbachShortC.lean` contains one proved lemma, `GoldbachRH.finite_zerosUpTo`, copied
with its proof from `Zeros.lean`, because the definition `zerosUpTo` is built from it. Every
other declaration there is a definition, or one of the two theorems with `sorry`.
