# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Togashi and Uchiyama 1964 entry
needs: the import closure of `LeanLab.AlmostPrimeSums.Decomp1544c.togashiUchiyama_of_lemma4`, in
`LeanLab/AlmostPrimeSums/Decomp1544c.lean`, 27 modules. With the Challenge and the Solution the
entry has 29 Lean files. The root proves the Theorem of page 60 of A. Togashi and S. Uchiyama,
J. Fac. Sci. Hokkaido Univ. Ser. I Math. 18 (1964), in the form of Section 5, from the paper's
Lemma 4 of page 63 as the named hypothesis `LowerSieveInput Ttwin ε`. The Solution adds the
wrapper `togashiUchiyama_theorem`, which takes Lemma 4 for every `ε > 0`.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab, Claude by Anthropic and Codex by
  OpenAI, under Steve Hubbard's direction; the file headers name the Codex tasks.
* The four files under `LeanLab/PNTSieve/` are third-party code by Arend Mellendijk, ported
  from PrimeNumberTheoremAnd, Apache-2.0; see THIRD_PARTY.md.
* Claude did the packaging for this repository.

## Ported code from Mathlib

`LeanLab/AlmostPrimeSums/Decomp1544a.lean` holds one theorem, `isLocalHom_castHom_pow_port`, and
one instance, `isLocalRing_zmod_pow_port`, ported from Mathlib, added there after v4.35.0-rc3.

## Origin of the files

The lab is the repository sthubbar/lean-lab, commit `120103be91`.

### Copied from entries/helfgottmajor, 9 files

These were already ported there to the Lean module system for Lean and Mathlib v4.35.0-rc3 and
are identical to the lab files at `120103be91` apart from that header and comment rewording;
they are copied byte for byte.

* `LeanLab/ChenExplicit/GammaBounds.lean`
* `LeanLab/ChenExplicit/Statements.lean`
* `LeanLab/Common/Goldbach.lean`
* `LeanLab/HeathBrown1985/Elementary.lean`
* `LeanLab/HeathBrown1985/Statements.lean`
* `LeanLab/PNTSieve/AuxResults.lean`
* `LeanLab/PNTSieve/Basic.lean`
* `LeanLab/PNTSieve/Selberg.lean`
* `LeanLab/PNTSieve/SelbergBounds.lean`

### Converted here from the lab, 18 files

* `LeanLab/AlmostPrimeSums/`: `Decomp1544a`, `Decomp1544b`, `Decomp1544c`, `S3Asymptotic`,
  `S3Bound`, `S3Small`, `TogashiUchiyama`, `TogashiUchiyamaConvex`, `TogashiUchiyamaCount`,
  `TogashiUchiyamaEpsilon`, `TogashiUchiyamaScale`, `TogashiUchiyamaSection5`.
* `LeanLab/AlmostPrimes/`: `DDLemma21`, `DDLemma22`, `Decomp1528a`, `Decomp1528b`.
* `LeanLab/HeathBrown1985/`: `DivisorEps`, `Vaughan`.

Each was converted from plain `import` to the module system: a `module` header,
`public import`, the module docstring after the imports, and `@[expose] public section`. The
`#print axioms` lines were dropped.

## Changes

* Declarations removed: none. Every declaration of the 27 lab files is kept.
* Statements and proofs: unchanged. No file needed a proof change for v4.35.0-rc3.
* Comments only:
  * Notes on build checks and on placeholder counts in the module docstrings of
    `Decomp1528a`, `Decomp1528b`, `Decomp1544a`, `Decomp1544b`, `Decomp1544c`,
    `TogashiUchiyama` and `DivisorEps` were reworded.
  * `Decomp1544b`: the module docstring called `rhoK_moment` an open leaf and
    `Decomp1528b.mertens2_block` conditional; both are proved (theorem `rhoK_moment` in this
    file, `mertens2_block` in `AlmostPrimes/Decomp1528b.lean`). That docstring and the doc
    comments of `rhoK_partial`, `lemma3`, `prime_square_sum` and `Wq_lower` now say so.
  * `Decomp1544c`: the module docstring, the doc comment of `upperSieveInput_of_leaves` and
    the doc comment of the root `togashiUchiyama_of_lemma4` now say that the result is
    conditional on Lemma 4 only, the paper's own Lemma 4 of page 63, whose proof the paper
    only sketches; the older text said "modulo the leaves".
  * `TogashiUchiyamaScale`: the doc comments of `LowerSieveInput` and `UpperSieveInput` called
    both "cited" inputs. `LowerSieveInput` is now described as the paper's own Lemma 4, a named
    hypothesis; `UpperSieveInput` as proved by `Decomp1544c.upperSieveInput_of_leaves`.
