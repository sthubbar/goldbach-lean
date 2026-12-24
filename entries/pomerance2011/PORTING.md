# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Pomerance 2011 entry needs: the
import closure of `LeanLab.HelfgottMajor.PomeranceInt682.pomerance_theorem_1_int`, in
`LeanLab/HelfgottMajor/PomeranceInt682.lean`, 31 modules. The root proves Theorem 1 on page 3
of C. Pomerance, Remarks on the Pólya–Vinogradov inequality, Integers 11A (2011), Article A19,
for every closed interval of integers, with no hypotheses beyond those of the theorem.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab, Claude by Anthropic, under Steve
  Hubbard's direction. No file of this entry is third-party code, and no file header
  names a Codex task.
* Claude did the packaging for this repository.

## Origin of the files

The lab is the repository sthubbar/lean-lab. Two files are new in this entry; the other 29 are
copied unchanged from `entries/helfgottmajor` of this repository, where they were already
ported from the lab to the Lean module system for Lean and Mathlib v4.35.0-rc3, with the
changes listed in that entry's PORTING.md (declarations removed from `PV420Split1122.lean`,
`PV420Wire1122.lean`, `PVCases1122.lean`, `PVCotTail1122.lean`, `PVEvenTrunc1122.lean`,
`PVEvenWire1122.lean`, `PVLemmasWire1122.lean`, `PVOddChainWire1122.lean`,
`PVOddTrunc1122.lean` and `PVTailWire1122.lean`, and the `q = 2` fixes in `PVOddSmall1122.lean`
and `PVCases1122.lean`). The 29 files are the import closure of `PVTailWire1122`,
`PVLemmasWire1122` and `PV420Split1122`; the other files of that entry are not included.

### New in this entry, from the lab, ported here

* `LeanLab/HelfgottMajor/PomeranceThm1_1122.lean`: `pomerance_theorem_1`, Theorem 1 for
  intervals of natural numbers, assembled from `PVTailWire1122.pomerance_even_case` and
  `PVTailWire1122.pomerance_odd_case`.
* `LeanLab/HelfgottMajor/PomeranceInt682.lean`: `pomerance_theorem_1_int`, Theorem 1 for
  intervals of integers, by a shift of the interval by a multiple of the modulus.

Both were converted from plain `import` to the module system: a `module` header,
`public import`, the module docstring after the imports, and `@[expose] public section`. The
statements and proofs are unchanged.

### Copied from entries/helfgottmajor

* `LeanLab/HelfgottMajor/PV420Split1122.lean`
* `LeanLab/HelfgottMajor/PV420Wire1122.lean`
* `LeanLab/HelfgottMajor/PVAbsSinFourier1122.lean`
* `LeanLab/HelfgottMajor/PVCases1122.lean`
* `LeanLab/HelfgottMajor/PVCosLower1122.lean`
* `LeanLab/HelfgottMajor/PVCotIdentity1122.lean`
* `LeanLab/HelfgottMajor/PVCotTail1122.lean`
* `LeanLab/HelfgottMajor/PVEvenPolya1122.lean`
* `LeanLab/HelfgottMajor/PVEvenTrunc1122.lean`
* `LeanLab/HelfgottMajor/PVEvenWire1122.lean`
* `LeanLab/HelfgottMajor/PVLemmas1122.lean`
* `LeanLab/HelfgottMajor/PVLemmasWire1122.lean`
* `LeanLab/HelfgottMajor/PVOddChainWire1122.lean`
* `LeanLab/HelfgottMajor/PVOddCot1122.lean`
* `LeanLab/HelfgottMajor/PVOddCotBound1122.lean`
* `LeanLab/HelfgottMajor/PVOddFold1122.lean`
* `LeanLab/HelfgottMajor/PVOddLarge1122.lean`
* `LeanLab/HelfgottMajor/PVOddSmall1122.lean`
* `LeanLab/HelfgottMajor/PVOddTrunc1122.lean`
* `LeanLab/HelfgottMajor/PVSec4Core1122.lean`
* `LeanLab/HelfgottMajor/PVTailAbel1122.lean`
* `LeanLab/HelfgottMajor/PVTailWire1122.lean`
* `LeanLab/PNTPort/BV/PolyaVinogradov.lean`
* `LeanLab/PNTPort/LargeSieve/Basic.lean`
* `LeanLab/PNTPort/LargeSieve/Dual.lean`
* `LeanLab/PNTPort/LargeSieve/Farey.lean`
* `LeanLab/PNTPort/LargeSieve/Multiplicative.lean`
* `LeanLab/PNTPort/LargeSieve/Parseval.lean`
* `LeanLab/PNTPort/LargeSieve/PrimeSieve.lean`

The seven files under `LeanLab/PNTPort/` are lab-written, despite the folder name: the
Pólya–Vinogradov inequality with constant `√q (1 + log q)` and a weak form of the analytic
large sieve, as their headers say.

## What is proved

`pomerance_theorem_1_int` bounds `‖∑ m ∈ Icc M N, χ (m : ZMod q)‖` for a primitive
`χ : DirichletCharacter ℂ q` with `1 < q` and all integers `M` and `N`, by the even constants
when `χ (-1) = 1` and the odd constants otherwise. `#print axioms` of the root gives exactly
`propext`, `Classical.choice` and `Quot.sound`.
