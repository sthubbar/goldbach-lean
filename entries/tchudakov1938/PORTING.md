# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Tchudakov 1938 entry needs: the
import closure of `LeanLab.Tchudakov1938.theorem1`, in `LeanLab/Tchudakov1938/Main.lean`,
115 modules. With `ChallengeTchudakov1938.lean` and `SolutionTchudakov1938.lean` the entry has
117 Lean files. The root proves inequality (1) on page 26 of N. G. Tchudakov (Chudakov),
Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya 2:1 (1938), 25-40, for every natural
x >= 2, with no hypothesis.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab, Claude by Anthropic, under Steve
  Hubbard's direction.
* `LeanLab/PNTPort/StrongPNT/` (16 of its 17 files) and the narrow ports in
  `LeanLab/PNTPort/Perron/` are ported from PrimeNumberTheoremAnd; see THIRD_PARTY.md.
* Claude did the packaging for this repository.

## Origin of the files

The lab is the repository sthubbar/lean-lab, commit 120103be918eb80ba74faab694c0c31ccbbe8336.

### Copied from entries/helfgottmajor, 67 files

Where a closure module is already in `entries/helfgottmajor` of this repository, its file is
copied from there, unchanged except for one comment word in `ChenExplicit/Statements.lean`
(see Comments):

* `LeanLab/PNTPort/DirichletZF/`, 21 files; `LeanLab/PNTPort/StrongPNT/`, 17 files;
  `LeanLab/PNTPort/BV/`, 8 files; `LeanLab/PNTPort/PsiChi/`, 7 files;
  `LeanLab/PNTPort/LargeSieve/`, 6 files;
* `LeanLab/ChebyshevExplicit/Psi30.lean`, `LeanLab/ChenExplicit/Statements.lean`,
  `LeanLab/Common/Goldbach.lean`, `LeanLab/DERZ1997/Statements.lean`,
  `LeanLab/HeathBrown1985/DivMoments.lean`, `Elementary.lean`, `Lemma2.lean` and
  `Statements.lean`.

Those copies carry the changes that entry's PORTING.md lists, among them the fixes for
v4.35.0-rc3: in `StrongPNT/MediumPNT.lean` a `rw [Set.uIoc_of_le ...]`; in
`StrongPNT/MellinCalculus.lean` the measurability step `Smeas`; in
`StrongPNT/ResidueCalcOnRectangles.lean` `open Complex` without `hiding arctan`; in
`ChebyshevExplicit/Psi30.lean` an added `public import Mathlib.Data.Nat.Prime.Factorial`;
`StrongPNT/Tactic/LinearCombinationPrime.lean` reduced to a re-export of Mathlib; in
`StrongPNT/Tactic/AdditiveCombination.lean` the docstring example takes `qc` and `hqc` as
hypotheses; a private `import Mathlib` in `DirichletZF/Estermann.lean`, `DirichletZF/Growth.lean`,
`StrongPNT/MediumPNT.lean` and `StrongPNT/ZetaBounds.lean`. From `DERZ1997/Statements.lean`
that entry removed `zinoviev`, `derz_lemma`, `dtr` and `derz_main`.

### Converted from the lab, 48 files

The other 48 files come from lab commit 120103be91, converted from plain `import` to the
module system: a `module` header, `public import`, the module docstring after the imports,
`@[expose] public section` (`public meta section` for tactic files), and `#print`, `#eval` and
`#check` lines dropped. Of the converted files that are also in `entries/heathbrown1985`, 26
differ from the copies there: in comments or blank lines, and `Tao2012/Statements.lean` also
has `Theorem1_5`, `Theorem1_6` and `theorem1_4`, which the copy there does not have.
Statements and proofs are unchanged except as listed below.

* `LeanLab/PNTPort/BV/Hyperbolic.lean`: `set_option maxHeartbeats 1000000 in` before the
  hyperbolic bilinear large sieve, the fix of `entries/heathbrown1985` for v4.35.0-rc3.
* `KaiScaffolding/MinimalPartition.lean` is `LeanLab/MinimalPartition/Basic.lean`, module
  `LeanLab.MinimalPartition.Basic`, namespace `LeanLab.MinimalPartition`, as in
  `entries/heathbrown1985`; the import and the references in `Verifications/Statements.lean`
  follow the rename.

### Removed declarations

The compared theorem does not reach these cited literature results, stated without proof in
the lab, nor their users. They are removed:

* `LeanLab/Verifications/Statements.lean`: `oesilva_even`, `helfgott_platt_ternary`,
  `richstein`, `dtrs`, `sinisalo`, `saouter`, `gvltr_max`, `gvltr_ratio`.
* `LeanLab/Ternary/Statements.lean`: `helfgott_analytic`, and its users `helfgott`, `liuWang`,
  `chenWang`.
* `LeanLab/ExceptionalSet/Statements.lean`: `montgomeryVaughan`, `li`, `lu`, `pintz`, `zhao`.
* `LeanLab/DERZ1997/Statements.lean`: `zinoviev`, `derz_lemma`, `dtr`, `derz_main`, removed
  in `entries/helfgottmajor`.

21 declarations in all; no remaining declaration refers to them.

### Comments

Comments and docstrings that described the lab's proof status with words the Palomar scan
rejects are reworded, with the same meaning, in `ChenExplicit/Bridge.lean`,
`ChenExplicit/Statements.lean` ("admits" became "allows"), `ExceptionalSet/Statements.lean`,
fifteen files under `HeathBrown1985/`,
`MinimalPartition/Basic.lean`, `Tao2012/SmallRange.lean`, `Tao2012/Statements.lean`,
`Ternary/Statements.lean` and `Verifications/Statements.lean`. Code is not changed.
