# Third party code in this entry

The rest of `LeanLab/` is lab code; see PORTING.md. The Apache License, Version 2.0, is in the
LICENSE file at the root of this repository, and the repository NOTICE lists these paths.

## PrimeNumberTheoremAnd, StrongPNT

* Paths: `LeanLab/PNTPort/StrongPNT/`, 16 files, all but the lab-written `Bridge.lean`.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: the PrimeNumberTheoremAnd project contributors. `Auxiliary.lean` keeps its upstream
  line, Copyright (c) 2024 Michael Stoll. `Tactic/AdditiveCombination.lean`
  keeps its upstream line, Copyright (c) 2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario
  Carneiro and Heather Macbeth.
* Changes: blueprint attributes and comments removed, import paths renamed under `LeanLab.PNTPort`,
  small fixes for Mathlib v4.35.0, conversion to the Lean module system for
  v4.35.0-rc3. `Tactic/LinearCombinationPrime.lean` now only re-exports Mathlib's
  `Mathlib.Tactic.LinearCombinationPrime`. In `Tactic/AdditiveCombination.lean` the last example
  of the docstring takes `qc` and `hqc` as hypotheses instead of global constants. Each file
  carries a notice of the port.

## PrimeNumberTheoremAnd, adapted file

* Path: `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean`, adapted from
  `LeanLab/PNTPort/StrongPNT/MediumPNT.lean`.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: the PrimeNumberTheoremAnd project contributors.
* Changes: listed in the file header.

## PrimeNumberTheoremAnd, Selberg sieve by Arend Mellendijk

* Paths: `LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean`, `SelbergBounds.lean`
  and `BrunTitchmarsh.lean`. `PNTSieve/BrunTitchmarshAP.lean` is lab-written and adapts one
  lemma of `SelbergBounds.lean`, as its docstring says.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: Arend Mellendijk, Copyright (c) 2023 and 2024.
* Changes: ported to Lean and Mathlib v4.35.0, namespaces under `LeanLab.PNTSieve`, conversion
  to the Lean module system for v4.35.0-rc3. Each file keeps its copyright line and carries a
  notice of the port.

## Prove2Me, van der Corput's second derivative test

* Path: `LeanLab/BakerHarmanPintz1997/PortedVanDerCorput.lean`.
* Upstream: the Prove2Me submission `ExponentialSums.vdC_second_derivative`, id
  1038fb61-45dc-46e6-9a1c-862d2aa8430c, accepted 2026-09-21, https://beta.prove2.me .
* Licence: Apache-2.0, per the Prove2Me terms.
* Authors: Jason Hickey, with Claude. Copyright 2026 Jason Hickey. The part on interval and
  iterated differencing is by Shuze Chen, from openai/math, commit 1581d4c, Apache-2.0, Prove2Me
  ids f93b116c-d513-45a7-ae9f-60700d5ca9b2 and ef67576d-aead-472c-a25e-9f75a982bbc8.
* Changes: namespace isolation, fixes for Lean and Mathlib v4.35.0 (the source environment was
  Lean v4.33.1), conversion to the Lean module system for v4.35.0-rc3, and removal of its
  `#print` lines. The file keeps its copyright and licence lines and carries a notice of the port.
  The same file is in `entries/song2020` and `entries/bhowmikgrimmelt2026`.
