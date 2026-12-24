# Third party code in this entry

The rest of `LeanLab/` is lab code; see PORTING.md. The Apache License, Version 2.0, is in the
LICENSE file at the root of this repository, and the repository NOTICE lists these paths.

## PrimeNumberTheoremAnd, StrongPNT

* Paths: `LeanLab/PNTPort/StrongPNT/`, 16 files, all but the lab-written `Bridge.lean`.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: the PrimeNumberTheoremAnd project contributors. `Tactic/AdditiveCombination.lean`
  keeps its upstream line, Copyright (c) 2022 Abby J. Goldberg, authors Abby J. Goldberg, Mario
  Carneiro and Heather Macbeth. `Auxiliary.lean` keeps its upstream line, Copyright (c) 2024
  Michael Stoll, author Michael Stoll.
* Changes: blueprint attributes and comments removed, import paths renamed under `LeanLab.PNTPort`,
  small fixes for Mathlib v4.35.0, conversion to the Lean module system for
  v4.35.0-rc3. `Tactic/LinearCombinationPrime.lean` now only re-exports Mathlib's
  `Mathlib.Tactic.LinearCombinationPrime`. In `Tactic/AdditiveCombination.lean` the last example
  of the docstring takes `qc` and `hqc` as hypotheses instead of global constants. Each file
  carries a notice of the port.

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
