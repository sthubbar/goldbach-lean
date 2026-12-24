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
  Michael Stoll.
* Changes: blueprint attributes and comments removed, import paths renamed under `LeanLab.PNTPort`,
  small fixes for Mathlib v4.35.0, conversion to the Lean module system for
  v4.35.0-rc3. `Tactic/LinearCombinationPrime.lean` now only re-exports Mathlib's
  `Mathlib.Tactic.LinearCombinationPrime`. In `Tactic/AdditiveCombination.lean` the last example
  of the docstring takes `qc` and `hqc` as hypotheses instead of global constants. Each file
  carries a notice of the port. The folder is the same as in `entries/helfgottmajor`.

## PrimeNumberTheoremAnd, Perron narrow ports

* Paths: `LeanLab/PNTPort/Perron/Sinc.lean`, from `PrimeNumberTheoremAnd/LaplaceInversion.lean`
  (the declarations from `intervalIntegral_sinc_tail_eq_ibp` through
  `tendsto_intervalIntegral_real_sinc_atTop`); `LeanLab/PNTPort/Perron/Cauchy.lean`, from
  `PrimeNumberTheoremAnd/Mathlib/Topology/MetricSpace/Cauchy.lean`; and one lemma of
  `LeanLab/PNTPort/Perron/Cutoff.lean`, `norm_sinc_tail_le_of_pos`, copied from
  `LaplaceInversion.lean` with its hypothesis `1 ≤ a` weakened to `0 < a`. The rest of
  `Cutoff.lean` is lab-written.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0. The file headers refer to a licence file in that folder; the licence is
  the repository's root LICENSE.
* Authors: the PrimeNumberTheoremAnd project contributors.
* Changes: only the declarations the lab needs, placed under namespace
  `LeanLab.PNTPort.Perron`, fixed for Mathlib v4.35.0, converted to the Lean module system for
  v4.35.0-rc3. These files are the same as in `entries/heathbrown1985` and
  `entries/estermann1938`.

## Adapted arguments

Several lab files under `LeanLab/PNTPort/DirichletZF/` and `LeanLab/PNTPort/PsiChi/` adapt
arguments of the StrongPNT files to Dirichlet L-functions and say so in their headers.
Among them `PsiChi/SmoothedDirichlet.lean` adapts `SmoothedChebyshevDirichlet` and its two
auxiliary lemmas from the ported `StrongPNT/MediumPNT.lean`, same commit, Apache-2.0, original
authors the PrimeNumberTheoremAnd project contributors.
