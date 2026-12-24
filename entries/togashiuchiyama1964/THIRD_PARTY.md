# Third party code in this entry

The rest of `LeanLab/` is lab code, apart from two declarations ported from Mathlib; see
PORTING.md. The Apache License, Version 2.0, is in the
LICENSE file at the root of this repository, and the repository NOTICE lists these paths.

## PrimeNumberTheoremAnd, Selberg sieve by Arend Mellendijk

* Paths: `LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean` and
  `SelbergBounds.lean`.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: Arend Mellendijk, Copyright (c) 2023.
* Changes: ported to Lean and Mathlib v4.35.0, namespaces under `LeanLab.PNTSieve`, conversion
  to the Lean module system for v4.35.0-rc3. The four files are byte for byte the copies in
  `entries/helfgottmajor/LeanLab/PNTSieve/`. Each file keeps its copyright line and carries a
  notice of the port.
