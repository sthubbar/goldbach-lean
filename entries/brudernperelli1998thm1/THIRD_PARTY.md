# Third party code in this entry

The rest of `LeanLab/` is lab code; see PORTING.md. The Apache License, Version 2.0, is in the
LICENSE file at the root of this repository, and the repository NOTICE lists these paths. In every
file named here the declarations that the proof of Theorem 1 does not use were removed.

## PrimeNumberTheoremAnd, StrongPNT

* Paths: `LeanLab/PNTPort/StrongPNT/`, the eight files `Auxiliary.lean`, `EulerMaclaurin.lean`,
  `MediumPNT.lean`, `Rectangle.lean`, `ResidueCalcOnRectangles.lean`, `StrongPNT.lean`,
  `ZetaBounds.lean` and `ZetaConj.lean`.
* Upstream: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0.
* Licence: Apache-2.0.
* Authors: the PrimeNumberTheoremAnd project contributors; `Auxiliary.lean` keeps its upstream
  line, Copyright (c) 2024 Michael Stoll.
* Changes: blueprint attributes and comments removed, import paths renamed under
  `LeanLab.PNTPort`, small fixes for Mathlib v4.35.0, conversion to the Lean module system for
  v4.35.0-rc3. Each file carries a notice of the port.

## ExponentialSums.vdC_second_derivative, Prove2Me

* Path: `LeanLab/BakerHarmanPintz1997/PortedVanDerCorput.lean`.
* Upstream: https://beta.prove2.me, theorem ExponentialSums.vdC_second_derivative, id
  1038fb61-45dc-46e6-9a1c-862d2aa8430c. The last part of the file, on interval and iterated
  differencing, is from openai/math, commit 1581d4c, Prove2Me ids
  f93b116c-d513-45a7-ae9f-60700d5ca9b2 and ef67576d-aead-472c-a25e-9f75a982bbc8.
* Licence: Apache-2.0.
* Authors: Copyright (c) 2026 Jason Hickey, written with Claude; the differencing part by Shuze
  Chen.
* Changes: namespace isolation and fixes for Lean v4.35.0. The file keeps its notices.

## zeta-23-lean

* Path: `LeanLab/Linnik/HilbertCosecant.lean`, which adapts the matrix proof skeleton of the files
  Quadratic, EigenIdentity, Eigen and Duality under `zeta23/Zeta23/MV`.
* Upstream: https://github.com/anthropics/zeta-23-lean, commit
  16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
* Licence: Apache-2.0. Copyright (c) 2026 Anthropic, PBC.
* Changes: adapted to the Hilbert inequality of Montgomery and Vaughan 1974. The file keeps its
  copyright and license notice.
