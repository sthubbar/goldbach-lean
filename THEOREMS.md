# Theorems in goldbach-lean

**The binary Goldbach conjecture is open. Nothing in this repository proves it.** Results marked Conditional rest on hypotheses that are not proved here.

This index covers 56 entries and 200 compared theorems, read at commit `359208f9f35697b6569cebd725b2141319261c36`. It is built by `scripts/make_index.py`. The plain statements are short summaries; the `Challenge*.lean` file of each entry is the exact statement.

## How to use an entry

Each entry is its own Lake project. Require one by its package name and `subDir`, then import its solution module. The `Challenge*` modules contain `sorry` and are not for import. Several entries share module names under `LeanLab`, with differing contents, so do not require two entries in one project. Tested examples are in [examples](examples/README.md).

## How to cite

```text
S. Hubbard, goldbach-lean, entries/NAME, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar ID, https://github.com/sthubbar/goldbach-lean, 2026.
```

Please also cite the paper formalized, and keep `LICENSE` and `NOTICE` with any code you reuse. For `entries/fltregular` cite the flt-regular authors instead. A Palomar record pins its own commit, which can be older than the one above. Machine readable form: [CITATION.cff](CITATION.cff).

## Who wrote the code

From the [README](README.md):

> The proof in `entries/fltregular` is not the project's own: it is an unchanged copy of the flt-regular formalization by Best, Birkbeck, Brasca, Rodriguez Boidi, Van de Velde, Yang and contributors, see NOTICE, and AI wrote only its wrapper. In the other entries, the new Lean code was written by AI agents under Steve Hubbard's direction: mainly Claude by Anthropic, with Codex by OpenAI, Gemini by Google and other lab prover agents on some entries; each entry's formalization.yaml, and PORTING.md where present, say which. Claude also did the port of the files under `entries/heathbrown1985/LeanLab/PNTPort/StrongPNT/`, whose code was written by the PrimeNumberTheoremAnd contributors, see NOTICE and `entries/heathbrown1985/PORTING.md`, and adapted the code from anthropics/zeta-23-lean in `entries/gallagher1975/LeanLab/Linnik/HilbertCosecant.lean`, also used in `entries/brudernperelli1998thm1`, see NOTICE. It is checked by the Lean kernel and by Lean's Comparator. No human expert has reviewed the mathematics.

## Entries

| Entry | Palomar id | Compared theorems |
|---|---|---|
| [akeno2026](#akeno2026) | PALOMAR-2026-12-18-000038 | 1 |
| [alsetrishao2024](#alsetrishao2024) | PALOMAR-2026-10-27-000008 | 4 |
| [bhms2019](#bhms2019) | PALOMAR-2026-12-23-000132 | 1 |
| [bhowmikgrimmelt2026](#bhowmikgrimmelt2026) | PALOMAR-2026-11-23-000011 | 1 |
| [bombierivinogradov1965](#bombierivinogradov1965) | PALOMAR-2026-10-22-000026 | 5 |
| [bordignonstarichkova2024grh](#bordignonstarichkova2024grh) | PALOMAR-2026-10-28-000016 | 4 |
| [brudernperelli1998thm1](#brudernperelli1998thm1) | PALOMAR-2026-12-21-000055 | 1 |
| [brudernperelli1998thm2](#brudernperelli1998thm2) | PALOMAR-2026-11-19-000032 | 1 |
| [brun1919](#brun1919) | PALOMAR-2026-10-22-000003 | 6 |
| [chebyshev1852](#chebyshev1852) | PALOMAR-2026-11-01-000029 | 2 |
| [derz1997](#derz1997) | not registered | 2 |
| [dtrs1998](#dtrs1998) | not registered | 2 |
| [dudek2014](#dudek2014) | PALOMAR-2026-11-01-000028 | 3 |
| [dudek2017](#dudek2017) | PALOMAR-2026-10-29-000035 | 5 |
| [estermann1938](#estermann1938) | PALOMAR-2026-11-16-000013 | 1 |
| [fltregular](#fltregular) | PALOMAR-2026-12-24-000040 | 1 |
| [gallagher1975](#gallagher1975) | PALOMAR-2026-11-15-000003 | 2 |
| [goldbach219](#goldbach219) | PALOMAR-2026-12-14-000058 | 1 |
| [goldbachintervalsrh445](#goldbachintervalsrh445) | PALOMAR-2026-10-28-000002 | 1 |
| [goldbachshort1075](#goldbachshort1075) | PALOMAR-2026-11-03-000025 | 6 |
| [goldbachshortc](#goldbachshortc) | PALOMAR-2026-12-14-000064 | 2 |
| [goldston1990](#goldston1990) | PALOMAR-2026-12-23-000062 | 3 |
| [goldstonsuriajaya2021](#goldstonsuriajaya2021) | PALOMAR-2026-10-22-000032 | 10 |
| [goldstonyang2016](#goldstonyang2016) | PALOMAR-2026-10-22-000023 | 2 |
| [granville2007](#granville2007) | PALOMAR-2026-10-21-000011 | 3 |
| [granvillevandelunteriele1989](#granvillevandelunteriele1989) | not registered | 1 |
| [halupczok2012](#halupczok2012) | PALOMAR-2026-10-28-000026 | 6 |
| [hardylittlewood1923](#hardylittlewood1923) | PALOMAR-2026-10-22-000022 | 18 |
| [heathbrown1985](#heathbrown1985) | PALOMAR-2026-10-21-000005 | 7 |
| [helfgott62](#helfgott62) | PALOMAR-2026-11-03-000029 | 4 |
| [helfgottmajor](#helfgottmajor) | PALOMAR-2026-12-15-000064 | 1 |
| [helfgottplatt2013](#helfgottplatt2013) | PALOMAR-2026-11-16-000012 | 2 |
| [kadirilumley2014](#kadirilumley2014) | PALOMAR-2026-11-23-000007 | 6 |
| [kaniecki1995](#kaniecki1995) | PALOMAR-2026-11-16-000008 | 4 |
| [kumchevliu2007](#kumchevliu2007) | not registered | 3 |
| [kumchevliu2007thm1](#kumchevliu2007thm1) | PALOMAR-2026-11-19-000015 | 3 |
| [languascopintzzaccagnini2007](#languascopintzzaccagnini2007) | PALOMAR-2026-11-23-000024 | 3 |
| [languascozaccagnini2012](#languascozaccagnini2012) | PALOMAR-2026-10-22-000025 | 4 |
| [languascozaccagnini2016](#languascozaccagnini2016) | PALOMAR-2026-12-23-000063 | 4 |
| [linnik1951](#linnik1951) | PALOMAR-2026-11-23-000006 | 3 |
| [mann1942](#mann1942) | PALOMAR-2026-10-22-000024 | 2 |
| [martin2018](#martin2018) | not registered | 3 |
| [oliveiraesilvaherzogpardi2014](#oliveiraesilvaherzogpardi2014) | not registered | 2 |
| [pintz2018](#pintz2018) | PALOMAR-2026-11-16-000024 | 3 |
| [pomerance2011](#pomerance2011) | PALOMAR-2026-12-16-000010 | 1 |
| [ramare1995](#ramare1995) | PALOMAR-2026-12-22-000162 | 3 |
| [renyi1948](#renyi1948) | PALOMAR-2026-10-22-000028 | 6 |
| [romanov1934](#romanov1934) | PALOMAR-2026-10-22-000002 | 5 |
| [saouter1998](#saouter1998) | PALOMAR-2026-11-02-000012 | 19 |
| [schnirelmann1933](#schnirelmann1933) | PALOMAR-2026-10-22-000005 | 3 |
| [sinisalo1993](#sinisalo1993) | not registered | 1 |
| [song2020](#song2020) | PALOMAR-2026-11-23-000004 | 3 |
| [tchudakov1938](#tchudakov1938) | not registered | 1 |
| [togashiuchiyama1964](#togashiuchiyama1964) | PALOMAR-2026-12-18-000104 | 2 |
| [tolev2009](#tolev2009) | PALOMAR-2026-11-16-000007 | 2 |
| [wu2008](#wu2008) | PALOMAR-2026-10-21-000002 | 5 |

## akeno2026

**Akeno's mean square bound for prime exponential sums over all fractions b/d (Theorem 2.1)**

- Palomar: PALOMAR-2026-12-18-000038
- Package: `akeno2026`, `subDir = "entries/akeno2026"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionAkeno2026`

Compared theorems:

- `LeanLab.Akeno2026.Decomp86.akeno_thm2_1_printed`, in `SolutionAkeno2026`
  - Akeno's Theorem 2.1 eq. 2: a mean square bound for smoothed prime exponential sums over `b/d`, `d ~ D`.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/akeno2026, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-18-000038, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Mizuki Akeno, "On the level of distribution of Goldbach primes and its applications", arXiv:2606.29559

## alsetrishao2024

**A density version of the binary Goldbach problem, after Alsetri and Shao**

- Palomar: PALOMAR-2026-10-27-000008
- Package: `GoldbachLeanAlsetriShao2024`, `subDir = "entries/alsetrishao2024"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionAlsetriShao2024`

Compared theorems:

- `LeanLab.DensityGoldbach.U1502.alsetriShao_1_2`, in `LeanLab.DensityGoldbach.U1502Final`
  - If the relative lower density of a set `A` of primes is at least `η > 1/2` in every reduced class, almost all even numbers are a sum of two elements of `A`. The density condition is part of the statement.
  - Hypotheses: none beyond ranges
- `LeanLab.DensityGoldbach.AlsetriShaoThm11.theorem1_1`, in `LeanLab.DensityGoldbach.AlsetriShaoThm11`
  - For every `ε > 0` there is a set of primes of relative density above `1-ε` that misses a positive proportion of even numbers as sums.
  - Hypotheses: none beyond ranges
- `LeanLab.DensityGoldbach.AlsetriShaoSharp.remark1_3`, in `LeanLab.DensityGoldbach.AlsetriShaoSharp`
  - The threshold `1/2` is sharp: sets with every class density above any `c < 1/2` can miss many even numbers.
  - Hypotheses: none beyond ranges
- `LeanLab.DensityGoldbach.U1506.hyp_satisfiable`, in `LeanLab.DensityGoldbach.U1506Vacuity`
  - The set of all primes satisfies the density condition, so the theorem is not vacuous.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/alsetrishao2024, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-27-000008, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Ali Alsetri, Xuancheng Shao, "Density versions of the binary Goldbach problem", arXiv:2405.18576

## bhms2019

**Zeros of the Riemann zeta function from the average number of Goldbach representations, after Bhowmik, Halupczok, Matsumoto and Suzuki**

- Palomar: PALOMAR-2026-12-23-000132
- Package: `GoldbachLeanBhms2019`, `subDir = "entries/bhms2019"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBhms2019`

Compared theorems:

- `LeanLab.GoldbachAverage.Converse.zeros_in_strip_of_avgTheta`, in `LeanLab.GoldbachAverage.ConverseTheta`
  - Conditional: if the Goldbach average has error `O(N^(1+θ+ε))`, every zero of zeta with positive real part lies in `1-θ ≤ Re ρ ≤ θ`, for `1/2 ≤ θ < 1`.
  - Hypotheses: `AvgTheta θ`, the average estimate

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/bhms2019, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-23-000132, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- G. Bhowmik, K. Halupczok, K. Matsumoto, Y. Suzuki, "Goldbach representations in arithmetic progressions and zeros of Dirichlet L-functions", arXiv:1704.06103

## bhowmikgrimmelt2026

**The exceptional set of the Goldbach problem**

- Palomar: PALOMAR-2026-11-23-000011
- Package: `GoldbachLeanBhowmikGrimmelt2026`, `subDir = "entries/bhowmikgrimmelt2026"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBhowmikGrimmelt2026`

Compared theorems:

- `LeanLab.BhowmikGrimmelt2026.theorem31_ported1122`, in `LeanLab.BhowmikGrimmelt2026.Theorem31Ported1122`
  - Theorem 3.1: if every Dirichlet L-function zero in the critical strip has real part at most `Θ < 3/4`, then `E(X) ≪ X^(2Θ-1/2+ε)`. The zero hypothesis is part of the statement and is unproved for every `Θ < 1`, so the bound is conditional.
  - Hypotheses: `ZeroBound Θ`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `PortedVanDerCorput.lean` is ported from a Prove2Me submission, Copyright 2026 Jason Hickey, Apache-2.0; its differencing part is by Shuze Chen, from openai/math.
- `ReZeroCount.lean` and two sections of `Routes/Decomp1551b.lean` port code from [anthropics/formal-math](https://github.com/anthropics/formal-math), Copyright 2026 Anthropic, PBC, Apache-2.0.
- One lemma in `LeanLab/Routes/Decomp1551a.lean` adapts Mathlib code, Copyright 2026 Terence Tao, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/bhowmikgrimmelt2026, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-23-000011, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Gautami Bhowmik, Lasse Grimmelt, "The exceptional set of the Goldbach problem", arXiv:2607.27282
- H. Davenport, "Multiplicative Number Theory, second edition", isbn:0-387-90533-2

## bombierivinogradov1965

**The Bombieri-Vinogradov theorem, Bombieri 1965 and A. I. Vinogradov 1965, classical form with the maximum over y <= x**

- Palomar: PALOMAR-2026-10-22-000026
- Package: `GoldbachLeanBombieriVinogradov1965`, `subDir = "entries/bombierivinogradov1965"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBombieriVinogradov1965`

Compared theorems:

- `LeanLab.PNTPort.BVMax.bombieriVinogradovMax`, in `LeanLab.PNTPort.BVMax.Uncond`
  - Bombieri-Vinogradov for `ψ` with the maximum over `y ≤ x` and over reduced residues, moduli up to `sqrt x / (log x)^B`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.bombieriVinogradovMax_at_x`, in `LeanLab.PNTPort.BVMax.Uncond`
  - The special case of residue 1 at `y = x`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.bvTheta`, in `LeanLab.PNTPort.BVMax.PrimesUncond`
  - Bombieri-Vinogradov for `θ`, with the same maxima.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.bvPi`, in `LeanLab.PNTPort.BVMax.PrimesUncond`
  - Bombieri-Vinogradov for the prime count `π`, against a logarithmic sum divided by `φ(q)`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.bvPiPi`, in `LeanLab.PNTPort.BVMax.PiPi`
  - Bombieri-Vinogradov for `π`, against `π(y) / φ(q)`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/bombierivinogradov1965, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000026, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- E. Bombieri, "On the large sieve", doi:10.1112/S0025579300005313
- A. I. Vinogradov, "The density hypothesis for Dirichlet L-series", Izv. Akad. Nauk SSSR Ser. Mat. 29, 1965, 903-934

## bordignonstarichkova2024grh

**An explicit version of Chen's theorem assuming the Generalized Riemann Hypothesis**

**Note.** The registered theorem takes the sieve input at one fixed sifting level. The paper's proof uses it at every level; whether this affects the threshold is open. See entries/bordignonstarichkova2024grh/NOTE-sieve-input.md.

- Palomar: PALOMAR-2026-10-28-000016
- Package: `GoldbachLeanBordignonStarichkova2024GRH`, `subDir = "entries/bordignonstarichkova2024grh"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBordignonStarichkova2024GRH`

Compared theorems:

- `LeanLab.BS2022GRH.Cert1575.chenThreshold13375_of_deep_closed`, in `LeanLab.BS2022GRH.Cert1575Closed`
  - Conditional: under GRH and the cited sieve theorems, every even `N ≥ exp(exp 13.375)` is a prime plus a squarefree number with at most two prime factors.
  - Hypotheses: `Thm5J`, `Thm6J`, `Thm7J`, the paper's Theorems 5 to 7; `LinearSieveT4 (1/8349) 112 114`, its Theorem 4; GRH, inside the conclusion `ChenThreshold13375`
- `LeanLab.BS2022GRH.Cert1575.eps1500`, in `LeanLab.BS2022GRH.Cert1575Closed`
  - The numerical bound `epsJ 1500 < 1/8349`.
  - Hypotheses: none beyond ranges
- `LeanLab.BS2022GRH.Cert1567.bracket13375_holds`, in `LeanLab.BS2022GRH.Cert1567`
  - The numerical bracket inequality needed at the threshold `exp(exp 13.375)`.
  - Hypotheses: none beyond ranges
- `LeanLab.BS2022GRH.ChenThresholdGRH.lemma9J_holds`, in `LeanLab.BS2022GRH.ChenThresholdGRH`
  - The Lemma 9 lower bound for the number of `p < n` with `n - p` having at most two prime factors, by sieve counts.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/bordignonstarichkova2024grh, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-28-000016, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- M. Bordignon, V. Starichkova, "An explicit version of Chen's theorem assuming the Generalized Riemann Hypothesis", doi:10.1007/s11139-024-00866-x
- Steve Hubbard, "A lower explicit threshold for Chen's theorem under GRH", aiXiv.online 2610.02760

## brudernperelli1998thm1

**Goldbach numbers in sparse sequences: Theorem 1 on the exceptional set**

- Palomar: PALOMAR-2026-12-21-000055
- Package: `GoldbachLeanBrudernPerelli1998Thm1`, `subDir = "entries/brudernperelli1998thm1"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBrudernPerelli1998Thm1`

Compared theorems:

- `LeanLab.ExceptionalSet.UpJ200.Decomp559b.theorem1_wire1217`, in `LeanLab.ExceptionalSet.Theorem1Wire1217`
  - For `1 < γ < 3/2` almost all `exp((log n)^γ)` are within 1 of a sum of two odd primes, with a saving `exp(-c (log N)^(3-2γ))`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/Linnik/HilbertCosecant.lean` adapts code from [anthropics/zeta-23-lean](https://github.com/anthropics/zeta-23-lean), Copyright 2026 Anthropic, PBC, Apache-2.0.
- `PortedVanDerCorput.lean` is ported from a Prove2Me submission, Copyright 2026 Jason Hickey, Apache-2.0; its differencing part is by Shuze Chen, from openai/math.

Cite:

```text
S. Hubbard, goldbach-lean, entries/brudernperelli1998thm1, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-21-000055, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- J. Brüdern, A. Perelli, "Goldbach numbers in sparse sequences", doi:10.5802/aif.1621

## brudernperelli1998thm2

**Goldbach numbers in sparse sequences: Theorem 2 on exponential sums**

- Palomar: PALOMAR-2026-11-19-000032
- Package: `GoldbachLeanBrudernPerelli1998Thm2`, `subDir = "entries/brudernperelli1998thm2"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBrudernPerelli1998Thm2`

Compared theorems:

- `LeanLab.ExceptionalSet.U1539.KaracubaSplit.theorem2_proved`, in `LeanLab.ExceptionalSet.Lemma9Proved1129`
  - An exponential sum bound for the sequence `exp((log n)^γ)`, `1 < γ < 3/2`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `PortedVanDerCorput.lean` is ported from a Prove2Me submission, Copyright 2026 Jason Hickey, Apache-2.0; its differencing part is by Shuze Chen, from openai/math.

Cite:

```text
S. Hubbard, goldbach-lean, entries/brudernperelli1998thm2, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-19-000032, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- J. Brüdern, A. Perelli, "Goldbach numbers in sparse sequences", doi:10.5802/aif.1621

## brun1919

**Brun's theorem: the sum of the reciprocals of the twin primes converges, after Brun 1919, with the twin prime upper bound and every even gap**

- Palomar: PALOMAR-2026-10-22-000003
- Package: `GoldbachLeanBrun1919`, `subDir = "entries/brun1919"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionBrun1919`

Compared theorems:

- `LeanLab.Brun1919.brun`, in `LeanLab.Brun1919.Final`
  - Brun: the sum of reciprocals of the twin primes converges.
  - Hypotheses: none beyond ranges
- `LeanLab.Brun1919.twinUpper`, in `LeanLab.Brun1919.Final`
  - The number of twin primes below `N` is at most `C N / log^2 N`.
  - Hypotheses: none beyond ranges
- `LeanLab.Brun1919.LeanEvalBridge.brun_constant_converges`, in `LeanLab.Brun1919.LeanEvalBridge`
  - The same convergence in a second formulation of the series.
  - Hypotheses: none beyond ranges
- `LeanLab.BrunGap.brun_gap`, in `LeanLab.BrunGap.Final`
  - For every even `h ≠ 0`, the sum of `1/p` over primes `p` with `p+h` prime converges.
  - Hypotheses: none beyond ranges
- `LeanLab.BrunGap.gapUpper_uniform`, in `LeanLab.BrunGap.Uniform`
  - Uniform in `h`: the count of prime pairs with gap `h` below `N` is at most `C₀ · singProd h · N / log^2 N` with an explicit `C₀`.
  - Hypotheses: none beyond ranges
- `LeanLab.BrunGap.sum_gapCount_le`, in `LeanLab.BrunGap.Uniform`
  - The prime pair counts summed over even gaps up to `H` are at most `9 C₀ H N / log^2 N`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/brun1919, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000003, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- V. Brun, "La série 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/29 + 1/31 + 1/41 + 1/43 + 1/59 + 1/61 + ... où les dénominateurs sont nombres premiers jumeaux est convergente ou finie", Bulletin des Sciences Mathématiques 43, 1919, pages 100-104 and 124-128

## chebyshev1852

**Chebyshev's explicit bounds for the function ψ**

- Palomar: PALOMAR-2026-11-01-000029
- Package: `GoldbachLeanChebyshev1852`, `subDir = "entries/chebyshev1852"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionChebyshev1852`

Compared theorems:

- `GoldbachLean.Chebyshev1852.Explicit.psi_ge_chebyshev30`, in `GoldbachLean.Chebyshev1852.Psi30`
  - `ψ(n) ≥ A n - 5 log n + 2 log 30 - 1` for `n ≥ 30`, with Chebyshev's constant `A`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Chebyshev1852.Explicit.psi_le_chebyshev30`, in `GoldbachLean.Chebyshev1852.Psi30Upper`
  - `ψ(n) ≤ (6/5) A n + 2 log^2 n + 160` for every `n`.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/chebyshev1852, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-01-000029, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- P. L. Chebyshev, "Mémoire sur les nombres premiers", http://www.numdam.org/item/JMPA_1852_1_17__366_0/

## derz1997

**A complete Vinogradov 3-primes theorem under the Riemann hypothesis**

- Palomar: not registered
- Package: `derz1997`, `subDir = "entries/derz1997"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionDERZ1997`

Compared theorems:

- `LeanLab.DERZ1997.derz_main_of_cor1`, in `LeanLab.DERZ1997.Lemma`
  - Conditional: under GRH every odd `n ≥ 7` is a sum of three primes.
  - Hypotheses: `GRH`, in the conclusion; `hZ`, Zinoviev above `10^20` under GRH; `hS`, Schoenfeld's `θ` bound under GRH; even Goldbach up to `10^13`
- `LeanLab.DERZ1997.derz_lemma_of_schoenfeld61`, in `LeanLab.DERZ1997.Lemma`
  - Conditional: for `6 ≤ n ≤ 10^20` there is a prime `p` with `4 ≤ n - p ≤ 1615·10^9`.
  - Hypotheses: `Schoenfeld61`

Cite:

```text
S. Hubbard, goldbach-lean, entries/derz1997, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- "A complete Vinogradov 3-primes theorem under the Riemann hypothesis", Electron. Res. Announc. Amer. Math. Soc. 3 (1997) 99-104

## dtrs1998

**New experimental results concerning the Goldbach conjecture**

- Palomar: not registered
- Package: `dtrs1998`, `subDir = "entries/dtrs1998"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionDtRS1998`

Compared theorems:

- `LeanLab.DtRS1998.DQ3.first_family`, in `LeanLab.DtRS1998.DQ3Assembly`
  - Every even number in `[10^(5i), 10^(5i)+10^8]`, `i = 3..20`, is a sum of two primes.
  - Hypotheses: none beyond ranges
- `LeanLab.DtRS1998.DQ3.theorem2_of_table2_hyp`, in `LeanLab.DtRS1998.DQ3Assembly`
  - Conditional: both families of Theorem 2, including `[10^(10i), 10^(10i)+10^9]`, `i = 20..30`.
  - Hypotheses: `DtRSTable2Hyp`, the Table 2 prime lists cover the intervals

Cite:

```text
S. Hubbard, goldbach-lean, entries/dtrs1998, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Jean-Marc Deshouillers, Herman J. J. te Riele, Yannick Saouter, "New experimental results concerning the Goldbach conjecture", doi:10.1007/BFb0054863

## dudek2014

**On the Riemann hypothesis and the difference between primes**

- Palomar: PALOMAR-2026-11-01-000028
- Package: `GoldbachLeanDudek2014`, `subDir = "entries/dudek2014"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionDudek2014`

Compared theorems:

- `LeanLab.PNTPort.ExplicitPsi1.Trivial.theorem2_of_RH_hsw`, in `LeanLab.Dudek2014.SigmaHSWDownstream`
  - Conditional: for `x ≥ 2` there is a prime in `(x - (4/π) sqrt x log x, x]`.
  - Hypotheses: `RiemannHypothesis`; `HSWN70 gZ`, zero count bounds
- `LeanLab.Dudek2014.Theorem1H.theorem1_of_RH_hsw`, in `LeanLab.Dudek2014.Theorem1HSW`
  - Conditional: for some `c > 0` the interval `(x, x + c sqrt x log x]` holds more than `sqrt x` primes.
  - Hypotheses: `RiemannHypothesis`; `HSWN70 gZ`
- `LeanLab.Dudek2014.AbstractC3.theorem3_of_RH_hsw`, in `LeanLab.Dudek2014.AbstractC3HSW`
  - Conditional: for every `ε > 0` and large `x` there is a prime in `(x - (1+ε) sqrt x log x, x]`.
  - Hypotheses: `RiemannHypothesis`; `HSWN70 gZ`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/dudek2014, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-01-000028, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Adrian W. Dudek, "On the Riemann hypothesis and the difference between primes", arXiv:1402.6417

## dudek2017

**On the sum of a prime and a square-free number**

- Palomar: PALOMAR-2026-10-29-000035
- Package: `GoldbachLeanDudek2017`, `subDir = "entries/dudek2017"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionDudek2017`

Compared theorems:

- `LeanLab.AlmostPrimes.DudekUncond2017.dudek_2017`, in `LeanLab.AlmostPrimes.DudekUncond2017`
  - Dudek's Theorem 1: every integer `N ≥ 3` is a prime plus a squarefree number.
  - Hypotheses: none beyond ranges
- `LeanLab.AlmostPrimes.TwistedCheb12.ap12LowerFrom_013_1e9`, in `LeanLab.AlmostPrimes.TwistedCheb12`
  - More than `0.13 x / log x` primes up to `x` in each reduced class mod 12, for `x ≥ 10^9`.
  - Hypotheses: none beyond ranges
- `LeanLab.AlmostPrimes.U1504DudekAll.dudek_all_ap12`, in `LeanLab.AlmostPrimes.U1504DudekAll`
  - Conditional: every `N > 2` is a prime plus a squarefree number.
  - Hypotheses: `AP12Lower 0.21`
- `LeanLab.AlmostPrimes.U1497DudekAll.dudek_even_split`, in `LeanLab.AlmostPrimes.U1497DudekAll`
  - Every even `N ≥ 4` is a prime plus a squarefree number.
  - Hypotheses: none beyond ranges
- `LeanLab.AlmostPrimes.U1504DudekOdd12.ap12Lower_of_bmor`, in `LeanLab.AlmostPrimes.U1504DudekOdd12`
  - Conditional: the cited prime counts in progressions give more than `0.21 x / log x` primes in each reduced class mod 12 for `x ≥ 10^9`.
  - Hypotheses: `BMORCor16`, Corollary 1.6 of Bennett, Martin, O'Bryant and Rechnitzer as restated in the Challenge file

Cite:

```text
S. Hubbard, goldbach-lean, entries/dudek2017, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-29-000035, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Adrian W. Dudek, "On the sum of a prime and a square-free number", doi:10.1007/s11139-015-9736-2

## estermann1938

**On Goldbach's problem: proof that almost all even positive integers are sums of two primes**

- Palomar: PALOMAR-2026-11-16-000013
- Package: `GoldbachLeanEstermann1938`, `subDir = "entries/estermann1938"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionEstermann1938`

Compared theorems:

- `LeanLab.Estermann1938.main`, in `LeanLab.Estermann1938.Main`
  - The number of even `m < n` that are not sums of two primes is `O(n log^(-a) n)` for every `a > 0`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/estermann1938, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-16-000013, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- T. Estermann, "On Goldbach's problem: proof that almost all even positive integers are sums of two primes", doi:10.1112/plms/s2-44.4.307
- D. R. Heath-Brown, "The ternary Goldbach problem", doi:10.4171/RMI/2

## fltregular

**Fermat's Last Theorem for regular primes**

- Palomar: PALOMAR-2026-12-24-000040
- Package: `fltregular`, `subDir = "entries/fltregular"`
- Lean: v4.38.0-rc2, with the upstream Mathlib revision
- Import: `public import SolutionFltRegular`

Compared theorems:

- `flt_regular`, in `FltRegular.FltRegular`
  - Fermat's Last Theorem for odd regular prime exponents.
  - Hypotheses: none beyond ranges

**Others' work, unchanged.** `FltRegular.lean` and `FltRegular/` are copied from [flt-regular](https://github.com/leanprover-community/flt-regular), commit `9f051cbeef5201c29c04e33b6061585c5521d2aa`, Apache-2.0, by Alex J. Best, Christopher Birkbeck, Riccardo Brasca, Eric Rodriguez Boidi, Ruben Van de Velde, Andrew Yang and the other contributors. Cite their work, not ours:

```text
Alex J. Best, Christopher Birkbeck, Riccardo Brasca, Eric Rodriguez Boidi, Ruben Van de Velde, Andrew Yang, "A complete formalization of Fermat's Last Theorem for regular primes in Lean", Annals of Formalized Mathematics 1, 2025, 103-132, doi:10.46298/afm.14586
https://github.com/leanprover-community/flt-regular
```

## gallagher1975

**Primes and powers of 2: Gallagher's mean square theorem and the asymptotic count of two primes and k powers of 2**

- Palomar: PALOMAR-2026-11-15-000003
- Package: `GoldbachLeanGallagher1975`, `subDir = "entries/gallagher1975"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGallagher1975`

Compared theorems:

- `LeanLab.Linnik.Decomp1532c.theorem1_of_leaves`, in `LeanLab.Linnik.Decomp1532c`
  - Gallagher's Theorem 1 for base 2: a mean square estimate for representations of odd `n` as a prime plus `k` powers of 2.
  - Hypotheses: none beyond ranges
- `LeanLab.Linnik.Decomp1532c.theorem2_of_leaves`, in `LeanLab.Linnik.Decomp1532c`
  - Theorem 2: for large even `N` the count of two primes plus `k` powers of 2 is its main term up to a factor `1 + O(log^2 k / k)`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/Linnik/HilbertCosecant.lean` adapts code from [anthropics/zeta-23-lean](https://github.com/anthropics/zeta-23-lean), Copyright 2026 Anthropic, PBC, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/gallagher1975, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-15-000003, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- P. X. Gallagher, "Primes and powers of 2", doi:10.1007/BF01390190
- H. L. Montgomery, R. C. Vaughan, "The exceptional set in Goldbach's problem", Acta Arithmetica 27, 1975, pages 353-370
- H. L. Montgomery, R. C. Vaughan, "Hilbert's inequality", Journal of the London Mathematical Society 8, 1974, pages 73-82

## goldbach219

**Goldbach numbers in intervals of length 2.19 log² x under the Riemann hypothesis**

- Palomar: PALOMAR-2026-12-14-000058
- Package: `GoldbachLeanGoldbach219`, `subDir = "entries/goldbach219"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldbach219`

Compared theorems:

- `LeanLab.Routes.U1556B.goldbach_219_all`, in `LeanLab.Routes.U1556SweepB`
  - Conditional: for `x ≥ 4` a sum of two odd primes lies in `(x, x + 2.19 log^2 x]`.
  - Hypotheses: `ZetaZeroFamily`, which includes RH, the explicit formula, a Hadamard bound, the BPTN zero count and the first ordinate; `hT`, `|θ u - u| ≤ u/10^6` for `u ≥ 10^16`; even Goldbach up to `4·10^18`

Ported code, credited as in NOTICE:

- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldbach219, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-14-000058, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Chirre, M. V. Hagen, "On Goldbach numbers in short intervals", arXiv:2512.23534

## goldbachintervalsrh445

**Goldbach numbers in intervals of length 4.45 log² x under the Riemann hypothesis**

- Palomar: PALOMAR-2026-10-28-000002
- Package: `GoldbachLeanGoldbachIntervalsRH445`, `subDir = "entries/goldbachintervalsrh445"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldbachIntervalsRH445`

Compared theorems:

- `LeanLab.Routes.U1508.goldbach_445_hsw_gZ`, in `LeanLab.Routes.U1508Compose445`
  - Conditional: for `x ≥ 3` a sum of two odd primes lies in `(x, x + 4.45 log^2 x)`.
  - Hypotheses: `RiemannHypothesis`; `ExplicitA`, the explicit formula; `HadamardK`; `Ordinates14`; `BPTN` zero count; `HSWN70` and `HSWHead14` zero counts; even Goldbach up to `4·10^18`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldbachintervalsrh445, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-28-000002, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Steve Hubbard, "Goldbach numbers in intervals of length 4.45 log^2 x under the Riemann Hypothesis", aiXiv.online 2610.02672
- A. Chirre, M. V. Hagen, "On Goldbach numbers in short intervals", arXiv:2512.23534

## goldbachshort1075

**Goldbach numbers in short intervals of length x^(26/1075+ε)**

- Palomar: PALOMAR-2026-11-03-000025
- Package: `GoldbachLeanGoldbachShort1075`, `subDir = "entries/goldbachshort1075"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldbachShort1075`

Compared theorems:

- `LeanLab.GoldbachShort78.goldbach_short_1075`, in `LeanLab.GoldbachShort78.Short1075`
  - Conditional: Goldbach numbers in intervals of length `3 x^(26/1075+ε)`.
  - Hypotheses: `LiRow052` and `LiPrintedExceptionalCount`, theorems of R. Li
- `LeanLab.GoldbachShort78.windowCount_of_backward`, in `LeanLab.GoldbachShort78.Short1075`
  - Conditional: a lower bound for primes in short intervals gives the window count.
  - Hypotheses: `hin`, the short-interval prime bound
- `LeanLab.GoldbachShort78.goldbach_of_counts`, in `LeanLab.GoldbachShort78.Statements`
  - Conditional: if fewer integers lack a prime nearby than there are primes in the window, there is a Goldbach number in `[x, x+H]`.
  - Hypotheses: `hcount`, that counting inequality
- `LeanLab.GoldbachShort78.exponent_1075`, in `LeanLab.GoldbachShort78.Short1075`
  - Arithmetic of the exponent `26/1075`.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachShort78.goldbach_short_600`, in `LeanLab.GoldbachShort78.Short600`
  - Conditional: Goldbach numbers in intervals of length `3 x^(13/600+ε)`.
  - Hypotheses: `LiRow052` and `LiIIIExceptionalCount`, theorems of R. Li
- `LeanLab.GoldbachShort78.exponent_600`, in `LeanLab.GoldbachShort78.Short600`
  - Arithmetic of the exponent `13/600`.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldbachshort1075, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-03-000025, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Runbo Li, "Primes in almost all short intervals", arXiv:2407.05651v6
- Runbo Li, "The number of primes in short intervals and numerical calculations for Harman's sieve", arXiv:2308.04458
- Runbo Li, "Primes in almost all short intervals III", https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf

## goldbachshortc

**Goldbach numbers in intervals shorter than log² x for large x under the Riemann hypothesis**

- Palomar: PALOMAR-2026-12-14-000064
- Package: `GoldbachLeanGoldbachShortC`, `subDir = "entries/goldbachshortc"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldbachShortC`

Compared theorems:

- `LeanLab.Routes.GoldbachShortC.goldbach_c_all`, in `LeanLab.Routes.GoldbachShortC`
  - Conditional: for `x ≥ 4` and `9/4 ≤ K ≤ 5/2` a Goldbach number lies in `(x, x + (log x - 2 log log x)^2 + K log x]`.
  - Hypotheses: `RiemannHypothesis`; `SchoenfeldTheta`; `RHZeros`; even Goldbach up to `4·10^18`; `Chandee`; `SincLogMoments`; `L4`; `L2`; `SchoenfeldPsi`
- `LeanLab.Routes.GoldbachShortC.goldbach_c_nine_quarters`, in `LeanLab.Routes.GoldbachShortC`
  - Conditional: the case `K = 9/4`.
  - Hypotheses: `RiemannHypothesis`; `SchoenfeldTheta`; `RHZeros`; even Goldbach up to `4·10^18`; `Chandee`; `SincLogMoments`; `L4`; `L2`; `SchoenfeldPsi`

Ported code, credited as in NOTICE:

- `LeanLab/Vendor/GoldbachRH/` is vendored from [anser-software/goldbach-numbers-in-short-intervals](https://github.com/anser-software/goldbach-numbers-in-short-intervals), Copyright 2026 Anton Vynohradov, MIT licence, with parts by Avinash Bhojanapalli and He Li; keep `THIRD_PARTY/GoldbachRH-LICENSE`.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldbachshortc, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-14-000064, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Vynohradov, "Goldbach numbers in intervals of length log^2 x", doi:10.5281/zenodo.24441477

## goldston1990

**Goldbach representations in short intervals and primes in short intervals, after Goldston**

- Palomar: PALOMAR-2026-12-23-000062
- Package: `GoldbachLeanGoldston1990`, `subDir = "entries/goldston1990"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldston1990`

Compared theorems:

- `LeanLab.GoldbachGaps.Goldston1990.theorem6_proved`, in `LeanLab.GoldbachGaps.Goldston1990Thm6PNT`
  - Goldston's Theorem: a Fejér weighted Goldbach count near `N` differs from `K^2 N` by at most `J(N,K) + C K N + ε K^2 N`.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachGaps.Goldston1990.corollary1_proved`, in `LeanLab.GoldbachGaps.Goldston1990Corollaries`
  - Corollary 1: if `J(N,K) = o(K^2 N)` then the Goldbach representation count on `[N, N+K]` has its expected asymptotic. The condition on `J` is part of the statement and is not proved, so this is conditional.
  - Hypotheses: the mean square condition on `J`
- `LeanLab.GoldbachGaps.Goldston1990.corollary2_proved`, in `LeanLab.GoldbachGaps.Goldston1990Corollaries`
  - Corollary 2: under the same condition and `K ≥ C log^2 N`, at least `c K` integers in `[N, N+K]` are sums of two primes. Conditional.
  - Hypotheses: the mean square condition on `J`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldston1990, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-23-000062, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- D. A. Goldston, "Linnik's theorem on Goldbach numbers in short intervals", doi:10.1017/S001708950000937X

## goldstonsuriajaya2021

**An exact average Goldbach representation formula, after Goldston and Suriajaya**

- Palomar: PALOMAR-2026-10-22-000032
- Package: `GoldbachLeanGoldstonSuriajaya2021`, `subDir = "entries/goldstonsuriajaya2021"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldstonSuriajaya2021`

Compared theorems:

- `LeanLab.GoldbachAverage.U1440.gs_theorem1_full`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - Exact identity for the sum of `G n` up to `N`: main term, zero sum, linear and constant terms, a trivial-zero series and an error integral.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.gs_theorem1_full_real`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The same identity in the reals.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.EGS_indep_r`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The error integral does not depend on the radius `r`.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.EGS_im_eq_zero`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The error integral is real.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.logDeriv_zeta_neg_one_im`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - `ζ'/ζ` at `-1` is real.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.Z1_im_eq_zero`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The zero sum is real.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.zeroSum_summable`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The zero sum converges absolutely.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.trivSum_bounds`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The trivial-zero series lies between 0 and `π^2/3`.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.gs_theorem1_of_full`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The form of eq. 13: `N^2/2 - 2 Z1(N) + E(N) + O(N)`.
  - Hypotheses: none beyond ranges
- `LeanLab.GoldbachAverage.U1440.gs_theorem1_full_at_two`, in `LeanLab.GoldbachAverage.U1440Theorem1Full`
  - The identity evaluated at `N = 2`, a sanity instance.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldstonsuriajaya2021, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000032, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- D. A. Goldston, A. I. Suriajaya, "On an average Goldbach representation formula of Fujii", arXiv:2110.14250

## goldstonyang2016

**The average number of Goldbach representations**

- Palomar: PALOMAR-2026-10-22-000023
- Package: `GoldbachLeanGoldstonYang2016`, `subDir = "entries/goldstonyang2016"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGoldstonYang2016`

Compared theorems:

- `LeanLab.GoldbachAverage.gy_theorem2_proved`, in `LeanLab.GoldbachAverage.GYTheorem2RH`
  - Conditional: under RH, the Cesàro weighted Goldbach sum is `N^2/6 - 2 Σ_ρ N^(ρ+1)/(ρ(ρ+1)(ρ+2)) + O(N)`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.GoldbachAverage.gy_zeroSum_summable`, in `LeanLab.GoldbachAverage.GYTheorem2RH`
  - The sum over zeta zeros in the Cesàro formula converges.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/goldstonyang2016, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000023, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- D. A. Goldston, L. Yang, "The average number of Goldbach representations", arXiv:1601.06902

## granville2007

**The Riemann hypothesis is equivalent to an asymptotic for the average number of Goldbach representations, after Granville 2007**

- Palomar: PALOMAR-2026-10-21-000011
- Package: `GoldbachLeanGranville2007`, `subDir = "entries/granville2007"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGranville2007`

Compared theorems:

- `LeanLab.GoldbachAverage.avgRH_of_RH`, in `LeanLab.GoldbachAverage.FromVonKoch`
  - Conditional: under RH the sum of `G n` up to `N` is `N^2/2 + O(N^(3/2+ε))`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.GoldbachAverage.Converse.rh_of_avgRH`, in `LeanLab.GoldbachAverage.Converse`
  - Conditional: if that average estimate holds for every `ε > 0`, then RH holds.
  - Hypotheses: `AvgRH`, the average estimate
- `LeanLab.GoldbachAverage.Converse.granville_equiv_proved`, in `LeanLab.GoldbachAverage.Converse`
  - RH is equivalent to that average Goldbach estimate, an equivalent form of Granville's statement.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/granville2007, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-21-000011, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Granville, "Refinements of Goldbach's conjecture, and the generalized Riemann hypothesis", doi:10.7169/facm/1229618748

## granvillevandelunteriele1989

**Granville, van de Lune and te Riele's bound for the least prime in a Goldbach partition**

- Palomar: not registered
- Package: `GoldbachLeanGranvilleVanDeLuneTeRiele1989`, `subDir = "entries/granvillevandelunteriele1989"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionGranvilleVanDeLuneTeRiele1989`

Compared theorems:

- `LeanLab.GvLtR1989.gvltr_ratio_upTo2`, in `LeanLab.GvLtR1989.Chain`
  - For even `n` from 6 to 323740000 the least Goldbach prime exists and is below `1.603 log^2 n log log n`.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/granvillevandelunteriele1989, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Granville, J. van de Lune, H. J. J. te Riele, "Checking the Goldbach conjecture on a vector computer", https://ir.cwi.nl/pub/1570

## halupczok2012

**Halupczok's ternary Goldbach mean value theorem with primes in progressions and short intervals, repaired**

**Note.** Two theorems need six printed inputs. The other four need only `PPS1984Remark`, `PP1993Goldbach` or both, and two of those four reach the same conclusions as the first two.

- Palomar: PALOMAR-2026-10-28-000026
- Package: `GoldbachLeanHalupczok2012`, `subDir = "entries/halupczok2012"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHalupczok2012`

Compared theorems:

- `LeanLab.Halupczok2012.Task804Route.theorem2Zeroed_from_printed_inputs`, in `LeanLab.Halupczok2012.Route804`
  - Conditional: the repaired ternary mean value theorem, main term 0 when `gcd(a,q) ≠ 1`.
  - Hypotheses: `PPS1984Display5`, `PPS1984Display6`, `ShortSW`, `ZeroFreeHyp`, `DensityHyp`, `ExplicitFormulaHyp`
- `LeanLab.Halupczok2012.Task804Route.theorem2_from_printed_inputs`, in `LeanLab.Halupczok2012.Route804`
  - Conditional: the mean value theorem over moduli coprime to `a`.
  - Hypotheses: `PPS1984Display5`, `PPS1984Display6`, `ShortSW`, `ZeroFreeHyp`, `DensityHyp`, `ExplicitFormulaHyp`
- `LeanLab.Halupczok2012.theorem2Zeroed_U1510`, in `LeanLab.Halupczok2012.U1510Final`
  - Conditional: the repaired theorem from the two older inputs.
  - Hypotheses: `PPS1984Remark`, `PP1993Goldbach`
- `LeanLab.Halupczok2012.theorem2_U1510`, in `LeanLab.Halupczok2012.U1510Final`
  - Conditional: the coprime-moduli form from the two older inputs.
  - Hypotheses: `PPS1984Remark`, `PP1993Goldbach`
- `LeanLab.Halupczok2012.theorem3_of_remark`, in `LeanLab.Halupczok2012.U1510Final`
  - Conditional: a Bombieri-Vinogradov theorem for primes in short intervals.
  - Hypotheses: `PPS1984Remark`
- `LeanLab.Halupczok2012.theorem5_of_PP1993`, in `LeanLab.Halupczok2012.U1510Final`
  - Conditional: a short-interval mean square bound for binary Goldbach.
  - Hypotheses: `PP1993Goldbach`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/halupczok2012, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-28-000026, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Karin Halupczok, "Goldbach's problem with primes in arithmetic progressions and in short intervals", arXiv:1212.4406

## hardylittlewood1923

**Some problems of 'Partitio Numerorum'; III: On the expression of a number as a sum of primes**

- Palomar: PALOMAR-2026-10-22-000022
- Package: `GoldbachLeanHardyLittlewood1923`, `subDir = "entries/hardylittlewood1923"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHardyLittlewood1923`

Compared theorems:

- `LeanLab.HardyLittlewood1923.theoremB`, in `LeanLab.HardyLittlewood1923.TheoremBAll`
  - Weighted count for every `r ≥ 3` primes, `n` of the parity of `r`: asymptotic with the singular series.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremB_unlike`, in `LeanLab.HardyLittlewood1923.TheoremBUnlike`
  - For `n` of the other parity the weighted count is `o(n^(r-1))`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremB3`, in `LeanLab.HardyLittlewood1923.TheoremB34`
  - Weighted count for three primes, odd `n`: `ν₃(n)` is asymptotic to the singular series main term of size `n^2`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremB4`, in `LeanLab.HardyLittlewood1923.TheoremB34`
  - Weighted count for four primes, even `n`: asymptotic of size `n^3`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremC`, in `LeanLab.HardyLittlewood1923.TheoremC`
  - `N_r(n) (log n)^r` is asymptotic to `ν_r(n)` for `r ≥ 3`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremD`, in `LeanLab.HardyLittlewood1923.TheoremD`
  - Asymptotic formula for the number of representations of an odd `n` as three odd primes, with `C₃`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremD_ternary`, in `LeanLab.HardyLittlewood1923.TheoremD`
  - Every large odd `n` is a sum of three odd primes.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremE`, in `LeanLab.HardyLittlewood1923.TheoremE`
  - Asymptotic formula for four odd primes and even `n`, with `C₄`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremE_four`, in `LeanLab.HardyLittlewood1923.TheoremE`
  - Every large even `n` is a sum of four odd primes.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremE_assigned`, in `LeanLab.HardyLittlewood1923.TheoremEAssigned`
  - For a fixed odd prime `q`, every large even `n` is `q` plus three odd primes.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.theoremF`, in `LeanLab.HardyLittlewood1923.TheoremF`
  - Conditional: if the two-prime count has an asymptotic with constant `A` on even `n` and is `o(n / log^2 n)` on odd `n`, then `A = 2 C₂`.
  - Hypotheses: `hyp421 A` and `hyp422`, the eq. 4.21 and 4.22 assumptions, neither proved
- `LeanLab.HardyLittlewood1923.printed_423_false`, in `LeanLab.HardyLittlewood1923.TheoremF`
  - `2 C₂ ≠ C₂`, the inequality behind the correction of the printed eq. 4.23.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.U1503.printedA_form_all_U1503_closed`, in `LeanLab.HardyLittlewood1923.U1503Endpoint`
  - Conditional: Theorem A, eq. 3.113 form, the error in the `r`-prime weighted count is `O(n^(r-1+Θ-3/4) log^B n)`.
  - Hypotheses: `NoZerosRight Θ`: no Dirichlet L-function has a zero with real part above `Θ`, where `47/64 ≤ Θ < 3/4`
- `LeanLab.HardyLittlewood1923.U1574.hyps_satisfiable`, in `LeanLab.Verifications.U1574HLVerify`
  - Numbers `r` and `Θ` satisfying the range conditions exist; it does not show the zero hypothesis.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.U1574.noZerosRight_of_GRH`, in `LeanLab.Verifications.U1574HLVerify`
  - Conditional: GRH implies the zero hypothesis for every `Θ ≥ 1/2`.
  - Hypotheses: `GRH`
- `LeanLab.HardyLittlewood1923.U1574.printedA_form_all_of_GRH`, in `LeanLab.Verifications.U1574HLVerify`
  - Conditional: the Theorem A form under GRH.
  - Hypotheses: `GRH`
- `LeanLab.HardyLittlewood1923.U1574.singR_pos`, in `LeanLab.Verifications.U1574HLVerify`
  - The singular series is positive when `n` has the parity of `r`.
  - Hypotheses: none beyond ranges
- `LeanLab.HardyLittlewood1923.U1574.singR_summable`, in `LeanLab.Verifications.U1574HLVerify`
  - The singular series converges.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/hardylittlewood1923, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000022, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- G. H. Hardy, J. E. Littlewood, "Some problems of 'Partitio Numerorum'; III: On the expression of a number as a sum of primes", doi:10.1007/BF02403921

## heathbrown1985

**Vinogradov's three primes theorem and almost all binary Goldbach, after Heath-Brown 1985, with the Siegel-Walfisz theorem**

- Palomar: PALOMAR-2026-10-21-000005
- Package: `GoldbachLeanHeathBrown1985`, `subDir = "entries/heathbrown1985"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHeathBrown1985`

Compared theorems:

- `LeanLab.PNTPort.PsiChi.siegelWalfisz`, in `LeanLab.PNTPort.PsiChi.SiegelWalfisz`
  - Siegel-Walfisz: `psi x k l` equals `x / φ(k)` up to `K x exp(-c sqrt(log x))`, uniformly for `k ≤ (log x)^A`; constants ineffective.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.heathBrown_theorem1`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - Heath-Brown's Theorem 1: the sum over `2x < m ≤ 3x` of the error in the weighted binary Goldbach count, restricted to `p ≤ x`, is `O(x^2 (log x)^(-C))` for every `C`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.heathBrown_corollary1`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - The number of even integers up to `x` that are not a sum of two primes is `O(x (log x)^(-C))` for every `C`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.goldbach_logPowerSaving`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - The exceptional set `E(X)` of even numbers that are not sums of two primes is `O(X / (log X)^A)` for every `A`. This is not binary Goldbach.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.vinogradov_three_primes`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - Vinogradov: every sufficiently large odd number is a sum of three primes; the threshold is not explicit.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.three_primes_in_ap`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - There are infinitely many three-term arithmetic progressions of primes.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.PsiChi.goldbach_densityZero`, in `LeanLab.PNTPort.PsiChi.Unconditional`
  - `E(X) / X` tends to 0: almost all even numbers are sums of two primes.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/heathbrown1985, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-21-000005, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- D. R. Heath-Brown, "The ternary Goldbach problem", doi:10.4171/RMI/2

## helfgott62

**Helfgott's Proposition 6.2 on the ternary Goldbach minor arcs**

- Palomar: PALOMAR-2026-11-03-000029
- Package: `GoldbachLeanHelfgott62`, `subDir = "entries/helfgott62"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHelfgott62`

Compared theorems:

- `LeanLab.Helfgott2013.U1538.lemma61_paper`, in `LeanLab.Helfgott2013.Decomp1538a`
  - A partial summation inequality: bounds on partial sums of `f` give a bound for `Σ f g`.
  - Hypotheses: a majorant `F` of the partial sums, `h61`
- `LeanLab.Helfgott2013.U1538.prop62`, in `LeanLab.Helfgott2013.Decomp1538b`
  - Conditional: Proposition 6.2 in a general measure space.
  - Hypotheses: the paper's premises 6.4 and 6.5, `h64` and `h65`, not proved
- `LeanLab.Helfgott2013.U1538.prop62_arcs`, in `LeanLab.Helfgott2013.Decomp1538c`
  - Conditional: Proposition 6.2 on the major arcs of the circle.
  - Hypotheses: premises 6.4 and 6.5, `h64` and `h65`
- `LeanLab.Helfgott2013.U1538.prop62_series_real`, in `LeanLab.Helfgott2013.Decomp1538b`
  - Conditional: Proposition 6.2 for an absolutely summable series and real levels.
  - Hypotheses: premises 6.4 and 6.5, `h64` and `h65`

Cite:

```text
S. Hubbard, goldbach-lean, entries/helfgott62, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-03-000029, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Harald A. Helfgott, "The ternary Goldbach conjecture is true", arXiv:1312.7748

## helfgottmajor

**Major arcs for Goldbach's problem: Theorem 1.1**

- Palomar: PALOMAR-2026-12-15-000064
- Package: `GoldbachLeanHelfgottMajor`, `subDir = "entries/helfgottmajor"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHelfgottMajor`

Compared theorems:

- `LeanLab.HelfgottMajor.SplitGaussian123.major_arcs_of_book_zero_count`, in `LeanLab.HelfgottMajor.SPLIT_tail_mass_of_book_zero_count`
  - Conditional: Theorem 1.1, the major arc estimate for primitive characters of modulus up to 300000 and `x ≥ 10^8`.
  - Hypotheses: `BookZeroCount`, display 3.95 of Helfgott's book; `HelfgottInput`, Platt's GRH verification, inside the conclusion `Theorem11`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/helfgottmajor, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-15-000064, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- H. A. Helfgott, "Major arcs for Goldbach's problem", arXiv:1305.2897

## helfgottplatt2013

**Proth's criterion and the prime ladder reduction for ternary Goldbach up to 8.875 · 10^30**

- Palomar: PALOMAR-2026-11-16-000012
- Package: `GoldbachLeanHelfgottPlatt2013`, `subDir = "entries/helfgottplatt2013"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionHelfgottPlatt2013`

Compared theorems:

- `LeanLab.HelfgottPlatt.U1455.proth_iff`, in `LeanLab.HelfgottPlatt.HelfgottPlattU1455ProthIff`
  - Proth's criterion as an equivalence.
  - Hypotheses: none beyond ranges
- `LeanLab.HelfgottPlatt.U6816.theorem4_1_of_ranges`, in `LeanLab.HelfgottPlatt.HelfgottPlattU6816Sharp`
  - Conditional: ternary Goldbach for odd numbers up to about `8.875·10^30`.
  - Hypotheses: `EvenGoldbachUpTo (4·10^18)`; `hL`, prime ladders `L i` satisfying `RangeOK` for all 492700 ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/helfgottplatt2013, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-16-000012, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- H. A. Helfgott, D. J. Platt, "Numerical verification of the ternary Goldbach conjecture up to 8.875 · 10^30", arXiv:1305.3062

## kadirilumley2014

**Short effective intervals containing primes**

- Palomar: PALOMAR-2026-11-23-000007
- Package: `GoldbachLeanKadiriLumley2014`, `subDir = "entries/kadirilumley2014"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionKadiriLumley2014`

Compared theorems:

- `LeanLab.KadiriLumley2014.PalomarEntry57.corollary57_of_inputs`, in `LeanLab.KadiriLumley2014.PalomarEntry57`
  - Conditional: every odd `n` with `5 < n < 1886389443·4·10^18` is a sum of three primes.
  - Hypotheses: `EvenGoldbachUpTo (4·10^18)`; `MVBrunTitchmarsh`; `hDus`, Dusart's `θ` bound; `h0` and `h57`, numerical row inequalities
- `LeanLab.KadiriLumley2014.PalomarKL45.kl45_of_inputs`, in `LeanLab.KadiriLumley2014.PalomarKL45`
  - Conditional: the row 45 short-interval prime result.
  - Hypotheses: `MVBrunTitchmarsh`; `hDus`; `h45`, a numerical row inequality
- `LeanLab.KadiriLumley2014.PalomarEntry.row_of_inputs`, in `LeanLab.KadiriLumley2014.PalomarEntry`
  - Conditional: a row of Table 2 gives a prime in every interval `((1-1/Δ)x, x)` past its threshold.
  - Hypotheses: `CostaEstimate`; `MVBrunTitchmarsh`; `hE`, the row's numerical inequality including a sum over zeta zeros
- `LeanLab.KadiriLumley2014.PalomarSummable.zeroError_hasSum`, in `LeanLab.KadiriLumley2014.PalomarSummable`
  - The series over zeta zeros in the error term converges.
  - Hypotheses: none beyond ranges
- `LeanLab.KadiriLumley2014.PalomarSummable.row_zeroError_hasSum`, in `LeanLab.KadiriLumley2014.PalomarSummable`
  - The same for every printed row.
  - Hypotheses: none beyond ranges
- `LeanLab.KadiriLumley2014.Row59Budget.row59_of_inputs`, in `LeanLab.KadiriLumley2014.Row59Budget`
  - Conditional: the row 59 result, a prime in `((1-1/1946282821)x, x)` for `x > e^59`.
  - Hypotheses: `hDus`; `MVBrunTitchmarsh`; `PlattTrudgianHeight`; `RosserTheorem19`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/kadirilumley2014, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-23-000007, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Habiba Kadiri, Allysa Lumley, "Short effective intervals containing primes", arXiv:1407.7902

## kaniecki1995

**Sums of two odd primes in short intervals: a correction to Lemma 7 of Kaniecki's paper on Šnirelman's constant**

- Palomar: PALOMAR-2026-11-16-000008
- Package: `GoldbachLeanKaniecki1995`, `subDir = "entries/kaniecki1995"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionKaniecki1995`

Compared theorems:

- `LeanLab.Kaniecki1995.not_lemma7_printed`, in `LeanLab.Kaniecki1995.Gap`
  - Lemma 7 as printed, with an open right end, is false.
  - Hypotheses: none beyond ranges
- `LeanLab.KanieckiGap.lemma7_printed_false_at_6`, in `LeanLab.KanieckiGap.Lemma7`
  - It fails at `x = 6`.
  - Hypotheses: none beyond ranges
- `LeanLab.KanieckiGap.lemma7_closed`, in `LeanLab.KanieckiGap.Lemma7`
  - With the right end included, the lemma holds for every integer `x > 4`.
  - Hypotheses: none beyond ranges
- `LeanLab.KanieckiGap.RealIntervals127.lemma7_closed_real`, in `LeanLab.KanieckiGap.RealIntervals127`
  - The repaired lemma for every real `x > 4`.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/kaniecki1995, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-16-000008, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- L. Kaniecki, "On Šnirelman's constant under the Riemann hypothesis", Acta Arithmetica 72, 1995, pages 361-374

## kumchevliu2007

**A remark on the conjecture of Kumchev and Liu on sums of a prime and the square of a prime**

- Palomar: not registered
- Package: `GoldbachLeanKumchevLiu2007`, `subDir = "entries/kumchevliu2007"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionKumchevLiu2007`

Compared theorems:

- `LeanLab.KumchevLiu2007.Novelty1612.conjecture_printed_false`, in `LeanLab.KumchevLiu2007.PrintedConjecture`
  - The conjecture as printed on page 1 is false, since squares are not excluded.
  - Hypotheses: none beyond ranges
- `LeanLab.KumchevLiu2007.Novelty1612.not_form_family`, in `LeanLab.KumchevLiu2007.PrintedConjecture`
  - For `t ≥ 1` such a square is not a prime plus a prime square.
  - Hypotheses: none beyond ranges
- `LeanLab.KumchevLiu2007.Novelty1612.inH2_family`, in `LeanLab.KumchevLiu2007.PrintedConjecture`
  - The squares of `30t+6` satisfy the paper's local conditions.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/kumchevliu2007, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. V. Kumchev, J. Y. Liu, "Sums of primes and squares of primes in short intervals", arXiv:0801.0130

## kumchevliu2007thm1

**Sums of primes and squares of primes in short intervals: Theorem 1 from Proposition 1**

- Palomar: PALOMAR-2026-11-19-000015
- Package: `GoldbachLeanKumchevLiu2007Thm1`, `subDir = "entries/kumchevliu2007thm1"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionKumchevLiu2007Thm1`

Compared theorems:

- `LeanLab.KumchevLiu2007.Task129W.thm1_written_of_eq33`, in `LeanLab.KumchevLiu2007.Thm1Written`
  - Conditional: Theorem 1 as written, for `H ≤ X^(1-ε)`.
  - Hypotheses: `Eq33Hyp`, display 33, not proved
- `LeanLab.KumchevLiu2007.Task129W.thm1_full_of_written_small_eps`, in `LeanLab.KumchevLiu2007.Thm1Written`
  - Conditional: the written form gives the printed range `H ≤ X` when `ε ≤ 5/18`.
  - Hypotheses: `kumchev_liu_thm1_written`, the written theorem
- `LeanLab.KumchevLiu2007.Task129W.written_range_nonempty`, in `LeanLab.KumchevLiu2007.Thm1Written`
  - The range of `X` and `H` in the theorem is not empty.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/kumchevliu2007thm1, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-19-000015, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. V. Kumchev, J. Y. Liu, "Sums of primes and squares of primes in short intervals", arXiv:0801.0130

## languascopintzzaccagnini2007

**On the sum of two primes and k powers of two**

- Palomar: PALOMAR-2026-11-23-000024
- Package: `GoldbachLeanLanguascoPintzZaccagnini2007`, `subDir = "entries/languascopintzzaccagnini2007"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionLanguascoPintzZaccagnini2007`

Compared theorems:

- `LeanLab.LPZ2007.cor42_of_three_inputs`, in `LeanLab.LPZ2007.ThreeInputs1123`
  - Conditional: Corollary 4.2, the binary major arc estimate outside exceptional moduli.
  - Hypotheses: `Lemma41Statement481`, `JutilaTheorem18_481`, `IwaniecTheorem2_1123`
- `LeanLab.LPZ2007.repaired_mainJ131_of_three_inputs`, in `LeanLab.LPZ2007.ThreeInputs1123`
  - Conditional: the main theorem on even `N` in `[2X/3, X]`, with coefficient `2 c₀ C(k,N)`.
  - Hypotheses: `Lemma41Statement481`, `JutilaTheorem18_481`, `IwaniecTheorem2_1123`
- `LeanLab.LPZ2007.global_primes_of_three_inputs`, in `LeanLab.LPZ2007.ThreeInputs1123`
  - Conditional: all but `O(X^(3/5) log^10 X)` even `N ≤ X` are two primes and `k` powers of 2.
  - Hypotheses: `Lemma41Statement481`, `JutilaTheorem18_481`, `IwaniecTheorem2_1123`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/languascopintzzaccagnini2007, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-23-000024, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Languasco, J. Pintz, A. Zaccagnini, "On the sum of two primes and k powers of two", doi:10.1112/blms/bdm062

## languascozaccagnini2012

**The number of Goldbach representations of an integer**

- Palomar: PALOMAR-2026-10-22-000025
- Package: `GoldbachLeanLanguascoZaccagnini2012`, `subDir = "entries/languascozaccagnini2012"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionLanguascoZaccagnini2012`

Compared theorems:

- `LeanLab.GoldbachAverage.lz_theorem1_proved`, in `LeanLab.GoldbachAverage.LZTheorem1RH`
  - Conditional: under RH the Goldbach sum is `N^2/2 - 2 Z1(N) + O(N log^3 N)`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.GoldbachAverage.bsp_upper_proved`, in `LeanLab.GoldbachAverage.LZTheorem1RH`
  - Conditional: the Bhowmik and Schlage-Puchta error `O(N log^5 N)`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.GoldbachAverage.fujii_proved`, in `LeanLab.GoldbachAverage.LZTheorem1RH`
  - Conditional: Fujii's error `O((N log N)^(4/3))`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.GoldbachAverage.lz_zeroSum_summable`, in `LeanLab.GoldbachAverage.LZTheorem1RH`
  - The zero sum converges.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/languascozaccagnini2012, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000025, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Languasco, A. Zaccagnini, "The number of Goldbach representations of an integer", arXiv:1011.3198
- D. A. Goldston, A. I. Suriajaya, "On an average Goldbach representation formula of Fujii", arXiv:2110.14250
- A. Fujii, "An additive problem of prime numbers. II", Proc. Japan Acad. Ser. A Math. Sci. 67, 1991, 248-252
- G. Bhowmik, J.-C. Schlage-Puchta, "Mean representation number of integers as the sum of primes", arXiv:0806.3295

## languascozaccagnini2016

**Cesàro average in short intervals for Goldbach numbers**

- Palomar: PALOMAR-2026-12-23-000063
- Package: `GoldbachLeanLanguascoZaccagnini2016`, `subDir = "entries/languascozaccagnini2016"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionLanguascoZaccagnini2016`

Compared theorems:

- `LeanLab.LZCesaroShort.theorem1P_proved`, in `LeanLab.LZCesaroShort.Theorem1PProved`
  - Conditional: under RH, the Cesàro average of Goldbach representations over `[N-H, N+H]` is `H N` minus a zero sum, with an explicit error shape.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.LZCesaroShort.theorem2a_proved`, in `LeanLab.LZCesaroShort.Theorem1PProved`
  - Conditional: under RH, the bound of Theorem 2 for partial weighted sums with `|y| < H`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.LZCesaroShort.theorem2bP_proved`, in `LeanLab.LZCesaroShort.PrintedProps`
  - Conditional: under RH, the sharper bound at `y = H`.
  - Hypotheses: `RiemannHypothesis`
- `LeanLab.LZCesaroShort.lz_cesaro_zeroSum_summable`, in `LeanLab.LZCesaroShort.Summable`
  - The short-interval zero sum converges.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.

Cite:

```text
S. Hubbard, goldbach-lean, entries/languascozaccagnini2016, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-23-000063, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Languasco, A. Zaccagnini, "Cesàro average in short intervals for Goldbach numbers", arXiv:1606.00869

## linnik1951

**Prime numbers and powers of two**

- Palomar: PALOMAR-2026-11-23-000006
- Package: `GoldbachLeanLinnik1951`, `subDir = "entries/linnik1951"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionLinnik1951`

Compared theorems:

- `LeanLab.Linnik1951.linnik1951_decomposed_final_b1122`, in `LeanLab.Linnik1951.Burst1122RouteFinal`
  - Conditional: under GRH every large even `N` is two primes plus at most `K` powers of 2, with `K` not explicit.
  - Hypotheses: `GRH`
- `LeanLab.Linnik1951.linnik1951_theorem_printed1129`, in `LeanLab.Linnik1951.PrintedTheorem1129`
  - Conditional: under GRH, the counting formula with exactly `k ≥ 3` powers of 2 and a lower bound for its main term.
  - Hypotheses: `GRH`
- `LeanLab.Linnik1951.linnik1951_error_page154_1129`, in `LeanLab.Linnik1951.PrintedTheorem1129`
  - Conditional: under GRH, the page 154 error bound.
  - Hypotheses: `GRH`

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/linnik1951, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-23-000006, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Yu. V. Linnik, "Prime numbers and powers of two", https://www.mathnet.ru/eng/tm1114
- P. X. Gallagher, "Primes and powers of 2", doi:10.1007/BF01390190

## mann1942

**Mann's alpha plus beta theorem for Schnirelmann density, after Mann 1942**

- Palomar: PALOMAR-2026-10-22-000024
- Package: `GoldbachLeanMann1942`, `subDir = "entries/mann1942"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionMann1942`

Compared theorems:

- `LeanLab.Schnirelmann.Mann.mann_sum`, in `LeanLab.Schnirelmann.Mann`
  - Mann's theorem for `h+1` sets: the Schnirelmann density of the sumset is at least the minimum of 1 and the sum of the densities.
  - Hypotheses: none beyond ranges
- `LeanLab.Schnirelmann.Mann.mann`, in `LeanLab.Schnirelmann.Mann`
  - Mann: `σ(A+B) ≥ min(1, σA + σB)` when `A` and `B` contain 0.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/mann1942, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000024, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- H. B. Mann, "A proof of the fundamental theorem on the density of sums of sets of positive integers", doi:10.2307/1968807
- M. B. Nathanson, "Additive number theory and the Dyson transform", arXiv:2407.12253

## martin2018

**A misprint in Martin's refined Goldbach conjecture for primes congruent to 1 mod 4**

- Palomar: not registered
- Package: `GoldbachLeanMartin2018`, `subDir = "entries/martin2018"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionMartin2018`

Compared theorems:

- `LeanLab.Martin2018.conj1_2_iv_printed_false`, in `LeanLab.Martin2018.Statements`
  - Conjecture 1.2 iv as printed, listing 18 for 38, is false.
  - Hypotheses: none beyond ranges
- `LeanLab.Martin2018.conj1_2_iv_exceptions`, in `LeanLab.Martin2018.Statements`
  - 2, 6, 14, 38 and 62 are not sums of two primes that are 1 mod 4.
  - Hypotheses: none beyond ranges
- `LeanLab.Martin2018.eighteen_is_sum`, in `LeanLab.Martin2018.Statements`
  - 18 is such a sum.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/martin2018, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Kimball Martin, "Refined Goldbach conjectures with primes in progressions", arXiv:1806.00946

## oliveiraesilvaherzogpardi2014

**Records of the least prime in a Goldbach partition up to 10^8**

- Palomar: not registered
- Package: `GoldbachLeanOliveiraESilvaHerzogPardi2014`, `subDir = "entries/oliveiraesilvaherzogpardi2014"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionOliveiraESilvaHerzogPardi2014`

Compared theorems:

- `LeanLab.OeSHP2014.table4_least`, in `LeanLab.OeSHP2014.Table4`
  - The Table 4 rows with `n ≤ 10^8` are exact records of the least Goldbach prime.
  - Hypotheses: none beyond ranges
- `LeanLab.OeSHP2014.table4_complete`, in `LeanLab.OeSHP2014.Table4`
  - No record below `10^8` is missing from the table.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/oliveiraesilvaherzogpardi2014, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Tomás Oliveira e Silva, Siegfried Herzog, Silvio Pardi, "Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4 · 10^18", https://doi.org/10.1090/S0025-5718-2013-02787-1

## pintz2018

**The exceptional set in Goldbach's problem: the weighted density and optimisation steps**

**Note.** Abstract optimisation and density steps only; no statement here about the Goldbach exceptional set itself.

- Palomar: PALOMAR-2026-11-16-000024
- Package: `GoldbachLeanPintz2018`, `subDir = "entries/pintz2018"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionPintz2018`

Compared theorems:

- `LeanLab.Pintz2018.Greedy117.theoremK_ordered_integral`, in `LeanLab.Pintz2018.Greedy117`
  - Conditional: Theorem K, a maximiser of the weighted density problem saturates every coordinate before the last active one.
  - Hypotheses: `hmax`, a maximiser `d` is assumed to exist, within the budget
- `LeanLab.Pintz2018.Residual117.saturation_and_residual`, in `LeanLab.Pintz2018.Residual117`
  - Conditional: saturation, budget tightness and the residual equation for an abstract cost.
  - Hypotheses: `hmax`, an assumed maximiser; `hdeficit`, some cap is not reached
- `LeanLab.Pintz2018.Density117.excess_bound_of_720`, in `LeanLab.Pintz2018.Density117`
  - Conditional: Theorem J, the excess bound from estimate 7.20.
  - Hypotheses: `h720`, the analytic estimate, not proved

Cite:

```text
S. Hubbard, goldbach-lean, entries/pintz2018, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-16-000024, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- J. Pintz, "A new explicit formula in the additive theory of primes with applications II. The exceptional set in Goldbach's problem", arXiv:1804.09084v2

## pomerance2011

**Pomerance's explicit Pólya-Vinogradov inequality**

- Palomar: PALOMAR-2026-12-16-000010
- Package: `pomerance2011`, `subDir = "entries/pomerance2011"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionPomerance2011`

Compared theorems:

- `LeanLab.HelfgottMajor.PomeranceInt682.pomerance_theorem_1_int`, in `LeanLab.HelfgottMajor.PomeranceInt682`
  - Pomerance's explicit Pólya-Vinogradov inequality for primitive characters, even and odd constants.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/pomerance2011, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-16-000010, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Carl Pomerance, "Remarks on the Pólya-Vinogradov inequality", Integers 11A (2011), Article A19

## ramare1995

**On Šnirel'man's constant**

- Palomar: PALOMAR-2026-12-22-000162
- Package: `ramare1995`, `subDir = "entries/ramare1995"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionRamare1995`

Compared theorems:

- `LeanLab.Ramare1995.Theorem1.theorem1_of`, in `LeanLab.Ramare1995.Theorem1`
  - Conditional: every even `N` is a sum of at most 6 primes.
  - Hypotheses: `Theorem2`, the paper's Theorem 2 in an even-only form; even Goldbach up to `2·10^10`; `RSShortIntervals`
- `LeanLab.Ramare1995.Theorem1.corollary_of`, in `LeanLab.Ramare1995.Theorem1`
  - Conditional: every `n > 1` is a sum of at most 7 primes.
  - Hypotheses: `Theorem2`; even Goldbach up to `2·10^10`; `RSShortIntervals`
- `LeanLab.Ramare1995.Theorem91.theorem91`, in `LeanLab.Ramare1995.Theorem91`
  - Theorem 9.1, an additive basis lemma for sets with a lower density bound.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/ramare1995, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-22-000162, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- "On Šnirel'man's constant", http://www.numdam.org/item?id=ASNSP_1995_4_22_4_645_0

## renyi1948

**Renyi's theorem, Renyi 1948: every large even number is a prime plus a number with at most 8 prime factors**

- Palomar: PALOMAR-2026-10-22-000028
- Package: `GoldbachLeanRenyi1948`, `subDir = "entries/renyi1948"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionRenyi1948`

Compared theorems:

- `LeanLab.PNTPort.BVMax.renyi8_fixedK`, in `LeanLab.PNTPort.BVMax.Renyi8Main`
  - Every large even `N` is `p + m` with `p` prime and `Ω(m) ≤ 8`; threshold not explicit.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.renyi8_fixedK_count`, in `LeanLab.PNTPort.BVMax.Renyi8Main`
  - Every large even `N` has at least `e^(-36) N / (2 log^2 N)` primes `p < N` with `N - p` having at most 8 prime factors with multiplicity.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.renyi_fixedK`, in `LeanLab.PNTPort.BVMax.RenyiFixedK`
  - The weaker statement with `Ω(m) ≤ 13000`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.renyi_fixedK_count`, in `LeanLab.PNTPort.BVMax.RenyiFixedK`
  - A count of at least `1000 e^(-36) N / log^2 N` such representations with `Ω ≤ 13000`.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.twin_renyi_count`, in `LeanLab.PNTPort.BVMax.TwinRenyi`
  - Infinitely often `Ω(p+2) ≤ 13000`, with a lower bound for the count; derived by the lab, not a result of Rényi 1948.
  - Hypotheses: none beyond ranges
- `LeanLab.PNTPort.BVMax.renyi8_isAtMostAlmostPrime`, in `SolutionRenyi1948`
  - The `Ω ≤ 8` theorem stated with `Nat.IsAtMostAlmostPrime`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/renyi1948, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000028, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- A. Renyi, "On the representation of an even number as the sum of a single prime and a single almost-prime number", https://www.mathnet.ru/eng/im3018

## romanov1934

**Romanov's theorem: the integers of the form p + 2^k have positive lower density, with Erdős' complement, after Romanov 1934 and Erdős 1950**

- Palomar: PALOMAR-2026-10-22-000002
- Package: `GoldbachLeanRomanov1934`, `subDir = "entries/romanov1934"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionRomanov1934`

Compared theorems:

- `LeanLab.Romanov.romanov`, in `LeanLab.Romanov.Final`
  - Romanov: a positive proportion of integers have the form `p + 2^k`.
  - Hypotheses: none beyond ranges
- `LeanLab.Romanov.romanov_pos`, in `LeanLab.Romanov.PositiveK`
  - The same with `k ≥ 1`, for all large `x`.
  - Hypotheses: none beyond ranges
- `LeanLab.Romanov.erdos_odd_not_sum`, in `LeanLab.Romanov.Erdos`
  - Erdős: no number `119477317 + 346729110 t` is of the form `p + 2^k`, and each is odd.
  - Hypotheses: none beyond ranges
- `LeanLab.Romanov.erdos_density`, in `LeanLab.Romanov.ErdosDensity`
  - The odd numbers not of the form `p + 2^k` have lower density at least `1/(2·346729110)`.
  - Hypotheses: none beyond ranges
- `LeanLab.Romanov.romanov_erdos`, in `LeanLab.Romanov.ErdosDensity`
  - Both sets, the representable and the odd non-representable numbers, have positive lower density.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/romanov1934, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000002, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- N. P. Romanov, "Über einige Sätze der additiven Zahlentheorie", doi:10.1007/BF01449161
- P. Erdős, "On integers of the form 2^k + p and some related problems", Summa Brasiliensis Mathematicae 2, 1950, pages 113-123

## saouter1998

**Checking the odd Goldbach conjecture up to 10^20**

- Palomar: PALOMAR-2026-11-02-000012
- Package: `GoldbachLeanSaouter1998`, `subDir = "entries/saouter1998"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionSaouter1998`

Compared theorems:

- `GoldbachLean.Saouter1998.Paper.N_form`, in `GoldbachLean.Saouter1998.Paper`
  - The ladder terms `N k` are Proth numbers `2^22 (10k+3) + 1`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.N_three`, in `GoldbachLean.Saouter1998.Paper`
  - `N 3 = 138412033`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.printed_three_ne`, in `GoldbachLean.Saouter1998.Paper`
  - The printed constant 1258213 gives a different value at `k = 3`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.printed_not_form`, in `GoldbachLean.Saouter1998.Paper`
  - The printed formula never gives the Proth shape.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.printed_gap`, in `GoldbachLean.Saouter1998.Paper`
  - The repaired and printed formulas differ by 11324700.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.last_prime_form`, in `GoldbachLean.Saouter1998.Paper`
  - Arithmetic facts about the last rung, just above `10^20`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Paper.lemma2`, in `GoldbachLean.Saouter1998.Paper`
  - 5 is a quadratic non-residue for primes ending in 3.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.BLS.lemma1`, in `GoldbachLean.Saouter1998.Lemma1Proof`
  - The Brillhart, Lehmer and Selfridge primality criterion, Lemma 1.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Thm2.theorem2`, in `GoldbachLean.Saouter1998.Theorem2`
  - Saouter's Theorem 2, the primality test for `2^22 R + 1` with witness 5.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Thm2.last_prime`, in `GoldbachLean.Saouter1998.Theorem2`
  - `100000000209366024193` is prime.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Thm2.first_prime`, in `GoldbachLean.Saouter1998.Theorem2`
  - `138412033` is prime.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Thm1.theorem1`, in `GoldbachLean.Saouter1998.Theorem1`
  - Theorem 1: primality test for `2^22 R + 1 < 10^20` given a witness `a` with `a^((N-1)/2) = -1`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Thm1.theorem1_int`, in `GoldbachLean.Saouter1998.Theorem1`
  - Theorem 1 with an integer witness.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Table1.table1_head`, in `GoldbachLean.Saouter1998.Table1`
  - The first entry of Table 1 is 138412033.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Table1.table1_gaps`, in `GoldbachLean.Saouter1998.Table1`
  - Consecutive Table 1 rungs increase by less than `4·10^11`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Table1.printed_three_composite`, in `GoldbachLean.Saouter1998.Table1`
  - The value from the printed constant at `k = 3` is composite.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.Table1Thm2.table1_prime_thm2`, in `GoldbachLean.Saouter1998.Table1`
  - All 100 rungs of Table 1 are prime.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Saouter1998.ProthLadder.ternaryGoldbachUpTo_1e20_of_even`, in `GoldbachLean.Saouter1998.ProthLadder`
  - Conditional: every odd number from 7 to `10^20` is a sum of three primes.
  - Hypotheses: `EvenGoldbachUpTo (4·10^18)`, a published computation
- `GoldbachLean.Saouter1998.ProthLadder.ternaryGoldbachUpTo_293_vacuity`, in `GoldbachLean.Saouter1998.ProthLadder`
  - Ternary Goldbach up to 293, unconditionally, a small check.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/saouter1998, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-02-000012, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Yannick Saouter, "Checking the odd Goldbach conjecture up to 10^20", doi:10.1090/S0025-5718-98-00928-4
- H. A. Helfgott, David J. Platt, "Numerical verification of the ternary Goldbach conjecture up to 8.875·10^30", arXiv:1305.3062

## schnirelmann1933

**Schnirelmann's theorem: every integer n >= 2 is a sum of at most 30772 primes, after Schnirelmann 1933**

- Palomar: PALOMAR-2026-10-22-000005
- Package: `GoldbachLeanSchnirelmann1933`, `subDir = "entries/schnirelmann1933"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionSchnirelmann1933`

Compared theorems:

- `LeanLab.SchnirelmannGoldbach.S4_schnirelmann_pos`, in `LeanLab.SchnirelmannGoldbach.Discharged`
  - The set of Goldbach numbers together with 0 and 1 has positive Schnirelmann density.
  - Hypotheses: none beyond ranges
- `LeanLab.SchnirelmannGoldbach.schnirelmann_bounded_primes`, in `LeanLab.SchnirelmannGoldbach.Unconditional`
  - Schnirelmann: there is `H` such that every `n ≥ 2` is a sum of at most `H` primes.
  - Hypotheses: none beyond ranges
- `LeanLab.SchnirelmannExplicit.Sharper6.schnirelmann_bounded_primes_H₆`, in `LeanLab.SchnirelmannExplicit.Sharper6`
  - Explicit form: every `n ≥ 2` is a sum of at most `H₆ = 30772` primes.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/schnirelmann1933, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-22-000005, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- L. Schnirelmann, "Über additive Eigenschaften von Zahlen", doi:10.1007/BF01448914
- M. B. Nathanson, "Additive Number Theory: The Classical Bases", doi:10.1007/978-1-4757-3845-2
- O. Ramaré, "On Šnirel'man's constant", https://numdam.org/item/ASNSP_1995_4_22_4_645_0/

## sinisalo1993

**A ternary Goldbach range from Sinisalo's check to 4 · 10^11 and a prime gap bound, both assumed**

- Palomar: not registered
- Package: `GoldbachLeanSinisalo1993`, `subDir = "entries/sinisalo1993"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionSinisalo1993`

Compared theorems:

- `LeanLab.Sinisalo1993.Ternary.ternary_upto_YP_S`, in `LeanLab.Sinisalo1993.Ternary`
  - Conditional: every odd number from 7 to 73029999999000 is a sum of three primes.
  - Hypotheses: `YoungPotler`, the prime gap bound; `EvenGoldbachUpTo (4·10^11)`

Cite:

```text
S. Hubbard, goldbach-lean, entries/sinisalo1993, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- M. K. Sinisalo, "Checking the Goldbach conjecture up to 4 · 10^11", doi:10.1090/S0025-5718-1993-1185250-6

## song2020

**The ternary Goldbach-Vinogradov theorem with almost equal Piatetski-Shapiro primes**

- Palomar: PALOMAR-2026-11-23-000004
- Package: `GoldbachLeanSong2020`, `subDir = "entries/song2020"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionSong2020`

Compared theorems:

- `LeanLab.Song2020.Palomar1122Song.songWindow_margin_of_lemma3`, in `LeanLab.Song2020.Palomar1122Song`
  - Conditional: almost equal Piatetski-Shapiro three primes with window exponent `(52-45γ)/8 + δ`.
  - Hypotheses: `Lemma3 (7/8)`, Theorem 3 of Pan and Pan 1988
- `LeanLab.Song2020.Palomar1122Song.asymptotic_margin_of_lemma3`, in `LeanLab.Song2020.Palomar1122Song`
  - Conditional: the asymptotic formula in the same windows.
  - Hypotheses: `Lemma3 (7/8)`
- `LeanLab.Song2020.Palomar1122Song.songTheorem1_of_lemma3_logTransfer`, in `LeanLab.Song2020.Palomar1122Song`
  - Conditional: Theorem 1 at the exact window.
  - Hypotheses: `Lemma3 (7/8)`; `LogTransferDQ`, the page 9 transfer step, which the lab could not prove

Ported code, credited as in NOTICE:

- `PortedVanDerCorput.lean` is ported from a Prove2Me submission, Copyright 2026 Jason Hickey, Apache-2.0; its differencing part is by Shuze Chen, from openai/math.

Cite:

```text
S. Hubbard, goldbach-lean, entries/song2020, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-23-000004, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Yanbo Song, "The ternary Goldbach-Vinogradov theorem with almost equal Piatetski-Shapiro primes", arXiv:2012.06322v1

## tchudakov1938

**On the density of the set of even numbers which are not representable as a sum of two odd primes**

- Palomar: not registered
- Package: `tchudakov1938`, `subDir = "entries/tchudakov1938"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionTchudakov1938`

Compared theorems:

- `LeanLab.Tchudakov1938.theorem1`, in `LeanLab.Tchudakov1938.Main`
  - The number of even `n ≤ x` that are not sums of two odd primes is below `C x / (log x)^M` for every `M > 0`.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/tchudakov1938, commit 359208f9f35697b6569cebd725b2141319261c36, not registered with Palomar, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- N. G. Tchudakov (Chudakov), "On the density of the set of even numbers which are not representable as a sum of two odd primes", Izv. Akad. Nauk SSSR Ser. Mat. 2:1 (1938), 25-40
- D. R. Heath-Brown, "The ternary Goldbach problem", doi:10.4171/RMI/2

## togashiuchiyama1964

**Togashi and Uchiyama: large even numbers as sums of two almost primes of order three, conditional on the paper's Lemma 4**

**Note.** The first theorem has the form: there is an `ε` in `(0, 1/30)` such that the sieve input at that `ε` implies the conclusion. Such a form can hold without the input ever being used; rely on the second theorem.

- Palomar: PALOMAR-2026-12-18-000104
- Package: `togashiuchiyama1964`, `subDir = "entries/togashiuchiyama1964"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionTogashiUchiyama1964`

Compared theorems:

- `LeanLab.AlmostPrimeSums.Decomp1544c.togashiUchiyama_of_lemma4`, in `LeanLab.AlmostPrimeSums.Decomp1544c`
  - Conditional, weak form: there is some `ε` for which the sieve input implies that large even `N` split as two coprime parts with at most three prime factors each.
  - Hypotheses: `LowerSieveInput Ttwin ε` at one unspecified `ε`
- `LeanLab.AlmostPrimeSums.Decomp1544c.togashiUchiyama_theorem`, in `SolutionTogashiUchiyama1964`
  - Conditional: every large even `N` is `n + (N-n)` with `gcd(n,N) = 1`, `Ω(n) ≤ 3` and `Ω(N-n) ≤ 3`.
  - Hypotheses: `LowerSieveInput Ttwin ε` for every `ε > 0`, the paper's Lemma 4

Ported code, credited as in NOTICE:

- The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/togashiuchiyama1964, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-12-18-000104, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Akiyo Togashi, Saburô Uchiyama, "On the representation of large even integers as sums of two almost primes. I", https://hdl.handle.net/2115/56055

## tolev2009

**The ternary Goldbach problem with primes from arithmetic progressions: Tolev's Bombieri-Vinogradov type mean value theorem**

**Note.** The two compared theorems have the same statement.

- Palomar: PALOMAR-2026-11-16-000007
- Package: `GoldbachLeanTolev2009`, `subDir = "entries/tolev2009"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionTolev2009`

Compared theorems:

- `LeanLab.Tolev2009.Decomp83.published_assembly`, in `LeanLab.Tolev2009.Decomp83`
  - Tolev's theorem: a mean value estimate for ternary Goldbach with primes in three progressions, with Halupczok's singular series.
  - Hypotheses: none beyond ranges
- `LeanLab.Tolev2009.FinishAssembly1112.published_assembly_finished`, in `LeanLab.Tolev2009.FinishAssembly1112`
  - The same statement under a second proof name.
  - Hypotheses: none beyond ranges

Ported code, credited as in NOTICE:

- `LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0, by the PrimeNumberTheoremAnd contributors.
- `LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from `StrongPNT/MediumPNT.lean` of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.
- `Sinc.lean` and `Cauchy.lean` in `LeanLab/PNTPort/Perron/`: narrow ports from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0.

Cite:

```text
S. Hubbard, goldbach-lean, entries/tolev2009, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-11-16-000007, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- D. I. Tolev, "The ternary Goldbach problem with primes from arithmetic progressions", arXiv:0902.2669
- K. Halupczok, "On the ternary Goldbach problem with primes in independent arithmetic progressions", Acta Mathematica Hungarica 120, 2008, pages 315-349
- D. I. Tolev, "Arithmetic progressions of prime-almost-prime twins", doi:10.4064/aa-88-1-67-98

## wu2008

**Wu 2008 Lemma 2.2, Chen's double sieve inequality, with the range of the last sum repaired**

- Palomar: PALOMAR-2026-10-21-000002
- Package: `GoldbachLeanWu2008`, `subDir = "entries/wu2008"`
- Lean and Mathlib: v4.35.0-rc3
- Import: `public import SolutionWu2008`

Compared theorems:

- `GoldbachLean.Wu2008.WuReal.wu_admissible`, in `GoldbachLean.Wu2008.Real`
  - Wu's parameters `k1 = 100/1327`, `k2 = 100/824` satisfy the lemma's admissibility inequalities.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Wu2008.WuSum.lemma22_sum`, in `GoldbachLean.Wu2008.Sum`
  - Wu's Lemma 2.2: the weighted combination of the sifted counts `Y1` to `Y11` is at most four times the count of `a` in `A` with `Ω a ≤ 2`, plus a non-squarefree error, for a set `A` of integers below `N` coprime to `N`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Wu2008.WuSum.lemma22_wuA`, in `GoldbachLean.Wu2008.Err`
  - Lemma 2.2 for the set of `N - p`, with the error bounded by `4 N / (N^k1 - 1)`.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Li2024.Lemma31.li_admissible`, in `GoldbachLean.Li2024.Lemma31`
  - Li's parameters `100/1149` and `100/618` are admissible.
  - Hypotheses: none beyond ranges
- `GoldbachLean.Li2024.Lemma31.lemma31_repaired`, in `GoldbachLean.Li2024.Lemma31`
  - Li 2024 Lemma 3.1, repaired: the same inequality at Li's parameters.
  - Hypotheses: none beyond ranges

Cite:

```text
S. Hubbard, goldbach-lean, entries/wu2008, commit 359208f9f35697b6569cebd725b2141319261c36, Palomar PALOMAR-2026-10-21-000002, https://github.com/sthubbar/goldbach-lean, 2026.
```

And the paper formalized:

- Jie Wu, "Chen's double sieve, Goldbach's conjecture and the twin prime problem, 2", arXiv:0709.3764
- Runbo Li, "On Chen's theorem, Goldbach's conjecture and almost prime twins II", arXiv:2405.05727
