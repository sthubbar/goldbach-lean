# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that this entry needs: 55 files, those holding a
declaration the compared theorems use, taken from the lab tree of 2026-12-27, commit
d637225fda54118da623a05e837c37664d557926. Imports are reduced to the files kept. Riesel and Vaughan
1983, the theorem on eighteen primes. Binary Goldbach is open; nothing here claims it.

## Files shared with earlier entries

These files equal, up to import lines, the copies in the entry named, whose PORTING.md lists their changes
against the lab and their authors:

* `entries/bombierivinogradov1965`: `ChenExplicit/Assembly`, `ChenExplicit/Reductions`, `ChenExplicit/Statements`
* `entries/gallagher1975`: `ChenExplicit/Bridge`, `ChenExplicit/TwinCUpper`, `Ramare1995/Section9`, `Ramare1995/Theorem91`, `RieselVaughan1983/Assembly`, `RieselVaughan1983/Eq816`, `RieselVaughan1983/Euler23`, `RieselVaughan1983/Expand87`, `RieselVaughan1983/Final`, `RieselVaughan1983/GaussImprim`, `RieselVaughan1983/Lemma10Sum`, `RieselVaughan1983/Lemma10Xi`, `RieselVaughan1983/Lemma11Char`, `RieselVaughan1983/Lemma11Theta`, `RieselVaughan1983/Lemma12Delta`, `RieselVaughan1983/Lemma12Sum`, `RieselVaughan1983/Lemma13Max`, `RieselVaughan1983/Lemma13Red`, `RieselVaughan1983/Lemma14`, `RieselVaughan1983/Lemma14Num`, `RieselVaughan1983/Lemma15`, `RieselVaughan1983/Lemma7`, `RieselVaughan1983/Lemma8`, `RieselVaughan1983/Lemma9`, `RieselVaughan1983/Lemma9Calc`, `RieselVaughan1983/MuPhiSum`, `RieselVaughan1983/Numerics`, `RieselVaughan1983/OddSums`, `RieselVaughan1983/OddSumsApply`, `RieselVaughan1983/Page65`, `RieselVaughan1983/Reduction`, `RieselVaughan1983/Section6`, `RieselVaughan1983/Section9`, `RieselVaughan1983/Statements`, `Schnirelmann/Mann`, `Tao2012/SmallRange`, `Tao2012/Statements`, `Verifications/Statements`
* `entries/bordignonstarichkova2024grh`: `ChenExplicit/TwinCNumeric`
* `entries/akeno2026`: `Common/Goldbach`
* `entries/bhowmikgrimmelt2026`: `MinimalPartition/Basic`, `SchnirelmannConstant/Defs`
* `entries/alsetri2025`: `PNTPort/LargeSieve/Basic`, `PNTPort/LargeSieve/Dual`, `PNTPort/LargeSieve/Farey`

## Files new in this repository

Converted from the lab: the module header, the removal of `#print` lines, `private` dropped from
definitions that public statements use, and the changes listed below.

* `Common/ThetaWindowDusart`
* `RieselVaughan1983/Lemma13LS`
* `RieselVaughan1983/Lemma6Theta`
* `RieselVaughan1983/Section9LS`
* `RieselVaughan1983/Section9LS2`
* `RieselVaughan1983/Section9Lemma6`
* `RieselVaughan1983/Table230Small`

## Changes to new files

`Common/ThetaWindowDusart`: one theorem on prime gaps that this entry does not use is removed. No other
change beyond the conversion described above. The lab's certificate for T(99989), files `T230Gen`, is
not part of this entry, see the scope in formalization.yaml.

## Who wrote the code

AI agents wrote all lab Lean code. By the lab's commit history: Claude, Anthropic, wrote the files of
`RieselVaughan1983` kept here.
