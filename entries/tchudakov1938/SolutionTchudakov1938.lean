module

public import LeanLab.Tchudakov1938.Main

/-!
# Proof of the Tchudakov 1938 entry

`LeanLab/Tchudakov1938/Main.lean` proves `theorem1`, inequality (1) on page 26 of
N. G. Tchudakov (Chudakov), On the density of the set of even numbers which are not
representable as a sum of two odd primes, Izv. Akad. Nauk SSSR Ser. Mat. 2:1 (1938), 25-40:
for every `M > 0`, `ν(x) < C_M x / (log x)^M` for every natural `x ≥ 2`. `Deduction.lean` bounds
`ν(x)` by the lab's exceptional set count `E(x)`, since an even `n ≥ 6` that is a sum of two
primes is a sum of two odd primes, and `PNTPort.PsiChi.goldbach_logPowerSaving` bounds `E(x)`
by Heath-Brown's 1985 route from the Siegel-Walfisz theorem, not by Tchudakov's circle method
text. There are no hypotheses. The Lean code was written by AI agents, see `PORTING.md`; it was
checked by the Lean kernel.
-/
