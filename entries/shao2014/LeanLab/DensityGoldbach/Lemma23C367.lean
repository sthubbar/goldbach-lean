module

public import LeanLab.DensityGoldbach.Lemma23Check

/-!
P0038 Shao 2012, Lemma 2.3, kernel check for the size type (3, 6, 7), no native code.
AI-written Lean code, Claude, 2026-10-17, run 20261017T0102Z-30056, unit U-0123.
-/

@[expose] public section

namespace LeanLab.DensityGoldbach.L23

theorem check_367 : check 3 6 7 = true := by decide +kernel

end LeanLab.DensityGoldbach.L23
