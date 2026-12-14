module

public import LeanLab.BHP1997.Route512TotientMean
public import LeanLab.PNTSieve.BrunTitchmarsh
public import LeanLab.Perelli1996.Decomp582a
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
Perelli and Pintz 1993, https://doi.org/10.1112/jlms/s2-47.1.41.
Pages 43 to 48 give the written proof. AI wrote the Lean code.
Goldbach is open. Analytic leaves stay OPEN.
-/

@[expose] public section

namespace LeanLab.Languasco2004.Decomp279b
open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 43: e of alpha. -/
def phase (α : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
private lemma phase_add (x y : ℝ) : phase x * phase y = phase (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Step 1: the telescoping product and its finite lower bound -/

/-! ## Step 2: the local factor for even `n` -/

/-! ## Step 3: counting the h whose two von Mangoldt factors are both nonzero -/

/-! ## Step 4: the weighted count is small for a non Goldbach integer -/

/-! ## Step 5: the pairs set is large -/

/-! ## Step 6: the elementary size comparison -/

end
end LeanLab.Languasco2004.Decomp279b
