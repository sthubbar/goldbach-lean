module

public import Mathlib
public import LeanLab.HeathBrown1985.Statements

/-!
P0096 Heath-Brown 1985, elementary inputs for the deduction of Theorem 2 on page 52 to 53.
AI-written Lean code, Claude, run 20261017T0003Z-10827. Checked only by the Lean kernel.
-/

@[expose] public section

noncomputable section
namespace LeanLab.HeathBrown1985

open Real Finset
open scoped ArithmeticFunction.vonMangoldt

attribute [local instance] Classical.propDecidable

theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this

end LeanLab.HeathBrown1985
