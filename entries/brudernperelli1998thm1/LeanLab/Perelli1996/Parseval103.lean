module

public import LeanLab.Perelli1996.Definitions88
public import LeanLab.Perelli1996.Kernel

/-!
P0083 Perelli 1996, page 481 equation 5.
Finite Fourier expansion before the Weyl and Farey estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Parseval103
open Finset Real Polynomial MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- Conjugation reverses the phase of the exponential kernel. -/
theorem conj_e (x : ℝ) : conj (Kernel.e x) = Kernel.e (-x) := by
  unfold Kernel.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Addition of phases multiplies their exponential kernels. -/
theorem e_add (x y : ℝ) : Kernel.e (x + y) = Kernel.e x * Kernel.e y := by
  unfold Kernel.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end
end LeanLab.Perelli1996.Parseval103
