module

public import Mathlib

/-!
P0083, pages 483 and 484. Explicit finite exponential kernel bounds.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Kernel
open Finset Complex Real

noncomputable section

/-- The paper uses e x = exp 2 pi i x. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

/-- The kernel on M consecutive integers starting at a. -/
def T (a M : ℕ) (x : ℝ) : ℂ := ∑ n ∈ range M, e (((a + n : ℕ) : ℝ) * x)

end
end LeanLab.Perelli1996.Kernel
