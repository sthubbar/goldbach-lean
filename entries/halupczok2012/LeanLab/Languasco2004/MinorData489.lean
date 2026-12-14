module

public import LeanLab.Languasco2004.Decomp279b

/-!
Identical sealed minor data moved from Decomp413a to avoid an import cycle.
PP1993 pages 43 and 44. AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Languasco2004.Decomp413a
open Finset Real MeasureTheory Decomp279b
noncomputable section

/-- Page 44 display 3: distance to the nearest integer, with the value H
at a kernel pole. This explicit value prevents inverse zero from losing a pole. -/
def kernel (H x : ℝ) : ℝ :=
  if x = (round x : ℤ) then H else min H (|x - (round x : ℤ)|⁻¹)

end
end LeanLab.Languasco2004.Decomp413a
