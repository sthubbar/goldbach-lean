module

public import LeanLab.Perelli1996.Definitions88
public import LeanLab.Perelli1996.Kernel

/-!
P0083 Perelli 1996, page 480. Unchanged definitions moved from Decomp88.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Decomp88
open Finset Real Polynomial MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

/-- The prime sum S on page 480, with integer cutoff M. -/
def primeSum (M : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (M + 1), (Λ n : ℂ) * Kernel.e ((n : ℝ) * α)

/-- The primary major arcs modulo one, page 480, radius L to the B over N. -/
def majorArcs (N B : ℝ) : Set ℝ :=
  {α | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
    ∃ a : ℤ, Nat.Coprime a.natAbs q ∧ |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}

/-- The primary minor arcs on the unit interval, page 480. -/
def minorArcs (N B : ℝ) : Set ℝ := Set.Icc 0 1 \ majorArcs N B

/-- The exact remainder after subtracting the principal kernel in equation 15. -/
def characterRemainder (M q : ℕ) (a : ℤ) (η : ℝ) : ℂ :=
  primeSum M ((a : ℝ) / q + η) -
    ((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ) * Kernel.T 0 (M + 1) η

end
end LeanLab.Perelli1996.Decomp88
