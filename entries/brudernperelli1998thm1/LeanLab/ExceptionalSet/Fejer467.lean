module

public import LeanLab.ExceptionalSet.Decomp1539a

/-!
A finite Fejer argument for the auxiliary discrepancy split.
Source: P0082 page359, Lemma4. The paper omits the discrepancy proof.
These derived finite identities repair the power sum step of the formal split.
They do not supply the omitted discrepancy theorem.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

open Finset
open LeanLab.ExceptionalSet.U1539
namespace LeanLab.ExceptionalSet.Fejer467
set_option maxHeartbeats 400000

/-- P0082 page359 discrepancy auxiliary. Multiplication of exponential phases. -/
theorem phase_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end LeanLab.ExceptionalSet.Fejer467
