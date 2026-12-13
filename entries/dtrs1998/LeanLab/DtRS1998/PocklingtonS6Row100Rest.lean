module

public import Mathlib
public import LeanLab.DtRS1998.PocklingtonB7Lucas
public import LeanLab.DtRS1998.PocklingtonS6Row100P2G0
public import LeanLab.DtRS1998.PocklingtonS6Row100P2G1
public import LeanLab.DtRS1998.PocklingtonS6Row100Rest2

/-!
ROUTE BURST session 6, DtRS1998 hard_prime. AI wrote this Lean code.
Binary Goldbach is OPEN.
-/

@[expose] public section


namespace LeanLab.DtRS1998.PocklingtonS6Row100Rest

/-- The hard candidates of row 10^100 still without a kernel certificate. -/
def rest : List ℕ := [9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999959087, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999960001, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999960031, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999961133, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999965357, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971621, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999973873, 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982229]

open PocklingtonB7

/-- Every rest candidate of row 10^100 is in a p2 certificate group or in the rest list of PocklingtonS6Row100Rest2. -/
theorem rest_cover : ∀ q ∈ rest, q ∈ PocklingtonS6Row100P2G0.C.map lastP2 ∨ q ∈ PocklingtonS6Row100P2G1.C.map lastP2 ∨ q ∈ PocklingtonS6Row100Rest2.rest := by
  decide +kernel

/-- P0037 Section 5.1 page 211, the finite primality certification
paragraph, and Table 1 page 213, row 10^100. Proved in route burst session 6 p2 from
the kernel checked groups PocklingtonS6Row100P2G0, PocklingtonS6Row100P2G1, CONDITIONAL ON the LEAF PocklingtonS6Row100Rest2.rest_prime. -/
theorem rest_prime : ∀ q ∈ rest, q.Prime := by
  intro q hq
  rcases rest_cover q hq with h | h | h
  · exact PocklingtonS6Row100P2G0.primes q h
  · exact PocklingtonS6Row100P2G1.primes q h
  · exact PocklingtonS6Row100Rest2.rest_prime q h


end LeanLab.DtRS1998.PocklingtonS6Row100Rest
