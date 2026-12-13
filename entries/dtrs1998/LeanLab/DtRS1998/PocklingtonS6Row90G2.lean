module

public import LeanLab.DtRS1998.PocklingtonB7Lucas

/-!
ROUTE BURST session 6, DtRS1998 hard_prime. AI wrote this Lean code.
Binary Goldbach is OPEN.
P0037 Section 5.1 page 211, the finite primality certification paragraph,
and Table 1 page 213, row 10^90: kernel checked certificates for part of the
candidates listed in `PocklingtonB7Row90.hard`, through the sound checker
`PocklingtonB7.chainB2`: Pocklington 1914, Brillhart Lehmer Selfridge 1975
Theorems 4 and 5, and the combined N - 1 and N + 1 Lucas test of PocklingtonB7Lucas.
The factorizations of N - 1 and N + 1 were found outside Lean with PARI/GP and
GMP-ECM; only the kernel check counts. Kernel evaluation only, no extra trust.
-/

@[expose] public section


namespace LeanLab.DtRS1998.PocklingtonS6Row90G2

open PocklingtonB7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Certificate chains, group 2 of the hard candidates of row 10^90, P0037 Table 1 page 213. -/
def C : List (List Cert2) := [
  [(174967611523, 3, 0, [(2, 1), (3, 1), (11, 1), (31477, 1)], 0, 0, 0, 0, 0, []),
    (441475944376701552319, 3, 0, [(2, 1), (3, 3), (7, 1), (11, 1), (13, 1), (46679, 1), (174967611523, 1)], 0, 0, 0, 0, 0, []),
    (513783444221420620363397, 2, 0, [(2, 2), (7, 4), (61, 2), (39877, 1)], 0, 0, 0, 0, 0, []),
    (999999999999999999999999999999999999999999999999999999999999999999999999999999999999979159, 3, 0, [(2, 1), (3, 1), (607, 1), (441475944376701552319, 1), (513783444221420620363397, 1)], 0, 0, 0, 0, 0, [])],
  [(134213, 2, 0, [(2, 2), (13, 1), (29, 1)], 0, 0, 0, 0, 0, []),
    (4426881593, 3, 0, [(2, 3), (7, 1), (19, 1), (31, 1), (134213, 1)], 0, 0, 0, 0, 0, []),
    (67943, 5, 0, [(2, 1), (7, 1), (23, 1)], 0, 0, 0, 0, 0, []),
    (51364909, 2, 0, [(2, 2), (3, 3), (7, 1), (67943, 1)], 0, 0, 0, 0, 0, []),
    (3668749410646701199409, 3, 0, [(2, 4), (313, 1), (51364909, 1)], 0, 0, 0, 0, 0, []),
    (2685524568593385277967389, 6, 0, [(2, 2), (3, 1), (61, 1), (3668749410646701199409, 1)], 0, 0, 0, 0, 0, []),
    (79589, 2, 0, [(2, 2), (101, 1)], 0, 0, 0, 0, 0, []),
    (981193848667, 3, 0, [(2, 1), (3, 1), (433, 1), (4421, 1)], 0, 0, 0, 0, 0, []),
    (3407476678925455794143, 5, 0, [(2, 1), (21817, 1), (79589, 1), (981193848667, 1)], 0, 0, 0, 0, 0, []),
    (170373833946272789707151, 7, 0, [(2, 1), (5, 2), (3407476678925455794143, 1)], 0, 0, 0, 0, 0, []),
    (350151966694109942547768260772361896894412522907579, 2, 0, [(2, 1), (1039, 1), (170373833946272789707151, 1)], 0, 0, 0, 0, 0, []),
    (999999999999999999999999999999999999999999999999999999999999999999999999999999999999980191, 6, 0, [(2, 1), (3, 2), (5, 1), (31, 1), (73, 1)], 26, 19, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999980172, 105263157894736842105263157894736842105263157894736842105263157894736842105263157894734757, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999980191, [(2, 5), (7507, 1), (4426881593, 1), (2685524568593385277967389, 1), (350151966694109942547768260772361896894412522907579, 1)])]]

/-- P0037 Section 5.1 page 211, row 10^90: these hard candidates are prime,
checked by the kernel. -/
theorem primes : ∀ q ∈ C.map lastP2, q.Prime :=
  primes_of_chains2 C _ rfl (by decide +kernel)


end LeanLab.DtRS1998.PocklingtonS6Row90G2
