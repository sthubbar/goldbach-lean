module

public import LeanLab.HelfgottMajor.PomeranceInt682

/-!
# Proof of the Pomerance 2011 entry

`LeanLab/HelfgottMajor/PomeranceInt682.lean` proves `pomerance_theorem_1_int`, Theorem 1 of
C. Pomerance, Remarks on the Pólya–Vinogradov inequality, Integers 11A (2011), Article A19,
page 3, for every closed interval of integers. It shifts the interval by a multiple of the
modulus and applies `PomeranceThm1_1122.pomerance_theorem_1`, the case of intervals of natural
numbers, which rests on the lab's proofs of Pomerance's Lemmas and Sections 3 and 4 under
`LeanLab/HelfgottMajor/PV*1122.lean`. There are no hypotheses beyond those of the theorem.
The Lean code was written by AI agents, see `PORTING.md`; it was checked by the Lean kernel.
-/
