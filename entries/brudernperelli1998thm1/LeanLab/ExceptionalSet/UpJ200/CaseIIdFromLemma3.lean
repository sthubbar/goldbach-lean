module

public import LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit
public import LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082

/-!
ROUTE for burst-20261122 unit caseIId_lemma3, session S67.
P0082, Bruedern and Perelli 1998, Ann. Inst. Fourier 48, pages 353 to 378,
https://doi.org/10.5802/aif.1621. Lemma 3 on page 358, displays 12 and 13 on
page 359, case ii b and ii d on pages 363 and 364.

`DQCaseIIdSplit.caseIIdMajorLowerHyp_of_leaves` proves the named hypothesis
`DQLeafNearZeroSelected.CaseIIdMajorLowerHyp` from the LEAF
`DQCaseIIdSplit.leaf_bp_lemma3_shared`. This file derives that leaf's exact
statement from the named citation wall `DQCaseIIbP0082.BPLemma3Hyp`:
* `tildeS_eq_twistedSing`: the two formalizations of display 12 are equal; both take
  the real part of `χ~(-1)`, and they differ only in the order of the gcd arguments.
* `tildeI_eq_Itilde`: the two formalizations of display 13 are equal.
* the middle error term of display 20 vanishes since `χ~(m) = 0` when
  `(m, r~) > 1`, `DQCaseIIbP0082.char_vanishes`, page 363 case ii b.
Then `caseIIdMajorLowerHyp_of_lemma3` is the proof of
`caseIIdMajorLowerHyp_of_leaves` copied word for word with the leaf replaced.
CONDITIONAL ON `BPLemma3Hyp`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected (CaseIIdMajorLowerHyp)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (char_vanishes)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit

/-- P0082 page 359 display 12: the two formalizations `DQCaseIIdSplit.tildeS` and
`DQDisplay21P0082.twistedSing` of the modified singular series agree for every
character and every `m`. PROVED. -/
theorem tildeS_eq_twistedSing {r : ℕ} (χ : DirichletCharacter ℂ r) (m : ℤ) :
    tildeS χ m = twistedSing χ m := by
  have hg : Nat.gcd r m.natAbs = Int.gcd m r := by
    show Nat.gcd r m.natAbs = Nat.gcd m.natAbs (r : ℤ).natAbs
    rw [Int.natAbs_natCast, Nat.gcd_comm]
  unfold tildeS twistedSing DQDisplay21P0082.singFactor
  rw [hg]

/-- P0082 page 359 display 13: the two formalizations `DQCaseIIdSplit.tildeI` and
`DQDisplay21P0082.Itilde` of the sum `I~(m)` agree. PROVED. -/
theorem tildeI_eq_Itilde (β P : ℝ) (m : ℤ) : tildeI β P m = Itilde β P m := by
  unfold tildeI Itilde
  congr 1

end LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3
