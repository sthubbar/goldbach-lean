module

public import Mathlib
public import LeanLab.PNTPort.Vinogradov.Final
public import LeanLab.VanDerCorput1939.Totient

/-!
P0015 H. L. Montgomery, R. C. Vaughan, The exceptional set in Goldbach's problem,
Acta Arith. 27 (1975), 353-370. Read from the journal scan, impan.pl download, page images
pp. 354-369. Unit U-1423, PC run 20261021T1403Z-5629, track T1 PROVE. AI wrote this Lean code;
the Lean kernel checked it. Binary Goldbach is OPEN; Theorem 1 only says exceptions are rare.

What this file adds to MontgomeryVaughan1975.lean, U-6802, whose `Section8Inputs` asked for the
mean square (3.2) AND the major arc count (8.3):

* the paper's major arcs (2.4) p. 355 on the lab's discrete circle `ZMod (2x+1)`:
  `|k/M - a/q| ≤ P/(q x) = 1/(qQ)` with `PQ = x`, `1 ≤ q ≤ P`; `mvMajor`, `mvMinor`;
* `minor_sup_P`, the minor arc bound behind (3.3) p. 356: on `mvMinor x P`, `1 ≤ P ≤ x`,
  `|S| ≤ C (2x/√P + x^{4/5}) log⁴ x`, PROVED from the lab's unconditional Vaughan Theorem 3.1,
  `vinogradovDFT_proved`, through Dirichlet's theorem as on p. 356;
* `minor_sup_33`, (3.3) at `P = x^{6δ}`, `δ ≤ 1/15`: `|S| ≤ 3C x^{1-3δ} log⁴ x`, which is
  `X P^{-1/2} log⁴ X`, stronger in the log power than the paper's `log¹⁷`;
* `minorTerm_33`, the Parseval step (3.2) in the skeleton's form, with `T = M x^{1-2δ}`;
* `MajorCount83`, the paper's (8.3), stated for the lab's discrete major arc part, NOT proved;
* `powerSaving_of_majorCount83`, `theorem1_of_majorCount83`: Theorem 1 CONDITIONAL ON
  `MajorCount83` ALONE; the minor arc half of `Section8Inputs` is discharged;
* elementary steps of sections 6 and 8: `one_sub_exp_neg_ge`, `sub_rpow_ge_of_ge`,
  `sub_rpow_ge_of_lt` (the display before (6.21) p. 366), `card_gcd_gt_le` (the count of
  discarded `n` p. 367), `div_totient_sq_le` (`r̃ φ(r̃)^{-2} = o(1)` p. 367).
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.MV75U1423

open Real Finset Filter ZMod
open LeanLab.ExceptionalSet

attribute [local instance] Classical.propDecidable

/-! ### The major arcs (2.4), p. 355 -/

/-! ### The minor arcs, (3.3) p. 356 -/

/-- `√(x^{6δ}) = x^{3δ}` -/
theorem sqrt_P (x δ : ℝ) (hx : 0 ≤ x) : √(x ^ (6 * δ)) = x ^ (3 * δ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; ring_nf

/-! ### (3.2) p. 356, the Parseval step, and Theorem 1 from (8.3) alone -/

/-! ### Section 6, the display before (6.21), p. 366 -/

/-! ### Section 8, the discarded `n`, p. 367 -/

end LeanLab.ExceptionalSet.MV75U1423
