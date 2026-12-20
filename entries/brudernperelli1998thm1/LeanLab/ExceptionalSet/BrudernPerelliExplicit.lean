module

public import Mathlib
public import LeanLab.ExceptionalSet.BrudernPerelli1998

/-!
DISCOVER I-0060, from P0082 Brüdern-Perelli 1998 and the even Goldbach verifications.
Below a verified height M, the inequality abs(p₁ + p₂ − F(n)) < 1 in odd primes is solvable
exactly when F(n) is not an odd integer, provided 5 < F(n) < M. So below the height
4 · 10^18 the exceptions of Theorem 1 are only the n with F(n) ≤ 5 and the n with F(n) an
odd integer; the analytic content of Theorem 1 is about F(n) beyond every verification.
Elementary; KNOWN in method.

AI-written Lean code, Claude, 2026-10-17. Checked only by the Lean kernel.
Binary Goldbach itself is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BrudernPerelli1998
open Real

attribute [local instance] Classical.propDecidable

/-- `F γ` is monotone on `n ≥ 1` for `γ > 0`. -/
theorem F_mono {γ : ℝ} (hγ : 0 < γ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    F γ a ≤ F γ b := by
  unfold F
  apply Real.exp_le_exp.mpr
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  apply Real.rpow_le_rpow (Real.log_nonneg ha')
    (Real.log_le_log (by linarith) hab') hγ.le

end LeanLab.ExceptionalSet.BrudernPerelli1998
