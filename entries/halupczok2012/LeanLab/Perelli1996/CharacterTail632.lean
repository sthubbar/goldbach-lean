module

public import LeanLab.Perelli1996.TotientRatio320

/-!
Perelli 1996, page 480 and page 485 equations 23 and 24.
Elementary bad character energy absorption using the existing totient ratio.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Decomp88
open Real
/-- Page 485 equations 23 and 24. The totient prefactor has one inverse modulus. -/
theorem bad_character_totient_factor (q : ℕ) (hq : 0 < q) (L : ℝ)
    (hL : 1 ≤ L) (hlogq : Real.log q ≤ L) :
    (q : ℝ) / (q.totient : ℝ) ^ 2 ≤ 16 * L ^ 2 / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : (q : ℝ) / q.totient ≤ 4 * L :=
    (TotientRatio320.ratio_le_log q hq).trans (by linarith)
  have hs := pow_le_pow_left₀ (div_nonneg hq0.le hφ.le) hr 2
  calc
    _ = ((q : ℝ) / q.totient) ^ 2 / q := by field_simp
    _ ≤ (4 * L) ^ 2 / q := div_le_div_of_nonneg_right hs hq0.le
    _ = _ := by ring

end LeanLab.Perelli1996.Decomp88
