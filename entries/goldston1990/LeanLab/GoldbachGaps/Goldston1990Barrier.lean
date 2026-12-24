module

public import Mathlib
public import LeanLab.GoldbachGaps.Goldston1990Main

/-!
# A barrier lemma for short windows

Ported from the lab file of the same name, only the lemma that is used.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990


/-- The barrier: once `J(N, K) ≥ c K N log N` and `K ≤ c log N`, the Theorem's sufficient
condition `J(N, K) < K² N` fails. -/
theorem barrier {J K N c L : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hJ : c * K * N * L ≤ J)
    (hKL : K ≤ c * L) : ¬ J < K ^ 2 * N := by
  intro h
  have : K * K * N ≤ c * L * K * N := by
    have := mul_le_mul_of_nonneg_right hKL (mul_nonneg hK hN)
    nlinarith
  nlinarith

end LeanLab.GoldbachGaps.Goldston1990
