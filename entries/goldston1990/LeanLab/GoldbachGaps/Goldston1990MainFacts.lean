module

public import LeanLab.GoldbachGaps.Goldston1990Main

/-!
# Elementary facts on the range of K and on R

Three lemmas from the lab file Goldston1990Main.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990
open Real Chebyshev Finset Filter

theorem log_cube_ge_one {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N ^ 3 := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : 1 ≤ Real.log N := by
    have := Real.log_le_log (by norm_num) h3
    have h3e : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  nlinarith [pow_le_pow_left₀ zero_le_one this 3]

theorem K_le_N {N K : ℕ} (hN : 3 ≤ N) (hK : (K : ℝ) ≤ N / Real.log N ^ 3) : K ≤ N := by
  have h1 := log_cube_ge_one hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : (N : ℝ) / Real.log N ^ 3 ≤ N := div_le_self hN0 h1
  exact_mod_cast le_trans hK this

theorem Rg_nonneg (m : ℕ) : 0 ≤ Rg m := by
  unfold Rg
  apply Finset.sum_nonneg
  intro p _
  split_ifs with h
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

end LeanLab.GoldbachGaps.Goldston1990
