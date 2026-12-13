module

public import LeanLab.ExceptionalSet.UpJ200.Decomp539a

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp509a
open Real Finset Filter Topology MeasureTheory
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE R1 majorArcs)



/-- P0082 page368 displays33 to35, derived error margin.
The free width E to minus five twelfths and height E to two thirds
leave enough decay for the two logarithms in both error terms. -/
theorem shifted_error_budget (X E B : ℝ) (N : ℕ)
    (hE : 1 ≤ E) (hB : 0 ≤ B)
    (hlog : Real.log X ^ 2 ≤ E ^ (1 / 12 : ℝ)) :
    2 * N * (8 * (Real.log 4 * X * Real.log X) /
      (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ))) ^ 2 +
      (B * N * E ^ (-(5 / 12 : ℝ))) * (Real.log 4 * X * Real.log X) ^ 2 ≤
        (128 * Real.log 4 ^ 2 / Real.pi ^ 4 + B * Real.log 4 ^ 2) *
          N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have ht : (E ^ (-(5 / 12 : ℝ)) * E ^ (2 / 3 : ℝ)) ^ 2 = E ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hE0, ← Real.rpow_mul_natCast hE0.le]
    norm_num
  have htail : (8 * (Real.log 4 * X * Real.log X) /
      (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ))) ^ 2 =
      (64 * Real.log 4 ^ 2 / Real.pi ^ 4) * X ^ 2 * Real.log X ^ 2 *
        E ^ (-(1 / 2 : ℝ)) := by
    conv_rhs => rw [Real.rpow_neg hE0.le]
    rw [div_pow]
    have hd : (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ)) ^ 2 =
        Real.pi ^ 4 * E ^ (1 / 2 : ℝ) := by
      calc _ = Real.pi ^ 4 * (E ^ (-(5 / 12 : ℝ)) * E ^ (2 / 3 : ℝ)) ^ 2 := by ring
           _ = _ := by rw [ht]
    rw [hd]
    ring
  have hp (a : ℝ) :
      Real.log X ^ 2 * E ^ a ≤ E ^ (a + 1 / 12) := by
    calc _ ≤ E ^ (1 / 12 : ℝ) * E ^ a :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_pos_of_pos hE0 _).le
         _ = _ := by rw [← Real.rpow_add hE0]; congr 1; ring
  have htlog : Real.log X ^ 2 * E ^ (-(1 / 2 : ℝ)) ≤ E ^ (-(1 / 3 : ℝ)) := by
    refine (hp (-(1 / 2 : ℝ))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hE (by norm_num)
  have hblog : Real.log X ^ 2 * E ^ (-(5 / 12 : ℝ)) ≤ E ^ (-(1 / 3 : ℝ)) := by
    convert hp (-(5 / 12 : ℝ)) using 1 <;> norm_num
  rw [htail]
  calc
    _ = (128 * Real.log 4 ^ 2 / Real.pi ^ 4) * N * X ^ 2 *
          (Real.log X ^ 2 * E ^ (-(1 / 2 : ℝ))) +
        (B * Real.log 4 ^ 2) * N * X ^ 2 *
          (Real.log X ^ 2 * E ^ (-(5 / 12 : ℝ))) := by ring
    _ ≤ (128 * Real.log 4 ^ 2 / Real.pi ^ 4) * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) +
        (B * Real.log 4 ^ 2) * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left htlog (by positivity)
      · exact mul_le_mul_of_nonneg_left hblog (by positivity)
    _ = _ := by ring




end LeanLab.ExceptionalSet.UpJ200.Decomp509a
