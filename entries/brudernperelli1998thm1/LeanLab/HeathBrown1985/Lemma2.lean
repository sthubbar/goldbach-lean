module

public import Mathlib
public import LeanLab.HeathBrown1985.Elementary

/-!
P0096 Heath-Brown 1985, Lemma 2, 2.11, deduced from Lemma 1, 2.7, the bound 2.5 and the
divisor moments 2.2 with t = 2 and t = 3, following pages 50 to 52 of the paper.
The divisor moments are named inputs `DivMoment2` and `DivMoment3`.
AI-written Lean code, Claude, run 20261017T0003Z-10827. Checked only by the Lean kernel.
Ternary Goldbach is a theorem, Helfgott 2013; binary Goldbach is OPEN.
-/

@[expose] public section

noncomputable section
namespace LeanLab.HeathBrown1985

open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

attribute [local instance] Classical.propDecidable

/-! ### Divisor function facts -/

theorem sum_card_divisors_divisors_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := by
  calc ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ ∑ a ∈ m.divisors, (m.divisors.card : ℝ) := by
        apply sum_le_sum
        intro a ha
        have hdvd := Nat.dvd_of_mem_divisors ha
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq]

/-! ### Residue form of `δ₁` and the lifting `δ₁(x,k,Q) ≤ δ₁(x,jk,Q)` -/

/-! ### Averaging over multiples, page 51 -/

/-! ### Cauchy's inequality twice, 2.12 to 2.13 -/

/-! ### Expanding `δ₂`, 2.14 -/

/-! ### Re-indexing `n - m = k t`, page 51 -/

/-! ### The size bounds used on page 51 to 52 -/

/-! ### The bound for `S`, page 51 to 52 -/

/-! ### Lemma 2 in the main range -/

/-! ### The bounded range `2 ≤ x ≤ X0` -/

/-! ### Lemma 2 -/

end LeanLab.HeathBrown1985
