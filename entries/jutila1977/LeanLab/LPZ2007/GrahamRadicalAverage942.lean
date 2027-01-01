module

public import LeanLab.LPZ2007.GrahamDefectMass942
public import Mathlib.RingTheory.Radical.NatInt

/-!
Summability of the radical factor from the squarefree main term.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset UniqueFactorizationMonoid

/-- The square of the number of squarefree radical divisors divided by
the radical is the product of four over each prime factor. This is the
cofactor weight in the main term of display 2.9. -/
theorem graham_radical_divisor_factor (a : ℕ) :
    ((radical a).divisors.card : ℝ) ^ 2 / (↑(radical a : ℕ) : ℝ) =
      ∏ p ∈ a.primeFactors, (4 / (p : ℝ)) := by
  let R : ℕ := radical a
  have hsf : Squarefree R := squarefree_radical
  have hcard : R.divisors.card = 2 ^ a.primeFactors.card := by
    rw [card_eq_sum_ones, ← Nat.divisors_filter_squarefree_of_squarefree hsf,
      Nat.sum_divisors_filter_squarefree hsf.ne_zero, Nat.factors_eq, ← card_eq_sum_ones,
      card_powerset]
    change 2 ^ R.primeFactors.card = _
    rw [Nat.primeFactors_radical]
  have hR : (R : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.radical_eq_prod_primeFactors]
  change ((R.divisors.card : ℝ) ^ 2) / (R : ℝ) = _
  have hx : ((R.divisors.card : ℝ) ^ 2) = ∏ _p ∈ a.primeFactors, (4 : ℝ) := by
    rw [hcard, prod_const]
    push_cast
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hx, hR, prod_div_distrib]

/-- The cofactor weight of the squarefree main term has a bounded
reciprocal sum. This permits the summation over cofactors in display
2.9 on page 4. -/
theorem graham_radical_divisor_average (N : ℕ) :
    (∑ a ∈ Ioc 0 N, ((radical a).divisors.card : ℝ) ^ 2 /
        (↑(radical a : ℕ) : ℝ) / (a : ℝ)) ≤ (Real.exp (Real.pi ^ 2 / 3)) ^ 6 := by
  let s := (Ioc 0 N).biUnion Nat.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : Nat.Prime p := by
    obtain ⟨n, _, hnp⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hnp
  simp_rw [graham_radical_divisor_factor]
  refine (graham_prime_weight_euler N (fun p ↦ 4 / (p : ℝ)) (by intro p; positivity)).trans ?_
  change (∏ p ∈ s, (1 + (4 / (p : ℝ)) / ((p : ℝ) - 1))) ≤ _
  calc
    _ ≤ ∏ p ∈ s, (1 + ((p : ℝ) ^ 2 - 1)⁻¹) ^ (6 : ℕ) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
        exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
      · intro p hp
        have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
        have ha : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        have hb : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
        have hdiv : 4 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 / ((p : ℝ) ^ 2 - 1) := by
          rw [div_le_div_iff₀ ha hb]
          nlinarith
        rw [div_div]
        refine (add_le_add le_rfl hdiv).trans ?_
        simpa only [Nat.cast_ofNat, div_eq_mul_inv] using
          one_add_mul_le_pow (show (-2 : ℝ) ≤ ((p : ℝ) ^ 2 - 1)⁻¹ from
            (by norm_num : (-2 : ℝ) ≤ 0).trans (inv_nonneg.mpr hb.le)) 6
    _ ≤ _ := by
      rw [prod_pow]
      refine pow_le_pow_left₀ (prod_nonneg fun p hp ↦ ?_) (graham_prime_factor_budget s hs) 6
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
      exact add_nonneg zero_le_one (inv_nonneg.mpr (by nlinarith))

end LeanLab.LPZ2007.SplitDensity837
