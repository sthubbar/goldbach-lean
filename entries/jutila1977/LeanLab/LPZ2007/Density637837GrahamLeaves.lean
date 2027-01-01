module

public import Mathlib
public import LeanLab.LPZ2007.Density637837GrahamArithmetic
public import LeanLab.LPZ2007.GrahamSharpSmall942
public import LeanLab.LPZ2007.GrahamSharpLarge942
public import LeanLab.LPZ2007.GrahamCoprime939

/-!
The steps of `SplitDensity837.graham_sieve_energy` in `SPLIT_Density637_837.lean`.
Dress, Iwaniec and Tenenbaum 1983, and Graham 1978.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped BigOperators

/-- Dress, Iwaniec and Tenenbaum 1983, second moment of
the sharp Moebius divisor cutoff. Step 1 of graham_sieve_energy: controls
the small-gap regime z2 < exp 1 * z1 via a finite logarithmic convex
combination of sharp cutoffs. -/
theorem mobius_cutoff_energy_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ m : ℕ,
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
          (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := graham_sharp_energy_small_product
  obtain ⟨C₂, hC₂, hlarge⟩ := graham_sharp_energy_large_product
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro t ht m
  by_cases h : t ^ 2 ≤ m
  · exact (hsmall t ht m h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · exact (hlarge t m ht (le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

/-- Graham 1978 Theorem, Section 4 pages 90 to 93.
Step 3 of graham_sieve_energy: bilinear asymptotic for truncated logarithmic
Moebius divisor sums when z2 <= m < z1 * z2, proved by divisor switching
with von Mangoldt cancellation. -/
theorem graham_bilinear_large_prod_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  obtain ⟨C, hC, h⟩ := graham_log_bilinear_uniform_t939
  exact ⟨C, hC, fun z₁ z₂ hz₁ hz₁₂ m hm _ => h m z₁ z₂ hz₁.le hz₁₂ (hz₁₂.trans hm)⟩

/-- From `graham_bilinear_large_prod_t348`. The floor expansion
and an admissible large-product comparison give the direct-range result.
Graham 1978, Section 3 pages 89 to 90. -/
theorem graham_bilinear_small_prod_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z1 * z2 ≤ (m : ℝ) →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  exact graham_small_prod_of_large graham_bilinear_large_prod_t348

end LeanLab.LPZ2007.SplitDensity837
