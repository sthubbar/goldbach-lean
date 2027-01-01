module

public import LeanLab.LPZ2007.GrahamDefectSampling942

/-!
Reciprocal square root divisor weights in the complementary errors.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The product of one plus the inverse square root of each prime factor.
It is bounded by the weight r used in displays 2.1 and 2.8. -/
noncomputable def grahamSqrtWeight (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)

/-- A finite inverse square root sum is at most twice the square root
of its upper endpoint. This estimates the error sums in display 2.8. -/
theorem graham_inv_sqrt_sum (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (Real.sqrt (n : ℝ))⁻¹) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hs : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiff :
        (Real.sqrt ((N : ℝ) + 1))⁻¹ ≤
          2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) := by
      rw [← one_div, div_le_iff₀ hs]
      have hl := Real.sqrt_le_sqrt (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith)
      nlinarith [Real.sq_sqrt hn, Real.sq_sqrt (show 0 ≤ (N : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ))]
    have hsplit : Ioc 0 (N + 1) = insert (N + 1) (Ioc 0 N) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp), Nat.cast_succ]
    linarith

/-- The prime product expands as a reciprocal square root sum over the
squarefree divisors. For a squarefree argument it is the full divisor
sum used in the error bound of display 2.8. -/
theorem graham_sqrt_weight_sum {n : ℕ} (hn : n ≠ 0) :
    grahamSqrtWeight n =
      ∑ d ∈ n.divisors.filter Squarefree, (Real.sqrt (d : ℝ))⁻¹ := by
  classical
  rw [grahamSqrtWeight, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  simp_rw [add_comm (1 : ℝ)]
  rw [prod_add_one]
  apply sum_congr rfl
  intro t _
  rw [t.prod_val, Function.id_def, Nat.cast_prod, Real.sqrt_prod, prod_inv_distrib]
  exact fun p _ ↦ Nat.cast_nonneg p

/-- The prime product is submultiplicative because repeated primes
contribute only once. This controls the shared-divisor factor in the
error sum of display 2.8. -/
theorem graham_sqrt_weight_mul_le {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    grahamSqrtWeight (d * e) ≤ grahamSqrtWeight d * grahamSqrtWeight e := by
  rw [grahamSqrtWeight, grahamSqrtWeight, grahamSqrtWeight, Nat.primeFactors_mul hd he,
    ← prod_union_inter]
  refine le_mul_of_one_le_right (prod_nonneg fun _ _ ↦ by positivity) ?_
  exact one_le_prod₀ fun p _ ↦ le_add_of_nonneg_right (by positivity)

/-- The reciprocal square root sum of the prime product is at most
an absolute constant times the square root of the upper endpoint.
This is the mean value used to sum the errors in display 2.8. -/
theorem graham_sqrt_weight_average :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ n ∈ Ioc 0 N, grahamSqrtWeight n / Real.sqrt (n : ℝ)) ≤
        C * Real.sqrt (N : ℝ) := by
  classical
  let Z := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hz : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 / 2 : ℝ)))
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 * Z + 1, by linarith, ?_⟩
  intro N
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, (Real.sqrt (d : ℝ))⁻¹) / Real.sqrt (n : ℝ) := by
      apply sum_le_sum
      intro n hn
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [graham_sqrt_weight_sum (mem_Ioc.mp hn).1.ne']
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = ∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N / d),
        (Real.sqrt (d : ℝ))⁻¹ / Real.sqrt ((d : ℝ) * a) := by
      rw [graham_hyperbolic_sum]
      apply sum_congr rfl
      intro n hn
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹ * ∑ a ∈ Ioc 0 (N / d), (Real.sqrt (a : ℝ))⁻¹ := by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [Real.sqrt_mul (Nat.cast_nonneg d), div_eq_mul_inv, mul_inv, ← mul_assoc,
        ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    _ ≤ ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹ * (2 * Real.sqrt ((N : ℝ) / d)) := by
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left
        ((graham_inv_sqrt_sum (N / d)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt Nat.cast_div_le) (by norm_num))) (by positivity)
    _ = (2 * Real.sqrt (N : ℝ)) * ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      simp only [Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
      rw [
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdR, Real.rpow_one, mul_inv]
      ring
    _ ≤ _ := by
      have hsum : (∑ d ∈ Ioc 0 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤ Z :=
        hz.sum_le_tsum _ (fun _ _ ↦ by positivity)
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * Real.sqrt (N : ℝ) by positivity)
      nlinarith [Real.sqrt_nonneg (N : ℝ)]

end LeanLab.LPZ2007.SplitDensity837
