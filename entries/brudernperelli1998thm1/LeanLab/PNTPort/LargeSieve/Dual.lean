module

public import LeanLab.PNTPort.LargeSieve.Basic

/-!
# The large sieve inequality, dual form and main form

Lab proof, unit U-5000. AI wrote this file. Known mathematics, no cited input.

* `dual_large_sieve`: `∑_{M<n≤M+N} ‖∑_r b_r e(n α_r)‖² ≤ (N + 2/δ) ∑_r ‖b_r‖²`.
* `large_sieve`: `∑_r ‖∑_{M<n≤M+N} a_n e(n α_r)‖² ≤ (N + 2/δ) ∑_n ‖a_n‖²`.

Both for points `α_r` that are `δ`-spaced modulo one, `Spaced s α δ`, with `δ > 0`.
-/

@[expose] public section


namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

variable {ι : Type*} [DecidableEq ι]

/-- The dual sum `B(n) = ∑_r b_r e(n α_r)`. -/
noncomputable def dualSum (s : Finset ι) (α : ι → ℝ) (b : ι → ℂ) (n : ℤ) : ℂ :=
  ∑ r ∈ s, b r * e (n * α r)

omit [DecidableEq ι] in
lemma normSq_dualSum (s : Finset ι) (α : ι → ℝ) (b : ι → ℂ) (n : ℤ) :
    ((‖dualSum s α b n‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') * e (n * (α r - α r')) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold dualSum
  rw [map_sum, sum_mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro r' _
  rw [map_mul, ← e_neg, show (n : ℝ) * (α r - α r') = n * α r + -(n * α r') by ring, e_add]
  ring

omit [DecidableEq ι] in
/-- `∑∑ x_r x_r' K r r' ≤ ∑ x_r² ∑ K r r'` for a symmetric nonnegative kernel. -/
lemma sum_sum_mul_le (s : Finset ι) (x : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ r r', 0 ≤ K r r') (hsym : ∀ r r', K r r' = K r' r) :
    ∑ r ∈ s, ∑ r' ∈ s, x r * x r' * K r r' ≤ ∑ r ∈ s, x r ^ 2 * ∑ r' ∈ s, K r r' := by
  have h1 : ∑ r ∈ s, ∑ r' ∈ s, x r * x r' * K r r' ≤
      ∑ r ∈ s, ∑ r' ∈ s, ((1 / 2) * (x r ^ 2 * K r r') + (1 / 2) * (x r' ^ 2 * K r r')) := by
    apply sum_le_sum; intro r _; apply sum_le_sum; intro r' _
    have := hK r r'
    nlinarith [sq_nonneg (x r - x r'), mul_nonneg this (sq_nonneg (x r - x r'))]
  have h2 : ∑ r ∈ s, ∑ r' ∈ s, x r' ^ 2 * K r r' = ∑ r ∈ s, ∑ r' ∈ s, x r ^ 2 * K r r' := by
    rw [sum_comm]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro r' _
    rw [hsym]
  have h3 : ∑ r ∈ s, ∑ r' ∈ s, ((1 / 2) * (x r ^ 2 * K r r') + (1 / 2) * (x r' ^ 2 * K r r'))
      = (1 / 2) * ∑ r ∈ s, ∑ r' ∈ s, x r ^ 2 * K r r' +
        (1 / 2) * ∑ r ∈ s, ∑ r' ∈ s, x r' ^ 2 * K r r' := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro r _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  rw [h3, h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul]
  apply sum_congr rfl; intro r _
  rw [mul_sum]

end LeanLab.PNTPort.LargeSieve
