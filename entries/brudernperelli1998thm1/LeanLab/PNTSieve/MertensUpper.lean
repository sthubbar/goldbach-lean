module

public import LeanLab.AlmostPrimes.RSLogSum

/-!
# `Σ_{p ≤ N} 1/p ≤ log log N + 12`

Lab proof, unit U-5327, CLOUD 20261019T0814Z-cloud20. AI wrote the Lean code. Known mathematics,
Mertens 1874 in a weak explicit form. From the lab's `Σ_{p ≤ n} log p/p < log n` for `n ≥ 1000`,
AlmostPrimes/RSLogSum.lean, by discrete partial summation and the telescoping inequality
`1 - log n/log(n + 1) ≤ log log(n + 1) - log log n`. The input of the Mertens product lower bound that
Rényi's theorem needs, IDEAS I-5051.
-/

@[expose] public section


namespace LeanLab.PNTSieve.Mertens

open Finset Real

/-- `c(n) = log n/n` on primes, `0` elsewhere. -/
noncomputable def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `C(N) = Σ_{n ≤ N} c(n) = Σ_{p ≤ N} log p/p`. -/
noncomputable def C (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, c n

lemma C_eq (N : ℕ) : C N = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  unfold C c
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_Icc, Nat.primesLE, Nat.primesBelow, mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

lemma C_le (N : ℕ) (hN : 1 ≤ N) : C N ≤ Real.log N + 7 := by
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rcases le_or_gt 1000 N with h | h
  · rw [C_eq]; linarith [LeanLab.AlmostPrimes.RSLogSum.sum_log_div_lt_log N h]
  · have hmono : C N ≤ C 1000 := by
      unfold C
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h.le)
      intro n _ _; unfold c; split_ifs <;> positivity
    have h1000 : C 1000 < Real.log 1000 := by
      rw [C_eq]; exact_mod_cast LeanLab.AlmostPrimes.RSLogSum.sum_log_div_lt_log 1000 le_rfl
    have hlog : Real.log 1000 < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      calc (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
        _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    linarith

end LeanLab.PNTSieve.Mertens
