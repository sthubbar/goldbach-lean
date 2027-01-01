module

public import Mathlib

/-!
lab proof, AI wrote this file, known mathematics, no cited input
-/

@[expose] public section

namespace LeanLab.PNTPort.BV

open Finset Real ArithmeticFunction

theorem log_rpow_le_rpow (a ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    Real.log x ^ a ≤ K * x ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨Real.log 2 ^ a, Real.rpow_pos_of_pos hl2 a, fun x hx => ?_⟩
    have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h1 : Real.log x ^ a ≤ Real.log 2 ^ a :=
      Real.rpow_le_rpow_of_nonpos hl2 hlx ha
    have h2 : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    have h3 : 0 < Real.log 2 ^ a := Real.rpow_pos_of_pos hl2 a
    nlinarith
  · have hεa : 0 < ε / a := div_pos hε ha
    refine ⟨1 / (ε / a) ^ a, by positivity, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h1 : Real.log x ≤ x ^ (ε / a) / (ε / a) := Real.log_le_rpow_div hx0 hεa
    have h2 : Real.log x ^ a ≤ (x ^ (ε / a) / (ε / a)) ^ a :=
      Real.rpow_le_rpow hlog0 h1 ha.le
    rw [Real.div_rpow (by positivity) hεa.le, ← Real.rpow_mul hx0,
      div_mul_cancel₀ ε ha.ne'] at h2
    calc Real.log x ^ a ≤ x ^ ε / (ε / a) ^ a := h2
      _ = 1 / (ε / a) ^ a * x ^ ε := by ring

theorem log_rpow_le_sqrt (a : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    Real.log x ^ a ≤ K * Real.sqrt x := by
  obtain ⟨K, hK, h⟩ := log_rpow_le_rpow a (1 / 2) (by norm_num)
  refine ⟨K, hK, fun x hx => ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h x hx

lemma rpow_le_mul_exp (B c : ℝ) (hB : 0 < B) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
    t ^ B ≤ K * Real.exp (c * t) := by
  set n := ⌈B⌉₊
  refine ⟨1 + n.factorial / c ^ n, by positivity, fun t ht => ?_⟩
  have hexp1 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ 1 + n.factorial / c ^ n := by
    have : 0 ≤ (n.factorial : ℝ) / c ^ n := by positivity
    linarith
  rcases le_or_gt t 1 with ht1 | ht1
  · have : t ^ B ≤ 1 := Real.rpow_le_one ht ht1 hB.le
    nlinarith
  · have h1 : t ^ B ≤ t ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil B)
    rw [Real.rpow_natCast] at h1
    have h2 := Real.pow_div_factorial_le_exp (c * t) (by positivity) n
    have hcn : 0 < c ^ n := by positivity
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h3 : t ^ n ≤ n.factorial / c ^ n * Real.exp (c * t) := by
      rw [mul_pow, div_le_iff₀ hf] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hcn]
      nlinarith
    have : 0 ≤ Real.exp (c * t) := (Real.exp_pos _).le
    nlinarith

theorem exp_neg_sqrt_log_le (c : ℝ) (hc : 0 < c) (A : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ K / Real.log x ^ A := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt A 0 with hA | hA
  · refine ⟨Real.log 2 ^ A, Real.rpow_pos_of_pos hl2 A, fun x hx => ?_⟩
    have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hpos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    have h1 : Real.log x ^ A ≤ Real.log 2 ^ A := Real.rpow_le_rpow_of_nonpos hl2 hlx hA
    have h2 : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    rw [le_div_iff₀ hpos]
    nlinarith [Real.exp_pos (-c * Real.sqrt (Real.log x))]
  · obtain ⟨K, hK, h⟩ := rpow_le_mul_exp (2 * A) c (by linarith) hc
    refine ⟨K, hK, fun x hx => ?_⟩
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    set t := Real.sqrt (Real.log x) with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr hlx
    have hL : Real.log x ^ A = t ^ (2 * A) := by
      rw [Real.rpow_mul ht0.le, ht, Real.rpow_two, Real.sq_sqrt hlx.le]
    rw [hL, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    have h1 := h t ht0.le
    have h2 : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-c * t) := Real.exp_pos _
    nlinarith

/-! ### The sum of `1 / φ(m)` -/

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

end LeanLab.PNTPort.BV
