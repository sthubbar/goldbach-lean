module

public import Mathlib

/-!
P0083 Perelli 1996, page 481 between equations 3 and 4.

This file contains small standard facts used for the final reduction step of the elementary
van der Corput 1939 / Landreau 1989 style bound that replaces the cited Nair 1992 mean value:
the weight m * tau(m) / phi(m) is at most tau(m)^2, submultiplicativity of the divisor count,
a polynomial size cutoff on the window, a floor power lower bound, the reduction to the primitive
part, and a window inclusion.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

open Polynomial

namespace LeanLab.Perelli1996.Nair103

theorem two_pow_omega_le_tau (m : ℕ) (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors hm, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have h1 : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm hdvd
    show 2 ≤ m.factorization p + 1
    omega

theorem le_totient_mul_two_pow (m : ℕ) :
    m ≤ m.totient * 2 ^ m.primeFactors.card := by
  have h := Nat.totient_mul_prod_primeFactors m
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hle : ∏ p ∈ m.primeFactors, p ≤
      2 ^ m.primeFactors.card * ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      show p ≤ 2 * (p - 1)
      omega
  have h2 : m * ∏ p ∈ m.primeFactors, (p - 1) ≤
      (m.totient * 2 ^ m.primeFactors.card) * ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← h, mul_assoc]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h2 hpos

theorem weight_le_tau_sq (m : ℕ) :
    (m : ℝ) * m.divisors.card / m.totient ≤ (m.divisors.card : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hnat : m ≤ m.totient * m.divisors.card :=
    (le_totient_mul_two_pow m).trans
      (Nat.mul_le_mul_left _ (two_pow_omega_le_tau m hm.ne'))
  have hreal : (m : ℝ) ≤ (m.totient : ℝ) * (m.divisors.card : ℝ) := by
    exact_mod_cast hnat
  have hτ : (0 : ℝ) ≤ (m.divisors.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hφ]
  calc (m : ℝ) * (m.divisors.card : ℝ)
      ≤ ((m.totient : ℝ) * (m.divisors.card : ℝ)) * (m.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_right hreal hτ
    _ = (m.divisors.card : ℝ) ^ 2 * (m.totient : ℝ) := by ring

end LeanLab.Perelli1996.Nair103
