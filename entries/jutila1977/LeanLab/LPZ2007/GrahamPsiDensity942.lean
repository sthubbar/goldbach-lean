module

public import LeanLab.LPZ2007.GrahamSquarefreeDensity942

/-!
The Euler factors of the coprime squarefree density.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The product of one plus each prime divisor, defined before display 2.1
on page 2 of de la Bretèche, Dress and Tenenbaum. -/
noncomputable def grahamPsi (c : ℕ) : ℝ := ∏ p ∈ c.primeFactors, ((p : ℝ) + 1)

/-- The density in display 2.1 for a squarefree modulus is six over pi
squared times the modulus divided by its product of one plus each prime. -/
theorem graham_squarefree_coprime_density_eq {c : ℕ} (hc : Squarefree c) :
    grahamSquarefreeCoprimeDensity c = 6 * (c : ℝ) / (Real.pi ^ 2 * grahamPsi c) := by
  classical
  let _ : NeZero c := ⟨hc.ne_zero⟩
  let χ : DirichletCharacter ℂ c := 1
  let F (n : ℕ) : ℝ := if n.Coprime c then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  let P := ∏ p ∈ c.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)
  let R := ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹)
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hF : LSeries ((fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (μ n : ℂ))) 2 =
      ((↑(∑' n, F n)) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, F, LSeries.term]
    rw [LSeries.term_of_ne_zero hn, show (2 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast]
    by_cases h : n.Coprime c
    · have hu := (ZMod.isUnit_iff_coprime n c).mpr h
      simp only [F, ite_eq_left h]
      simp [χ, MulChar.one_apply hu]
    · have hu := mt ((ZMod.isUnit_iff_coprime n c).mp) h
      simp [χ, F, h, MulChar.map_nonunit _ hu]
  have heuler : LSeries (fun n : ℕ ↦ χ n) 2 = (P : ℂ) * ((Real.pi : ℂ) ^ 2 / 6) := by
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs]
    change DirichletCharacter.LFunctionTrivChar c 2 = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num), riemannZeta_two]
    congr 1
    simp only [P, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_neg]
    exact prod_congr rfl fun p _ ↦ by
      rw [show (2 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast]
  have hm := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  change LSeries (fun n : ℕ ↦ χ n) 2 *
    LSeries ((fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (μ n : ℂ))) 2 = 1 at hm
  rw [heuler, hF] at hm
  norm_cast at hm
  have ht : (c.totient : ℝ) = (c : ℝ) * R := by
    have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors c)
    push_cast at h
    exact h
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  have hψ : 0 < grahamPsi c := by
    exact prod_pos fun p _ ↦ by positivity
  have hprod : P * (c : ℝ) = R * grahamPsi c := by
    conv_lhs =>
      rw [← Nat.prod_primeFactors_of_squarefree hc, Nat.cast_prod]
    dsimp only [P, R, grahamPsi]
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp
    ring
  change (c.totient : ℝ) / c * (∑' n, F n) = _
  rw [ht, mul_div_cancel_left₀ _ hcR]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero) hψ.ne')).mpr
  calc
    R * (∑' n, F n) * (Real.pi ^ 2 * grahamPsi c) =
        R * grahamPsi c * ((∑' n, F n) * Real.pi ^ 2) := by ring
    _ = P * (c : ℝ) * ((∑' n, F n) * Real.pi ^ 2) := by rw [← hprod]
    _ = _ := by linear_combination (6 * (c : ℝ)) * hm

end LeanLab.LPZ2007.SplitDensity837
