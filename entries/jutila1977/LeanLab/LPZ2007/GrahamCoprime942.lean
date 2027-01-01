module

public import LeanLab.LPZ2007.GrahamConvolution942
public import LeanLab.LPZ2007.GrahamFactored942
public import LeanLab.LPZ2007.GrahamMobiusLaplace942

/-!
Coprime reciprocal Möbius sums in the totient diagonalization.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The reciprocal Möbius sum restricted to integers coprime to r is the
convolution of the unrestricted sum with the reciprocal weights supported
on the primes dividing r. This is the coprime factor of the sharp cutoff
diagonal, compare de la Bretèche, Dress and Tenenbaum, display 2.3. -/
theorem graham_coprime_reciprocal {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (∑ n ∈ (Ioc 0 m).filter (·.Coprime r), (μ n : ℂ) / n) =
      ∑ a ∈ (Ioc 0 m).filter (· ∈ Nat.factoredNumbers r.primeFactors),
        (a : ℂ)⁻¹ * grahamReciprocalMobius ((m : ℝ) / a) := by
  classical
  let w (p : ℕ) : ℂ := if p ∈ r.primeFactors then 0 else 1
  let c := prodPrimeFactors (fun p ↦ 1 - w p)
  have hcop (n : ℕ) (hn : n ≠ 0) :
      prodPrimeFactors w n = if n.Coprime r then 1 else 0 := by
    rw [prodPrimeFactors_apply hn]
    by_cases h : n.Coprime r
    · rw [ite_eq_left h]
      exact prod_eq_one fun p hp ↦ ite_eq_right (Finset.disjoint_left.mp h.disjoint_primeFactors hp)
    · rw [ite_eq_right h]
      have hdis : ¬ Disjoint n.primeFactors r.primeFactors := by
        rwa [Nat.disjoint_primeFactors hn hr.ne']
      obtain ⟨p, hp, hpr⟩ := Finset.not_disjoint_iff.mp hdis
      exact prod_eq_zero hp (ite_eq_left hpr)
  have hfactor (a : ℕ) (ha : a ≠ 0) :
      c a = if a ∈ Nat.factoredNumbers r.primeFactors then 1 else 0 := by
    dsimp only [c]
    rw [prodPrimeFactors_apply ha]
    by_cases h : a ∈ Nat.factoredNumbers r.primeFactors
    · rw [ite_eq_left h]
      apply prod_eq_one
      intro p hp
      simp only [w, ite_eq_left (Nat.primeFactors_subset_of_mem_factoredNumbers h hp), sub_zero]
    · rw [ite_eq_right h]
      have hsub : ¬ a.primeFactors ⊆ r.primeFactors := by
        intro hsub
        exact h (Nat.mem_factoredNumbers_of_primeFactors_subset ha hsub)
      obtain ⟨p, hp, hpr⟩ := Finset.not_subset.mp hsub
      exact prod_eq_zero hp (by simp only [w, ite_eq_right hpr, sub_self])
  calc
    _ = ∑ n ∈ Ioc 0 m, ((μ : ArithmeticFunction ℂ).pmul (prodPrimeFactors w)) n / n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      rw [pmul_apply, hcop n (mem_Ioc.mp hn).1.ne']
      split_ifs <;> simp
    _ = ∑ a ∈ Ioc 0 m, (c a / a) * (∑ b ∈ Ioc 0 (m / a), (μ b : ℂ) / b) := by
      rw [graham_weighted_moebius_convolution w]
      exact graham_reciprocal_convolution m c μ
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      rw [hfactor a (mem_Ioc.mp ha).1.ne', grahamReciprocalMobius, Nat.floor_div_eq_div]
      split_ifs <;> simp

/-- After multiplication by the totient ratio, the squared coprime sum is
bounded by the sum of the unrestricted squares over the factored integers.
The reciprocal Euler weight supplies the Cauchy factor for display 2.3. -/
theorem graham_coprime_reciprocal_sq_le {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ((r.totient : ℝ) / r) *
      ‖∑ n ∈ (Ioc 0 m).filter (·.Coprime r), (μ n : ℂ) / n‖ ^ 2 ≤
        ∑ a ∈ (Ioc 0 m).filter (· ∈ Nat.factoredNumbers r.primeFactors),
          (a : ℝ)⁻¹ * ‖grahamReciprocalMobius ((m : ℝ) / a)‖ ^ 2 := by
  classical
  rw [graham_coprime_reciprocal hr]
  let S := (Ioc 0 m).filter (· ∈ Nat.factoredNumbers r.primeFactors)
  let g (a : ℕ) := grahamReciprocalMobius ((m : ℝ) / a)
  have hsum : ‖∑ a ∈ S, (a : ℂ)⁻¹ * g a‖ ≤ ∑ a ∈ S, (a : ℝ)⁻¹ * ‖g a‖ := by
    simpa only [norm_mul, norm_inv, Complex.norm_natCast] using
      (norm_sum_le S (fun a ↦ (a : ℂ)⁻¹ * g a))
  have hcs : ‖∑ a ∈ S, (a : ℂ)⁻¹ * g a‖ ^ 2 ≤
      (∑ a ∈ S, (a : ℝ)⁻¹) * (∑ a ∈ S, (a : ℝ)⁻¹ * ‖g a‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ?_
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro a _
      positivity
    · intro a _
      positivity
    · intro a _
      ring_nf
      exact le_rfl
  have hS : 0 ≤ ∑ a ∈ S, (a : ℝ)⁻¹ * ‖g a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  change ((r.totient : ℝ) / r) * ‖∑ a ∈ S, (a : ℂ)⁻¹ * g a‖ ^ 2 ≤ _
  apply (mul_le_mul_of_nonneg_left (hcs.trans
    (mul_le_mul_of_nonneg_right (graham_factored_reciprocal_le hr m) hS)) (by positivity)).trans_eq
  rw [← mul_assoc]
  field_simp
  rfl

end LeanLab.LPZ2007.SplitDensity837
