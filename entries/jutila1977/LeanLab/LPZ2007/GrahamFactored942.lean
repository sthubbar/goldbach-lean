module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Tactic

/-!
The harmonic weight of integers supported on a fixed set of primes.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The sum of the reciprocals of positive integers supported on the prime
factors of r is r divided by its totient. The finite cutoff only decreases
the sum. This is the Euler weight for the diagonal in the sharp cutoff bound,
compare de la Bretèche, Dress and Tenenbaum, page 2 display 2.3. -/
theorem graham_factored_reciprocal_le {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (∑ a ∈ (Ioc 0 m).filter (· ∈ Nat.factoredNumbers r.primeFactors), (a : ℝ)⁻¹) ≤
      (r : ℝ) / r.totient := by
  classical
  let q : ℕ →* ℝ :=
    { toFun := fun n ↦ (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hq {p : ℕ} (hp : p.Prime) : ‖q p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity), ← one_div]
    exact (div_lt_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt)
  have hseries := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := q) hq r.primeFactors).2
  have hfilter : r.primeFactors.filter Nat.Prime = r.primeFactors :=
    filter_true_of_mem fun _ ↦ Nat.prime_of_mem_primeFactors
  rw [hfilter] at hseries
  let S := (Ioc 0 m).filter (· ∈ Nat.factoredNumbers r.primeFactors)
  let e : {a // a ∈ S} ↪ Nat.factoredNumbers r.primeFactors :=
    ⟨fun a ↦ ⟨a.1, (mem_filter.mp a.2).2⟩, fun a b h ↦
      Subtype.ext (congrArg (fun a : Nat.factoredNumbers r.primeFactors ↦ a.1) h)⟩
  change (∑ a ∈ S, (a : ℝ)⁻¹) ≤ _
  calc
    _ = ∑ a ∈ S.attach.map e, q a := by
      rw [sum_map]
      exact (sum_attach S (fun a ↦ (a : ℝ)⁻¹)).symm
    _ ≤ ∑' a : Nat.factoredNumbers r.primeFactors, q a :=
      hseries.summable.sum_le_tsum _ (fun a _ ↦ by change 0 ≤ ((a.1 : ℕ) : ℝ)⁻¹; positivity)
    _ = ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := hseries.tsum_eq
    _ = _ := by
      have hφ : (r.totient : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (Nat.totient_eq_mul_prod_factors r)
        push_cast at h
        exact h
      rw [Finset.prod_inv_distrib, hφ, div_mul_eq_div_div, div_self (by exact_mod_cast hr.ne'),
        one_div]

end LeanLab.LPZ2007.SplitDensity837
