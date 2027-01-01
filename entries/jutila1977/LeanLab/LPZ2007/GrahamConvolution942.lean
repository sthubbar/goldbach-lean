module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic

/-!
Finite convolution for the prime-weighted reciprocal Möbius sums in the
sharp cutoff argument. AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- In the reciprocal Möbius sum, multiplying the prime factor at p by r p
has the same effect as convolving with the prime factor 1 minus r p at each
positive power of p. This is the finite convolution behind the inner sum in
de la Bretèche, Dress and Tenenbaum, page 2 display 2.3. -/
theorem graham_weighted_moebius_convolution (r : ℕ → ℂ) :
    (μ : ArithmeticFunction ℂ).pmul (prodPrimeFactors r) =
      prodPrimeFactors (fun p ↦ 1 - r p) * (μ : ArithmeticFunction ℂ) := by
  let f := prodPrimeFactors r
  let g := (μ : ArithmeticFunction ℂ).pmul f
  have hf : f.IsMultiplicative := IsMultiplicative.prodPrimeFactors r
  have hm : (μ : ArithmeticFunction ℂ).IsMultiplicative :=
    isMultiplicative_moebius.intCast
  have hg : g * (ζ : ArithmeticFunction ℂ) = prodPrimeFactors (fun p ↦ 1 - r p) := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((hm.pmul hf).mul isMultiplicative_zeta.natCast) _
      (IsMultiplicative.prodPrimeFactors _)).2
    intro p i hp
    rcases i with _ | i
    · simp [f, prodPrimeFactors_apply]
    · rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
      have hs : (∑ j ∈ range (i + 1), g (p ^ (j + 1))) = -r p := by
        rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
        · simp [g, f, prodPrimeFactors_apply hp.ne_zero, hp, moebius_apply_prime hp]
        · intro j _ hj
          simp [g, moebius_apply_prime_pow hp (by omega : j + 1 ≠ 0), hj]
      rw [hs, pow_zero, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
      simp [f, prodPrimeFactors_apply]
      ring
  change g = _
  calc
    g = (g * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
      rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
    _ = _ := by rw [hg]

/-- The reciprocal sum of a Dirichlet convolution over a natural cutoff is
the finite sum over its hyperbolic product region. This is the interchanged
divisor sum used for the Möbius inner sums in display 2.3. -/
theorem graham_reciprocal_convolution (m : ℕ) (f g : ArithmeticFunction ℂ) :
    (∑ n ∈ Ioc 0 m, (f * g) n / n) =
      ∑ a ∈ Ioc 0 m, (f a / a) * (∑ b ∈ Ioc 0 (m / a), g b / b) := by
  classical
  simp_rw [ArithmeticFunction.mul_apply, sum_div, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ ↦ ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxm, hxd⟩ := mem_sigma.mp hx
    obtain ⟨hnpos, hnm⟩ := mem_Ioc.mp hxm
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hxd).1
    have hpos : 0 < x.2.1 * x.2.2 := hprod ▸ hnpos
    have ha : 0 < x.2.1 := Nat.pos_of_mul_pos_right hpos
    have hb : 0 < x.2.2 := Nat.pos_of_mul_pos_left hpos
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha, ?_⟩, mem_Ioc.mpr ⟨hb, ?_⟩⟩
    · exact (Nat.le_of_dvd hnpos ⟨x.2.2, hprod.symm⟩).trans hnm
    · exact (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm, hprod] using hnm)
  · intro x hx y hy heq
    rcases x with ⟨x, xa, xb⟩
    rcases y with ⟨y, ya, yb⟩
    have hxa : xa = ya := congrArg Sigma.fst heq
    have hxb : xb = yb := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) heq
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
    have hyprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
    subst ya
    subst yb
    change xa * xb = x at hxprod
    change xa * xb = y at hyprod
    have hxy := hxprod.symm.trans hyprod
    rw [hxy]
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_sigma.mp hy
    have ha0 := (mem_Ioc.mp ha).1
    have hb0 := (mem_Ioc.mp hb).1
    have hprod := Nat.mul_pos ha0 hb0
    have hm := (Nat.le_div_iff_mul_le ha0).mp (mem_Ioc.mp hb).2
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_Ioc.mpr ⟨hprod, by simpa [Nat.mul_comm] using hm⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩
  · intro x hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
    rw [← hprod, Nat.cast_mul, div_mul_div_comm]

end LeanLab.LPZ2007.SplitDensity837
