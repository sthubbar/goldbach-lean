module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_absolute_convergence728

/-!
P0015 page 358 Lemmas 5.1 and 5.2, used in page 365 display 6.16 tilde.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroGauss728
open Lemma3MV617Integral
open DirichletCharacter

/-- LEAF. P0015 page 358 Lemma 5.1. Class EASY.
The Gauss square of a primitive quadratic character is chi of minus one
 times its conductor. -/
theorem primitive_gauss_square728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (r : ℂ) := by
  have hi : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  simpa only [hi, pow_two] using
    LeanLab.RieselVaughan1983.GaussImprim.gauss_mul_inv_gauss hχ

/-- LEAF. P0015 page 358 Lemma 5.2 and page 365 display 6.16 tilde. Class EASY.
Squaring the induced Gauss formula separates the quotient Mobius factor,
the quotient character value and the primitive quadratic Gauss square. -/
theorem induced_gauss_square728 (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 *
      χ ((q / r : ℕ) : ZMod r) ^ 2 * (χ (-1) * (r : ℂ)) := by
  letI : NeZero q := ⟨by omega⟩
  have h := Lemma2MVSplit.mv_lemma52 r q χ hrq hq hχ
  rw [Lemma2MVSplit.rem66_cchi_one_eq_gaussSum,
    Lemma2MVSplit.rem66_cchi_one_eq_gaussSum] at h
  unfold tauInd
  rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩), h,
    mul_pow, mul_pow, primitive_gauss_square728 r χ hχ hsq]

end LeanLab.ExceptionalSet.UpJ200.NearZeroGauss728
