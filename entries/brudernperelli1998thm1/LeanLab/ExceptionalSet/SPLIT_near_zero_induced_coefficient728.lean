module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_gauss_square728
public import LeanLab.ExceptionalSet.SPLIT_near_zero_coprime_euler728

/-!
P0015 page 365 display 6.16 tilde. Separate the conductor factor from the
coprime ordinary Ramanujan coefficient.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCoefficient728
open Real Finset DirichletCharacter
open Lemma3MV617Integral NearZeroGauss728
open Lemma2MVSplit (ramanujan)

/-- LEAF. P0015 page 358 Lemmas 5.1 and 5.2. Class EASY.
For a quadratic character the quotient character square is exactly the
coprimality indicator. -/
theorem induced_gauss_square_coprime728 (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = if Nat.Coprime (q / r) r then
      ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 * (χ (-1) * (r : ℂ)) else 0 := by
  rw [induced_gauss_square728 r q χ hχ hsq hrq hq]
  by_cases hc : Nat.Coprime (q / r) r
  · rw [if_pos hc]
    have hu : IsUnit ((q / r : ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have hs : χ ((q / r : ℕ) : ZMod r) ^ 2 = 1 := by
      rw [← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply hu]
    rw [hs, mul_one]
  · rw [if_neg hc]
    have hz : χ ((q / r : ℕ) : ZMod r) = 0 :=
      MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime _ _).mp hu))
    simp [hz]

/-- LEAF. P0015 page 358 display 5.2 and page 365 display 6.16 tilde. Class EASY.
The signed ordinary Ramanujan sum has the existing natural frequency value. -/
theorem ramanujan_neg_nat728 (q n : ℕ) (hq : 1 ≤ q) :
    ramanujan q (-(n : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
  have heq (m : ℤ) : ramanujan q m =
      LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply Finset.sum_congr rfl
    intro a _
    unfold U1539.eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ (by omega)]
  simp

/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
At a multiple r k the exceptional coefficient is its conductor coefficient
times the ordinary coefficient at k when k is coprime to r, and zero otherwise. -/
theorem exceptional_coefficient_multiple728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n k : ℕ) :
    excWeight χ (r * k) n =
      (χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2) *
        (if Nat.Coprime k r then LeanLab.Perelli1996.Series320.coefficient n k else 0) := by
  classical
  have hr : 1 ≤ r := NeZero.pos r
  by_cases hk : k = 0
  · subst k
    simp [excWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  have hdiv : r ∣ r * k := dvd_mul_right r k
  have ht := induced_gauss_square_coprime728 r (r * k) χ hχ hsq hdiv hrk
  rw [Nat.mul_div_cancel_left _ (NeZero.pos r)] at ht
  by_cases hc : Nat.Coprime k r
  · rw [if_pos hc] at ht ⊢
    rw [excWeight, ht, Nat.totient_mul hc.symm,
      ramanujan_neg_nat728 (r * k) n hrk,
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum_mul r k n (by omega) (by omega) hc.symm,
      ramanujan_neg_nat728 r n hr]
    unfold LeanLab.Perelli1996.Series320.coefficient
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
    ring
  · rw [if_neg hc] at ht ⊢
    simp [excWeight, ht]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCoefficient728
